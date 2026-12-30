import GCOT.Exchange
import GCOT.Species

/-!
# Two independent fermionic systems, with species

A product `f = ψ ⊗ ψ'` of two antisymmetric functions is turned into a function which is
antisymmetric in all the particles, at the price of a fictitious internal variable `τ` (the
species). We then rotate the species by the angle `θ(x)`. This is Step 2 of the proof of
`thm:qmonot`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate

set_option linter.unusedSectionVars false

namespace GCOT

section family

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : Type} [MeasurableSpace P]

/-- Antisymmetry in the particles of each of the two species. -/
def AntiSp (τ₀ : ι → Bool) (f : P × (ι → Pt d q) → ℂ) : Prop :=
  ∀ ρ : Equiv.Perm ι, τ₀ ∘ ρ = τ₀ → ∀ p z, f (p, z ∘ ρ) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) * f (p, z)

open Classical in
/-- The antisymmetric function with species (without its normalization). -/
noncomputable def famW (τ₀ : ι → Bool) (f : P × (ι → Pt d q) → ℂ) (τ : ι → Bool)
    (y : P × (ι → Pt d q)) : ℂ :=
  if h : ∃ π : Equiv.Perm ι, τ ∘ π = τ₀ then
    ((Equiv.Perm.sign h.choose : ℤ) : ℂ) * f (y.1, y.2 ∘ h.choose) else 0

lemma sgn_mul (π ρ : Equiv.Perm ι) : ((Equiv.Perm.sign (π * ρ) : ℤ) : ℂ)
    = ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
  rw [Equiv.Perm.sign_mul]; push_cast; rfl

lemma sgn_mul_self (π : Equiv.Perm ι) :
    ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

lemma enorm_sgn' (π : Equiv.Perm ι) : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ₑ = 1 :=
  Stat.enorm_sgn .fermion π

variable {τ₀ : ι → Bool} {f : P × (ι → Pt d q) → ℂ}

lemma famW_eq (hf : AntiSp τ₀ f) {τ : ι → Bool} {π : Equiv.Perm ι} (h : τ ∘ π = τ₀) (p : P)
    (z : ι → Pt d q) : famW τ₀ f τ (p, z) = ((Equiv.Perm.sign π : ℤ) : ℂ) * f (p, z ∘ π) := by
  have hex : ∃ π : Equiv.Perm ι, τ ∘ π = τ₀ := ⟨π, h⟩
  unfold famW
  rw [dite_eq_left hex]
  set π' := hex.choose with hπ'
  have h' : τ ∘ π' = τ₀ := hex.choose_spec
  have e1 : τ₀ ∘ (π⁻¹ * π' : Equiv.Perm ι) = τ₀ := by
    rw [← h]; ext1 i
    have := congrFun (h'.trans h.symm) i
    simpa using this
  have e2 : z ∘ π' = (z ∘ π) ∘ (π⁻¹ * π' : Equiv.Perm ι) := by
    ext1 i; simp
  show _ * f (p, z ∘ π') = _
  rw [e2, hf _ e1, sgn_mul, Equiv.Perm.sign_inv]
  have := sgn_mul_self π'
  linear_combination (((Equiv.Perm.sign π : ℤ) : ℂ) * f (p, z ∘ π)) * this

lemma famW_zero {τ : ι → Bool} (h : ¬ ∃ π : Equiv.Perm ι, τ ∘ π = τ₀) (y : P × (ι → Pt d q)) :
    famW τ₀ f τ y = 0 := by unfold famW; rw [dite_eq_right h]

lemma famW_self (hf : AntiSp τ₀ f) (y : P × (ι → Pt d q)) : famW τ₀ f τ₀ y = f y := by
  have := famW_eq hf (π := 1) (τ := τ₀) rfl y.1 y.2
  simpa using this

lemma famW_comp (hf : AntiSp τ₀ f) (τ : ι → Bool) (ρ : Equiv.Perm ι) (p : P) (z : ι → Pt d q) :
    famW τ₀ f (τ ∘ ρ) (p, z ∘ ρ) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) * famW τ₀ f τ (p, z) := by
  by_cases h : ∃ π : Equiv.Perm ι, τ ∘ π = τ₀
  · obtain ⟨π, hπ⟩ := h
    have h1 : (τ ∘ ρ) ∘ (ρ⁻¹ * π : Equiv.Perm ι) = τ₀ := by
      rw [← hπ]; ext1 i; simp
    have h2 : (z ∘ ρ) ∘ (ρ⁻¹ * π : Equiv.Perm ι) = z ∘ π := by ext1 i; simp
    rw [famW_eq hf h1, famW_eq hf hπ, h2, sgn_mul, Equiv.Perm.sign_inv, mul_assoc]
  · have h' : ¬ ∃ π : Equiv.Perm ι, (τ ∘ ρ) ∘ π = τ₀ := by
      rintro ⟨π, hπ⟩
      exact h ⟨ρ * π, by rw [← hπ]; ext1 i; simp⟩
    rw [famW_zero h, famW_zero h', mul_zero]

lemma famW_cons (y : P × (ι → Pt d q)) : Cons (cnt τ₀) fun τ => famW τ₀ f τ y := by
  intro τ h
  by_contra hc
  apply h
  refine famW_zero ?_ y
  rintro ⟨π, hπ⟩
  apply hc
  rw [← hπ, cnt_comp]

lemma measurable_famW (hfm : Measurable f) (τ : ι → Bool) : Measurable (famW τ₀ f τ) := by
  by_cases h : ∃ π : Equiv.Perm ι, τ ∘ π = τ₀
  · have : famW τ₀ f τ = fun y => ((Equiv.Perm.sign h.choose : ℤ) : ℂ)
        * f (y.1, y.2 ∘ h.choose) := by
      ext1 y; unfold famW; rw [dite_eq_left h]
    rw [this]
    exact (hfm.comp (measurable_fst.prodMk
      ((measurePreserving_relabel h.choose).measurable.comp measurable_snd))).const_mul _
  · have : famW τ₀ f τ = fun _ => 0 := by ext1 y; exact famW_zero h y
    rw [this]; exact measurable_const

/-- The rotated function. -/
noncomputable def famV (θ : X d → ℝ) (τ₀ : ι → Bool) (f : P × (ι → Pt d q) → ℂ) (τ : ι → Bool)
    (y : P × (ι → Pt d q)) : ℂ :=
  rotS (fun i => θ (y.2 i).1) (fun τ' => famW τ₀ f τ' y) τ

lemma measurable_rotM (s x : Bool) : Measurable fun t => rotM t s x := by
  cases s <;> cases x <;> simp only [rotM] <;> fun_prop

lemma measurable_famV {θ : X d → ℝ} (hθ : Measurable θ) (hfm : Measurable f) (τ : ι → Bool) :
    Measurable (famV θ τ₀ f τ) := by
  unfold famV rotS
  refine Finset.measurable_fun_sum _ fun τ' _ => Measurable.fun_mul ?_ (measurable_famW hfm τ')
  refine Complex.measurable_ofReal.comp (Finset.measurable_fun_prod _ fun i _ => ?_)
  exact (measurable_rotM _ _).comp (hθ.comp (by fun_prop))

lemma famV_comp (hf : AntiSp τ₀ f) (θ : X d → ℝ) (τ : ι → Bool) (ρ : Equiv.Perm ι) (p : P)
    (z : ι → Pt d q) :
    famV θ τ₀ f (τ ∘ ρ) (p, z ∘ ρ) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) * famV θ τ₀ f τ (p, z) := by
  unfold famV rotS
  rw [← Function.Bijective.sum_comp (comp_bijective ρ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  beta_reduce
  rw [famW_comp hf, mul_left_comm]
  congr 3
  exact Equiv.prod_comp ρ fun i => rotM (θ (z i).1) (τ i) (τ' i)

/-- The particles of a given species. -/
def spSet (τ : ι → Bool) : Finset ι := Finset.univ.filter fun i => τ i = true

lemma mem_spSet (τ : ι → Bool) (i : ι) : i ∈ spSet τ ↔ τ i = true := by simp [spSet]

lemma famV_adm (hf : AntiSp τ₀ f) (θ : X d → ℝ) (τ : ι → Bool) :
    Stat.fermion.Adm (spSet τ) (famV θ τ₀ f τ) ∧ Stat.fermion.Adm (spSet τ)ᶜ (famV θ τ₀ f τ) := by
  have key : ∀ b : Bool, ∀ ρ : Equiv.Perm ι, (∀ i, τ i ≠ b → ρ i = i) → τ ∘ ρ = τ := by
    intro b ρ h
    ext1 i
    by_cases hi : τ i = b
    · by_contra hc
      have h1 : τ (ρ i) ≠ b := by rw [hi] at hc; exact hc
      have h2 := ρ.injective (h _ h1)
      exact hc (by rw [Function.comp_apply, h2])
    · rw [Function.comp_apply, h i hi]
  constructor
  · intro ρ h p z
    have h1 := key true ρ fun i hi => h i (by rw [mem_spSet]; exact hi)
    have := famV_comp hf θ τ ρ p z
    rwa [h1] at this
  · intro ρ h p z
    have h1 := key false ρ fun i hi => h i (by
      rw [Finset.mem_compl, not_not, mem_spSet]; simpa using hi)
    have := famV_comp hf θ τ ρ p z
    rwa [h1] at this

open Classical in
/-- The number of sets of species which are permutations of `τ₀`. -/
noncomputable def orb (τ₀ : ι → Bool) : ℕ :=
  (Finset.univ.filter fun τ : ι → Bool => ∃ π : Equiv.Perm ι, τ ∘ π = τ₀).card

lemma orb_pos (τ₀ : ι → Bool) : 0 < orb τ₀ :=
  Finset.card_pos.2 ⟨τ₀, by simpa using ⟨1, rfl⟩⟩

variable (μ : Measure P) [SFinite μ]

/-- Sums over the species of symmetric quantities. -/
lemma sum_species {G : (ι → Bool) → P × (ι → Pt d q) → ℝ≥0∞} (hG : ∀ τ, Measurable (G τ))
    (h1 : ∀ (τ : ι → Bool) (ρ : Equiv.Perm ι) p z, G (τ ∘ ρ) (p, z ∘ ρ) = G τ (p, z))
    (h0 : ∀ τ, (¬ ∃ π : Equiv.Perm ι, τ ∘ π = τ₀) → ∀ y, G τ y = 0) :
    ∑ τ, ∫⁻ y, G τ y ∂(μ.prod (confMeas d q ι))
      = orb τ₀ * ∫⁻ y, G τ₀ y ∂(μ.prod (confMeas d q ι)) := by
  classical
  have h2 : ∀ τ, ∫⁻ y, G τ y ∂(μ.prod (confMeas d q ι))
      = if ∃ π : Equiv.Perm ι, τ ∘ π = τ₀ then ∫⁻ y, G τ₀ y ∂(μ.prod (confMeas d q ι)) else 0 := by
    intro τ
    split_ifs with h
    · obtain ⟨π, hπ⟩ := h
      rw [← ((MeasurePreserving.id μ).prod (measurePreserving_relabel π)).lintegral_comp (hG τ₀)]
      refine lintegral_congr fun y => ?_
      rw [← h1 τ π y.1 y.2, hπ]; rfl
    · simp [h0 τ h]
  rw [Finset.sum_congr rfl fun τ _ => h2 τ, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold orb
  congr!

lemma enorm_famW_comp (hf : AntiSp τ₀ f) (τ : ι → Bool) (ρ : Equiv.Perm ι) (p : P)
    (z : ι → Pt d q) : ‖famW τ₀ f (τ ∘ ρ) (p, z ∘ ρ)‖ₑ = ‖famW τ₀ f τ (p, z)‖ₑ := by
  rw [famW_comp hf, eNorm_mul, enorm_sgn', one_mul]

/-- The rotation does not change the density in configuration space. -/
lemma sum_enorm_famV (θ : X d → ℝ) (y : P × (ι → Pt d q)) :
    ∑ τ, ‖famV θ τ₀ f τ y‖ₑ ^ 2 = ∑ τ, ‖famW τ₀ f τ y‖ₑ ^ 2 := by
  simp_rw [Flow.enorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  unfold famV
  rw [sum_norm_rotS (famW_cons y)]

lemma sum_expect_famV (hf : AntiSp τ₀ f) (hfm : Measurable f) {θ : X d → ℝ} (hθ : Measurable θ)
    {F : (ι → Pt d q) → ℝ≥0∞} (hF : Measurable F) (hFs : ∀ (ρ : Equiv.Perm ι) z, F (z ∘ ρ) = F z) :
    ∑ τ, expect μ (famV θ τ₀ f τ) F = orb τ₀ * expect μ f F := by
  unfold expect
  have hF' : Measurable fun z : P × (ι → Pt d q) => F z.2 := hF.comp measurable_snd
  have m1 : ∀ τ, Measurable fun z : P × (ι → Pt d q) => F z.2 * ‖famV θ τ₀ f τ z‖ₑ ^ 2 := fun τ =>
    hF'.mul ((measurable_famV hθ hfm τ).eNorm.pow_const 2)
  have m2 : ∀ τ, Measurable fun z : P × (ι → Pt d q) => F z.2 * ‖famW τ₀ f τ z‖ₑ ^ 2 := fun τ =>
    hF'.mul ((measurable_famW hfm τ).eNorm.pow_const 2)
  rw [← lintegral_finsetSum _ fun τ _ => m1 τ]
  simp_rw [← Finset.mul_sum, sum_enorm_famV]
  simp_rw [Finset.mul_sum]
  rw [lintegral_finsetSum _ fun τ _ => m2 τ,
    sum_species (τ₀ := τ₀) μ m2 (fun τ ρ p z => by
      simp only [hFs, enorm_famW_comp hf]) (fun τ h y => by rw [famW_zero h]; simp)]
  simp_rw [famW_self hf]

lemma expect_sum_famW (hf : AntiSp τ₀ f) (hfm : Measurable f)
    {F : (ι → Pt d q) → ℝ≥0∞} (hF : Measurable F) (hFs : ∀ (ρ : Equiv.Perm ι) z, F (z ∘ ρ) = F z) :
    ∫⁻ y, F y.2 * ∑ τ, ‖famW τ₀ f τ y‖ₑ ^ 2 ∂(μ.prod (confMeas d q ι)) = orb τ₀ * expect μ f F := by
  have hF' : Measurable fun z : P × (ι → Pt d q) => F z.2 := hF.comp measurable_snd
  have m2 : ∀ τ, Measurable fun z : P × (ι → Pt d q) => F z.2 * ‖famW τ₀ f τ z‖ₑ ^ 2 := fun τ =>
    hF'.mul ((measurable_famW hfm τ).eNorm.pow_const 2)
  simp_rw [Finset.mul_sum]
  rw [lintegral_finsetSum _ fun τ _ => m2 τ,
    sum_species (τ₀ := τ₀) μ m2 (fun τ ρ p z => by
      simp only [hFs, enorm_famW_comp hf]) (fun τ h y => by rw [famW_zero h]; simp)]
  simp_rw [famW_self hf]; rfl

/-! ### The kinetic energy -/

lemma kin_famW (hf : AntiSp τ₀ f) (hfm : Measurable f) :
    ∑ τ, kin μ (famW τ₀ f τ) = orb τ₀ * kin μ f := by
  classical
  have h2 : ∀ τ, kin μ (famW τ₀ f τ)
      = if ∃ π : Equiv.Perm ι, τ ∘ π = τ₀ then kin μ f else 0 := by
    intro τ
    split_ifs with h
    · obtain ⟨π, hπ⟩ := h
      have hmp := (MeasurePreserving.id μ).prod (measurePreserving_relabel (d := d) (q := q) π)
      have e1 : famW τ₀ f τ = fun y => ((Equiv.Perm.sign π : ℤ) : ℂ)
          * (f ∘ Prod.map id fun z : ι → Pt d q => z ∘ π) y := by
        ext1 y; exact famW_eq hf hπ y.1 y.2
      have e2 : ∀ i, kinOne μ i (famW τ₀ f τ) = kinOne μ (π.symm i) f := by
        intro i
        rw [e1]
        have e3 : kinOne μ i (fun y => ((Equiv.Perm.sign π : ℤ) : ℂ)
            * (f ∘ Prod.map id fun z : ι → Pt d q => z ∘ π) y)
            = kinOne μ i (f ∘ Prod.map id fun z : ι → Pt d q => z ∘ π) := by
          unfold kinOne
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Flow.energy_const_mul, enorm_sgn', one_pow, one_mul]
        rw [e3]
        refine kinOne_comp μ μ hmp _ _ (fun v p z => Prod.ext rfl ?_) hfm
        show moveOne i v z ∘ π = moveOne (π.symm i) v (z ∘ π)
        rw [moveOne_comp, Equiv.apply_symm_apply]
      unfold kin
      simp_rw [e2]
      exact Equiv.sum_comp π.symm fun i => kinOne μ i f
    · have : famW τ₀ f τ = fun _ => 0 := by ext1 y; exact famW_zero h y
      rw [this]
      unfold kin kinOne
      simp
  rw [Finset.sum_congr rfl fun τ _ => h2 τ, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold orb
  congr!

/-- The kinetic energy of the rotated functions, for the particle `i`. -/
theorem sum_kinOne_famV_le (hfm : Measurable f) (hfin : mass μ f ≠ ∞) (hf : AntiSp τ₀ f)
    {θ : X d → ℝ} {L : ℝ≥0} (hθ : LipschitzWith L θ) (i : ι) :
    ∑ τ, kinOne μ i (famV θ τ₀ f τ)
      ≤ ∑ τ, kinOne μ i (famW τ₀ f τ)
        + ∫⁻ y, gradSq θ (y.2 i).1 * ∑ τ, ‖famW τ₀ f τ y‖ₑ ^ 2 ∂(μ.prod (confMeas d q ι)) := by
  unfold kinOne
  rw [Finset.sum_comm, Finset.sum_comm (f := fun τ c =>
    ((partFlow d q ι i (coord c)).prodRight μ).energy (famW τ₀ f τ))]
  have hθm := hθ.continuous.measurable
  have hN : Measurable fun y : P × (ι → Pt d q) => ∑ τ, ‖famW τ₀ f τ y‖ₑ ^ 2 :=
    Finset.measurable_fun_sum _ fun τ _ => (measurable_famW hfm τ).eNorm.pow_const 2
  have hNfin : ∫⁻ y, ∑ τ, ‖famW τ₀ f τ y‖ₑ ^ 2 ∂(μ.prod (confMeas d q ι)) ≠ ∞ := by
    have h1 := expect_sum_famW (τ₀ := τ₀) μ hf hfm (F := 1) measurable_one fun _ _ => rfl
    simp only [Pi.one_apply, one_mul] at h1
    rw [h1, ← mass_eq_expect]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin
  have main : ∀ c : Fin d, ∑ τ, ((partFlow d q ι i (coord c)).prodRight μ).energy (famV θ τ₀ f τ)
      ≤ ∑ τ, ((partFlow d q ι i (coord c)).prodRight μ).energy (famW τ₀ f τ)
        + ∫⁻ y, ‖lineDeriv ℝ θ (y.2 i).1 (coord c)‖ₑ ^ 2 * ∑ τ, ‖famW τ₀ f τ y‖ₑ ^ 2
          ∂(μ.prod (confMeas d q ι)) := by
    intro c
    set fl := (partFlow d q ι i (coord c)).prodRight μ with hfl
    have hmv : ∀ (t : ℝ) (y : P × (ι → Pt d q)),
        ((fl.act t y).2 i).1 = (y.2 i).1 + t • coord c := by
      intro t y
      show (moveOne i (t • coord c) y.2 i).1 = _
      rw [moveOne_same]; rfl
    have hae := ae_particle (q := q) μ
      (hθ.ae_lineDifferentiableAt (μ := volume) (coord c)) i
    refine fl.sum_energy_le_of_sq (V := famV θ τ₀ f) (W := famW τ₀ f) (C := L ^ 2)
      (D := fun k y => ‖θ ((y.2 i).1 + (1 * step k) • coord c) - θ (y.2 i).1‖ₑ ^ 2)
      (S := fun y => ‖lineDeriv ℝ θ (y.2 i).1 (coord c)‖ₑ ^ 2)
      (fun τ => measurable_famV hθm hfm τ) (fun τ => measurable_famW hfm τ) hNfin
      (fun k => by
        have h1 : Measurable fun y : P × (ι → Pt d q) =>
          θ ((y.2 i).1 + (1 * step k) • coord c) := hθm.comp (by fun_prop)
        have h2 : Measurable fun y : P × (ι → Pt d q) => θ (y.2 i).1 := hθm.comp (by fun_prop)
        exact (h1.sub h2).eNorm.pow_const 2)
      ?_ (fun k y => four_pow_mul_diff_le hθ k _ c) ?_ ?_
    · intro k y
      have h := sum_norm_rotS_sub_le (famW_cons (τ₀ := τ₀) (f := f) (fl.act (step k) y))
        (famW_cons (τ₀ := τ₀) (f := f) y)
        (t := fun j => θ ((fl.act (step k) y).2 j).1) (t' := fun j => θ (y.2 j).1) (i := i)
        (fun j hj => by
          show θ (moveOne i (step k • coord c) y.2 j).1 = _
          rw [moveOne_of_ne hj])
      have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      simp_rw [Flow.enorm_sq_eq_ofReal]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, h2,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
      rw [hmv, one_mul, Real.norm_eq_abs, sq_abs]
      ring
    · filter_upwards [hae] with y hy
      exact (tendsto_diff_quot hy 1 (Or.inl rfl)).limsup_eq.le
    · filter_upwards [hae] with y hy
      refine le_of_eq (Eq.trans ?_ (tendsto_diff_quot hy (-1) (Or.inr rfl)).limsup_eq)
      congr 1; ext1 k
      rw [hmv, eNorm_sub_rev]
      congr 4 <;> congr 1 <;> simp
  refine (Finset.sum_le_sum fun c _ => main c).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  congr 1
  unfold gradSq
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum]
  intro c _
  exact (((measurable_lineDeriv hθ.continuous).comp (f := fun y : P × (ι → Pt d q) => (y.2 i).1)
    (by fun_prop)).eNorm.pow_const 2).mul hN

/-- The kinetic energy of the rotated functions. -/
theorem sum_kin_famV_le (hfm : Measurable f) (hfin : mass μ f ≠ ∞) (hf : AntiSp τ₀ f)
    {θ : X d → ℝ} {L : ℝ≥0} (hθ : LipschitzWith L θ) :
    ∑ τ, kin μ (famV θ τ₀ f τ)
      ≤ orb τ₀ * (kin μ f + expect μ f (oneSum (gradSq θ) Finset.univ)) := by
  have hgr := measurable_gradSq hθ.continuous
  have hN : Measurable fun y : P × (ι → Pt d q) => ∑ τ, ‖famW τ₀ f τ y‖ₑ ^ 2 :=
    Finset.measurable_fun_sum _ fun τ _ => (measurable_famW hfm τ).eNorm.pow_const 2
  rw [mul_add, ← kin_famW μ hf hfm, ← expect_sum_famW μ hf hfm (measurable_oneSum hgr _)]
  · unfold kin
    rw [Finset.sum_comm, Finset.sum_comm (f := fun τ i => kinOne μ i (famW τ₀ f τ))]
    refine (Finset.sum_le_sum fun i _ => sum_kinOne_famV_le μ hfm hfin hf hθ i).trans
      (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    congr 1
    unfold oneSum
    simp_rw [Finset.sum_mul (s := (Finset.univ : Finset ι))]
    rw [lintegral_finsetSum]
    intro i _
    exact (hgr.comp (f := fun y : P × (ι → Pt d q) => (y.2 i).1) (by fun_prop)).mul hN
  · intro ρ z
    exact Equiv.sum_comp ρ fun i => gradSq θ (z i).1

/-! ### The interaction -/

/-- The interaction weight of the pair `(i, j)`, for given species. -/
noncomputable def pairK (θ : X d → ℝ) (τ₀ : ι → Bool) (f : P × (ι → Pt d q) → ℂ) (i j : ι)
    (τ : ι → Bool) (y : P × (ι → Pt d q)) : ℝ≥0∞ :=
  if τ i = τ j then nTh θ (y.2 i).1 (y.2 j).1 * ‖famW τ₀ f τ y‖ₑ ^ 2
    else ENNReal.ofReal (excH (fun i => θ (y.2 i).1) (fun τ => famW τ₀ f τ y) i j τ)

lemma measurable_pairK {θ : X d → ℝ} (hθ : Measurable θ) (hfm : Measurable f) (i j : ι)
    (τ : ι → Bool) : Measurable (pairK θ τ₀ f i j τ) := by
  have hi : ∀ i, Measurable fun y : P × (ι → Pt d q) => θ (y.2 i).1 := fun i =>
    hθ.comp (by fun_prop)
  have hW := fun τ => measurable_famW (τ₀ := τ₀) hfm τ
  have h1 := hi i
  have h2 := hi j
  have h3 := hW τ
  have h4 := hW (τ ∘ Equiv.swap i j)
  unfold pairK
  split_ifs
  · refine Measurable.fun_mul ?_ (h3.eNorm.pow_const 2)
    unfold nTh
    fun_prop
  · refine Measurable.ennreal_ofReal ?_
    unfold excH
    have h5 : Measurable fun y => (famW τ₀ f τ y
        * conj (famW τ₀ f (τ ∘ Equiv.swap i j) y)).re :=
      Complex.measurable_re.comp (h3.mul (Complex.continuous_conj.measurable.comp h4))
    fun_prop

lemma sum_same_famV (θ : X d → ℝ) (y : P × (ι → Pt d q)) {i j : ι} (hij : i ≠ j) :
    ∑ τ, (if τ i = τ j then 1 else 0) * ‖famV θ τ₀ f τ y‖ₑ ^ 2 = ∑ τ, pairK θ τ₀ f i j τ y := by
  have h := sum_same_rotS' (famW_cons (τ₀ := τ₀) (f := f) y) (fun i => θ (y.2 i).1) hij
  have h1 : ∀ τ : ι → Bool, (if τ i = τ j then (1 : ℝ≥0∞) else 0) * ‖famV θ τ₀ f τ y‖ₑ ^ 2
      = ENNReal.ofReal ((if τ i = τ j then 1 else 0) * ‖famV θ τ₀ f τ y‖ ^ 2) := by
    intro τ
    split_ifs
    · rw [one_mul, one_mul, Flow.enorm_sq_eq_ofReal]
    · simp
  have h2 : ∀ τ : ι → Bool, pairK θ τ₀ f i j τ y = ENNReal.ofReal (if τ i = τ j then
      (Real.cos (θ (y.2 i).1) ^ 2 * Real.cos (θ (y.2 j).1) ^ 2
            + Real.sin (θ (y.2 i).1) ^ 2 * Real.sin (θ (y.2 j).1) ^ 2) * ‖famW τ₀ f τ y‖ ^ 2
      else excH (fun i => θ (y.2 i).1) (fun τ => famW τ₀ f τ y) i j τ) := by
    intro τ
    unfold pairK
    split_ifs
    · unfold nTh
      rw [Flow.enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (by positivity)]
    · rfl
  simp_rw [h1, h2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun τ _ => by split_ifs <;> positivity,
    ← ENNReal.ofReal_sum_of_nonneg fun τ _ => by
      split_ifs
      · positivity
      · exact excH_nonneg _ _ _ _ _]
  congr 1

lemma pairK_comp (hf : AntiSp τ₀ f) (θ : X d → ℝ) (i j : ι) (τ : ι → Bool) (ρ : Equiv.Perm ι)
    (p : P) (z : ι → Pt d q) :
    pairK θ τ₀ f i j (τ ∘ ρ) (p, z ∘ ρ) = pairK θ τ₀ f (ρ i) (ρ j) τ (p, z) := by
  have h1 : (τ ∘ ρ) ∘ Equiv.swap i j = (τ ∘ Equiv.swap (ρ i) (ρ j)) ∘ ρ := by
    ext1 k
    simp only [Function.comp_apply, Equiv.swap_apply_apply]
    simp
  have h2 : ∀ a b : ℂ, ((((Equiv.Perm.sign ρ : ℤ) : ℂ) * a)
      * conj (((Equiv.Perm.sign ρ : ℤ) : ℂ) * b)) = a * conj b := by
    intro a b
    have := sgn_mul_self ρ
    rw [map_mul, map_intCast]
    linear_combination (a * conj b) * this
  have h3 : ∀ a : ℂ, ‖((Equiv.Perm.sign ρ : ℤ) : ℂ) * a‖ = ‖a‖ := by
    intro a
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
  unfold pairK excH
  simp only [enorm_famW_comp hf]
  rw [h1]
  simp only [famW_comp hf, h2, h3, Function.comp_apply]

/-- The total weight of the interaction, for given species. -/
noncomputable def intG (w : X d → ℝ≥0∞) (θ : X d → ℝ) (τ₀ : ι → Bool) (f : P × (ι → Pt d q) → ℂ)
    (τ : ι → Bool) (y : P × (ι → Pt d q)) : ℝ≥0∞ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, w ((y.2 i).1 - (y.2 j).1) * pairK θ τ₀ f i j τ y

lemma measurable_intG {w : X d → ℝ≥0∞} (hw : Measurable w) {θ : X d → ℝ} (hθ : Measurable θ)
    (hfm : Measurable f) (τ : ι → Bool) : Measurable (intG w θ τ₀ f τ) := by
  unfold intG
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  exact (hw.comp (by fun_prop)).fun_mul (measurable_pairK hθ hfm i j τ)

lemma pairSum_spSet (w : X d → ℝ≥0∞) (τ : ι → Bool) (z : ι → Pt d q) :
    pairSum w (spSet τ) z + pairSum w (spSet τ)ᶜ z
      = ∑ i, ∑ j ∈ Finset.univ.erase i,
        (if τ i = τ j then 1 else 0) * w ((z i).1 - (z j).1) := by
  rw [pairSum_eq, pairSum_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_mul]
  congr 1
  simp only [Finset.mem_compl, mem_spSet]
  cases τ i <;> cases τ j <;> simp

/-- The interaction of the two new systems. -/
theorem sum_cost_famV {w : X d → ℝ≥0∞} (hw : Measurable w) (hf : AntiSp τ₀ f)
    (hfm : Measurable f) {θ : X d → ℝ} (hθ : Measurable θ) :
    ∑ τ, (expect μ (famV θ τ₀ f τ) (pairSum w (spSet τ))
        + expect μ (famV θ τ₀ f τ) (pairSum w (spSet τ)ᶜ))
      = orb τ₀ * ∫⁻ y, intG w θ τ₀ f τ₀ y ∂(μ.prod (confMeas d q ι)) := by
  have hV := fun τ => (measurable_famV (τ₀ := τ₀) hθ hfm τ).eNorm.pow_const 2
  rw [← sum_species (τ₀ := τ₀) μ (G := intG w θ τ₀ f) (fun τ => measurable_intG hw hθ hfm τ)]
  · have h1 : ∀ τ, expect μ (famV θ τ₀ f τ) (pairSum w (spSet τ))
        + expect μ (famV θ τ₀ f τ) (pairSum w (spSet τ)ᶜ)
        = ∫⁻ y, (pairSum w (spSet τ) y.2 + pairSum w (spSet τ)ᶜ y.2) * ‖famV θ τ₀ f τ y‖ₑ ^ 2
          ∂(μ.prod (confMeas d q ι)) := by
      intro τ
      unfold expect
      have h2 : Measurable fun y : P × (ι → Pt d q) =>
          pairSum w (spSet τ) y.2 * ‖famV θ τ₀ f τ y‖ₑ ^ 2 :=
        ((measurable_pairSum hw _).comp measurable_snd).mul (hV τ)
      rw [← lintegral_add_left h2]
      exact lintegral_congr fun y => (add_mul _ _ _).symm
    have h3 : ∀ τ, Measurable fun y : P × (ι → Pt d q) =>
        (pairSum w (spSet τ) y.2 + pairSum w (spSet τ)ᶜ y.2) * ‖famV θ τ₀ f τ y‖ₑ ^ 2 := fun τ =>
      (((measurable_pairSum hw _).comp measurable_snd).add
        ((measurable_pairSum hw _).comp measurable_snd)).mul (hV τ)
    simp_rw [h1]
    rw [← lintegral_finsetSum _ fun τ _ => h3 τ,
      ← lintegral_finsetSum _ fun τ _ => measurable_intG hw hθ hfm τ]
    refine lintegral_congr fun y => ?_
    simp_rw [pairSum_spSet]
    unfold intG
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun τ i =>
      ∑ j ∈ Finset.univ.erase i, w ((y.2 i).1 - (y.2 j).1) * pairK θ τ₀ f i j τ y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (f := fun τ j =>
      w ((y.2 i).1 - (y.2 j).1) * pairK θ τ₀ f i j τ y)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_sum, ← sum_same_famV θ y (Finset.ne_of_mem_erase hj).symm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  · intro τ ρ p z
    unfold intG
    simp only [pairK_comp hf, Function.comp_apply]
    rw [← Equiv.sum_comp ρ fun i => ∑ j ∈ Finset.univ.erase i,
      w ((z i).1 - (z j).1) * pairK θ τ₀ f i j τ (p, z)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_equiv ρ (fun j => ?_) fun j _ => rfl
    simp
  · intro τ h y
    unfold intG
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have h' : ¬ ∃ π : Equiv.Perm ι, (τ ∘ Equiv.swap i j) ∘ π = τ₀ := by
      rintro ⟨π, hπ⟩
      exact h ⟨Equiv.swap i j * π, by rw [← hπ]; ext1 k; simp⟩
    unfold pairK excH
    simp only [famW_zero h, famW_zero h']
    simp

end family

end GCOT
