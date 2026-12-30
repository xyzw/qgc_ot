import GCOT.Split

/-!
# Adding one particle to a fermionic system

Let `g` be a wave function which is antisymmetric in the particles of `T \ {i₀}`, and such that
`i₀` is the only particle of `T` located in a region `U`, on the support of `g`. Then the
antisymmetrization of `g` in the particles of `T` has the same mass, the same kinetic energy and the
same expectations of symmetric observables as `g`. This is the main point of the proof of the
one-particle transfer theorem for fermions (`thm:transfer_fermions`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

lemma enorm_sum_sq_of_disjoint {A : Type*} (T : Finset A) (a : A → ℂ)
    (h : ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → a p = 0 ∨ a p' = 0) :
    ‖∑ p ∈ T, a p‖ₑ ^ 2 = ∑ p ∈ T, ‖a p‖ₑ ^ 2 := by
  by_cases h0 : ∀ p ∈ T, a p = 0
  · rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun p hp => by rw [h0 p hp]; simp]; simp
  · push Not at h0
    obtain ⟨p, hp, hne⟩ := h0
    have h1 : ∀ p' ∈ T, p' ≠ p → a p' = 0 := fun p' hp' hpp =>
      (h p' hp' p hp hpp).resolve_right hne
    rw [Finset.sum_eq_single_of_mem p hp h1, Finset.sum_eq_single_of_mem p hp
      fun p' hp' hpp => by rw [h1 p' hp' hpp]; simp]

/-- The antisymmetrization in the particles of `T`, when `i₀` is the only particle of `T` for which
`g` is not already antisymmetric. -/
noncomputable def asym (T : Finset ι) (i₀ : ι) (g : P × (ι → Pt d q) → ℂ)
    (z : P × (ι → Pt d q)) : ℂ :=
  ((√(T.card : ℝ))⁻¹ : ℝ) * ∑ p ∈ T, ((Equiv.Perm.sign (Equiv.swap i₀ p) : ℤ) : ℂ)
    * g (z.1, z.2 ∘ Equiv.swap i₀ p)

variable {T : Finset ι} {i₀ : ι} {g : P × (ι → Pt d q) → ℂ}

lemma measurable_comp_perm (hg : Measurable g) (π : Equiv.Perm ι) :
    Measurable fun z : P × (ι → Pt d q) => g (z.1, z.2 ∘ π) :=
  hg.comp (measurable_fst.prodMk ((measurePreserving_relabel π).measurable.comp measurable_snd))

lemma measurable_asym (hg : Measurable g) : Measurable (asym T i₀ g) := by
  unfold asym
  exact (Finset.measurable_fun_sum _ fun p _ =>
    (measurable_comp_perm hg _).const_mul _).const_mul _

lemma swap_mem (h0 : i₀ ∈ T) {p j : ι} (hp : p ∈ T) (hj : j ∈ T) : Equiv.swap i₀ p j ∈ T := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

/-- On the support of `g`, the particle `i₀` is the only one of `T` in the region `U`. -/
def Excl (T : Finset ι) (i₀ : ι) (U : Pt d q → Prop) (g : P × (ι → Pt d q) → ℂ) : Prop :=
  ∀ z, g z ≠ 0 → U (z.2 i₀) ∧ ∀ j ∈ T, j ≠ i₀ → ¬ U (z.2 j)

lemma Excl.swap {U : Pt d q → Prop} (h : Excl T i₀ U g) (h0 : i₀ ∈ T) {p : ι} (hp : p ∈ T)
    {x : P} {z : ι → Pt d q} (hne : g (x, z ∘ Equiv.swap i₀ p) ≠ 0) :
    U (z p) ∧ ∀ j ∈ T, j ≠ p → ¬ U (z j) := by
  obtain ⟨h1, h2⟩ := h _ hne
  refine ⟨by simpa using h1, fun j hj hjp => ?_⟩
  have h3 := h2 (Equiv.swap i₀ p j) (swap_mem h0 hp hj) (by
    intro h4
    apply hjp
    have := congrArg (Equiv.swap i₀ p) h4
    simpa using this)
  simpa using h3

lemma enorm_const_sq (n : ℕ) (hn : n ≠ 0) :
    ‖(((√(n : ℝ))⁻¹ : ℝ) : ℂ)‖ₑ ^ 2 = (n : ℝ≥0∞)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Flow.enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hn'.le, ENNReal.ofReal_inv_of_pos hn', ENNReal.ofReal_natCast]

lemma enorm_sign_mul (π : Equiv.Perm ι) (x : ℂ) :
    ‖((Equiv.Perm.sign π : ℤ) : ℂ) * x‖ₑ = ‖x‖ₑ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

lemma enorm_asym_sq {U : Pt d q → Prop} (h : Excl T i₀ U g) (h0 : i₀ ∈ T)
    (z : P × (ι → Pt d q)) :
    ‖asym T i₀ g z‖ₑ ^ 2
      = (T.card : ℝ≥0∞)⁻¹ * ∑ p ∈ T, ‖g (z.1, z.2 ∘ Equiv.swap i₀ p)‖ₑ ^ 2 := by
  have hT : T.card ≠ 0 := Finset.card_ne_zero_of_mem h0
  unfold asym
  rw [eNorm_mul, mul_pow, enorm_const_sq _ hT, enorm_sum_sq_of_disjoint]
  · simp_rw [enorm_sign_mul]
  · intro p hp p' hp' hne
    by_contra hcon
    push Not at hcon
    have h1 := h.swap h0 hp (right_ne_zero_of_mul hcon.1)
    have h2 := h.swap h0 hp' (right_ne_zero_of_mul hcon.2)
    exact h2.2 p hp hne h1.1

/-- Expectations of symmetric observables. -/
lemma expect_asym {U : Pt d q → Prop} (h : Excl T i₀ U g) (h0 : i₀ ∈ T) (hg : Measurable g)
    {O : (ι → Pt d q) → ℝ≥0∞} (hO : Measurable O)
    (hs : ∀ p ∈ T, ∀ z, O (z ∘ Equiv.swap i₀ p) = O z) :
    expect μ (asym T i₀ g) O = expect μ g O := by
  have hT : T.card ≠ 0 := Finset.card_ne_zero_of_mem h0
  have hT' : (T.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hT
  unfold expect
  simp_rw [enorm_asym_sq h h0]
  have e1 : ∀ z : P × (ι → Pt d q), O z.2 * ((T.card : ℝ≥0∞)⁻¹
      * ∑ p ∈ T, ‖g (z.1, z.2 ∘ Equiv.swap i₀ p)‖ₑ ^ 2)
      = (T.card : ℝ≥0∞)⁻¹ * ∑ p ∈ T, O z.2 * ‖g (z.1, z.2 ∘ Equiv.swap i₀ p)‖ₑ ^ 2 := by
    intro z; rw [mul_left_comm, Finset.mul_sum]
  simp_rw [e1]
  have hm : ∀ p, Measurable fun z : P × (ι → Pt d q) =>
      O z.2 * ‖g (z.1, z.2 ∘ Equiv.swap i₀ p)‖ₑ ^ 2 := fun p =>
    (hO.comp measurable_snd).mul ((measurable_comp_perm hg _).eNorm.pow_const 2)
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hT'), lintegral_finsetSum _ fun p _ => hm p]
  have e2 : ∀ p ∈ T, ∫⁻ z, O z.2 * ‖g (z.1, z.2 ∘ Equiv.swap i₀ p)‖ₑ ^ 2 ∂(μ.prod (confMeas d q ι))
      = ∫⁻ z, O z.2 * ‖g z‖ₑ ^ 2 ∂(μ.prod (confMeas d q ι)) := by
    intro p hp
    have hF : Measurable fun z : P × (ι → Pt d q) => O z.2 * ‖g z‖ₑ ^ 2 :=
      (hO.comp measurable_snd).mul (hg.eNorm.pow_const 2)
    have hmp := (MeasurePreserving.id μ).prod
      (measurePreserving_relabel (d := d) (q := q) (Equiv.swap i₀ p))
    rw [← hmp.lintegral_comp hF]
    refine lintegral_congr fun z => ?_
    show _ = O (z.2 ∘ Equiv.swap i₀ p) * _
    rw [hs p hp]; rfl
  rw [Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hT' (ENNReal.natCast_ne_top _), one_mul]

lemma kin_comp_perm (hg : Measurable g) (π : Equiv.Perm ι) :
    kin μ (fun z : P × (ι → Pt d q) => g (z.1, z.2 ∘ π)) = kin μ g := by
  unfold kin
  rw [← Equiv.sum_comp π.symm fun i => kinOne μ i g]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmp := (MeasurePreserving.id μ).prod (measurePreserving_relabel (d := d) (q := q) π)
  refine kinOne_comp μ μ (e := Prod.map id fun z : ι → Pt d q => z ∘ π) hmp (π.symm j) j ?_ hg
  intro v p z
  simp only [Prod.map, id]
  rw [moveOne_comp, Equiv.apply_symm_apply]

/-- The antisymmetrization does not increase the kinetic energy. -/
lemma kin_asym_le {U : Pt d q → Prop} (h : Excl T i₀ U g) (h0 : i₀ ∈ T) (hg : Measurable g) :
    kin μ (asym T i₀ g) ≤ kin μ g := by
  have hT : T.card ≠ 0 := Finset.card_ne_zero_of_mem h0
  have hT' : (T.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hT
  have hinv : (T.card : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hT'
  have main : ∀ m, kinOne μ m (asym T i₀ g)
      ≤ (T.card : ℝ≥0∞)⁻¹ * ∑ p ∈ T, kinOne μ m
        (fun z : P × (ι → Pt d q) => g (z.1, z.2 ∘ Equiv.swap i₀ p)) := by
    intro m
    unfold kinOne
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => iSup_le fun k => ?_
    set τ := (partFlow d q ι m (coord c)).prodRight μ with hτ
    have e1 : ∀ z, ‖asym T i₀ g (τ.act (step k) z) - asym T i₀ g z‖ₑ ^ 2
        = (T.card : ℝ≥0∞)⁻¹ * ∑ p ∈ T, ‖g ((τ.act (step k) z).1,
            (τ.act (step k) z).2 ∘ Equiv.swap i₀ p) - g (z.1, z.2 ∘ Equiv.swap i₀ p)‖ₑ ^ 2 := by
      intro z
      unfold asym
      rw [← mul_sub, ← Finset.sum_sub_distrib, eNorm_mul, mul_pow, enorm_const_sq _ hT,
        enorm_sum_sq_of_disjoint]
      · simp_rw [← mul_sub, enorm_sign_mul]
      · intro p hp p' hp' hne
        by_contra hcon
        simp only [← mul_sub] at hcon
        push Not at hcon
        have c1 := right_ne_zero_of_mul hcon.1
        have c2 := right_ne_zero_of_mul hcon.2
        have hz : ∀ j, j ≠ m → (τ.act (step k) z).2 j = z.2 j := fun j hj =>
          moveOne_of_ne hj _ _
        -- the two terms cannot be non-zero for the same configuration
        have key : ∀ (y y' : P × (ι → Pt d q)), (∀ j, j ≠ m → y.2 j = y'.2 j) →
            g (y.1, y.2 ∘ Equiv.swap i₀ p) ≠ 0 → g (y'.1, y'.2 ∘ Equiv.swap i₀ p') ≠ 0 → False := by
          intro y y' hy h1 h2
          have h1 := h.swap h0 hp h1
          have h2 := h.swap h0 hp' h2
          have i1 : p = m := by
            by_contra hcon
            have := h2.2 p hp hne
            rw [← hy p hcon] at this
            exact this h1.1
          have i2 : p' = m := by
            by_contra hcon
            have := h1.2 p' hp' hne.symm
            rw [hy p' hcon] at this
            exact this h2.1
          exact hne (i1.trans i2.symm)
        set y := τ.act (step k) z with hy
        have d1 : g (y.1, y.2 ∘ Equiv.swap i₀ p) ≠ 0 ∨ g (z.1, z.2 ∘ Equiv.swap i₀ p) ≠ 0 := by
          by_contra hc; push Not at hc; rw [hc.1, hc.2, sub_zero] at c1; exact c1 rfl
        have d2 : g (y.1, y.2 ∘ Equiv.swap i₀ p') ≠ 0 ∨ g (z.1, z.2 ∘ Equiv.swap i₀ p') ≠ 0 := by
          by_contra hc; push Not at hc; rw [hc.1, hc.2, sub_zero] at c2; exact c2 rfl
        rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2
        · exact key y y (fun _ _ => rfl) d1 d2
        · exact key y z hz d1 d2
        · exact key z y (fun j hj => (hz j hj).symm) d1 d2
        · exact key z z (fun _ _ => rfl) d1 d2
    unfold Flow.quot Flow.incr
    simp_rw [e1]
    have hm : ∀ p, Measurable fun z : P × (ι → Pt d q) => ‖g ((τ.act (step k) z).1,
            (τ.act (step k) z).2 ∘ Equiv.swap i₀ p) - g (z.1, z.2 ∘ Equiv.swap i₀ p)‖ₑ ^ 2 := by
      intro p
      have h1 := measurable_comp_perm (d := d) (q := q) hg (Equiv.swap i₀ p)
      exact ((h1.comp (τ.mp (step k)).measurable).sub h1).eNorm.pow_const 2
    rw [lintegral_const_mul' _ _ hinv, lintegral_finsetSum _ fun p _ => hm p, mul_left_comm,
      Finset.mul_sum]
    gcongr with p hp
    exact τ.quot_le_energy (fun z : P × (ι → Pt d q) => g (z.1, z.2 ∘ Equiv.swap i₀ p)) k
  unfold kin
  refine (Finset.sum_le_sum fun m _ => main m).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  have e2 : ∀ p ∈ T, ∑ m, kinOne μ m (fun z : P × (ι → Pt d q) => g (z.1, z.2 ∘ Equiv.swap i₀ p))
      = kin μ g := fun p _ => kin_comp_perm μ hg _
  rw [Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hT' (ENNReal.natCast_ne_top _), one_mul]
  rfl

/-- The antisymmetrization is antisymmetric in the particles of `T`. -/
lemma adm_asym (h0 : i₀ ∈ T) (hg : Stat.fermion.Adm (T.erase i₀) g) :
    Stat.fermion.Adm T (asym T i₀ g) := by
  intro π hπ x z
  have hπT : ∀ p, p ∈ T → π p ∈ T := by
    intro p hp
    by_contra hcon
    have h1 := hπ _ hcon
    exact hcon (by rw [π.injective h1]; exact hp)
  unfold asym
  simp only
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun p _ => π p) (fun p hp => hπT p hp) (fun _ _ _ _ h => π.injective h)
    (fun p' hp' => ?_) (fun p hp => ?_)
  · refine ⟨π.symm p', ?_, by simp⟩
    by_contra hcon
    have := hπ _ hcon
    rw [Equiv.apply_symm_apply] at this
    exact hcon (this ▸ hp')
  · set ρ : Equiv.Perm ι := Equiv.swap i₀ (π p) * π * Equiv.swap i₀ p with hρ
    have h1 : (z ∘ π) ∘ Equiv.swap i₀ p = (z ∘ Equiv.swap i₀ (π p)) ∘ ρ := by
      ext1 j
      simp [hρ]
    have h2 : ∀ i, i ∉ T.erase i₀ → ρ i = i := by
      intro i hi
      by_cases hi0 : i = i₀
      · subst hi0; simp [hρ]
      · have hiT : i ∉ T := fun h => hi (Finset.mem_erase.2 ⟨hi0, h⟩)
        have e1 : Equiv.swap i₀ p i = i :=
          Equiv.swap_apply_of_ne_of_ne hi0 (fun h => hiT (h ▸ hp))
        have e2 : Equiv.swap i₀ (π p) i = i :=
          Equiv.swap_apply_of_ne_of_ne hi0 (fun h => hiT (h ▸ hπT p hp))
        simp [hρ, Equiv.Perm.mul_apply, e1, hπ i hiT, e2]
    rw [h1, hg ρ h2 x (z ∘ Equiv.swap i₀ (π p)), ← mul_assoc, ← mul_assoc]
    congr 1
    have h3 : Equiv.Perm.sign (Equiv.swap i₀ p) * Equiv.Perm.sign ρ
        = Equiv.Perm.sign π * Equiv.Perm.sign (Equiv.swap i₀ (π p)) := by
      rw [hρ, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul]
      have : Equiv.Perm.sign (Equiv.swap i₀ p) * Equiv.Perm.sign (Equiv.swap i₀ p) = 1 :=
        Int.units_mul_self _
      calc _ = (Equiv.Perm.sign (Equiv.swap i₀ p) * Equiv.Perm.sign (Equiv.swap i₀ p))
            * (Equiv.Perm.sign π * Equiv.Perm.sign (Equiv.swap i₀ (π p))) := by
              simp only [mul_comm, mul_left_comm]
        _ = _ := by rw [this, one_mul]
    exact_mod_cast congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) h3

/-- The antisymmetrization preserves the antisymmetry in the other particles. -/
lemma adm_asym_of_disjoint {S : Finset ι} (hST : Disjoint S T) (h0 : i₀ ∈ T)
    (hg : Stat.fermion.Adm S g) : Stat.fermion.Adm S (asym T i₀ g) := by
  intro π hπ x z
  unfold asym
  simp only
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1 : (z ∘ π) ∘ Equiv.swap i₀ p = (z ∘ Equiv.swap i₀ p) ∘ π := by
    ext1 j
    have hc : π (Equiv.swap i₀ p j) = Equiv.swap i₀ p (π j) := by
      have f0 : π i₀ = i₀ := hπ _ fun h => Finset.disjoint_left.1 hST h h0
      have f1 : π p = p := hπ _ fun h => Finset.disjoint_left.1 hST h hp
      rw [π.injective.map_swap, f0, f1]
    simp [hc]
  rw [h1, hg π hπ]; ring

end GCOT
