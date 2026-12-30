import GCOT.Random

/-!
# Finiteness of the universal functional

* `hoffmann_ostenhof`: the inequality `∫ |∇√ρ_Γ|² ≤ 𝒯(Γ)` of `lem:HO`, for all states;
* `universalF_lt_top_iff_boson`: for a bounded cost and for bosons, `F^ħ(ρ) < ∞` if and only if
  `√ρ ∈ H¹(ℝ^d)` (first part of `thm:support_bounded_quantum`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- The translations of `ℝ^d` in the direction `v`. -/
noncomputable def transFlow {d : ℕ} (v : X d) : Flow (X d) volume where
  act t x := x + t • v
  act_zero x := by simp
  act_add s t x := by simp [add_smul, add_comm, add_left_comm]
  mp t := measurePreserving_add_right volume _

/-- The integral `∫ |∇u|²`, defined with difference quotients. -/
noncomputable def gradE {d : ℕ} (u : X d → ℝ) : ℝ≥0∞ := ∑ c : Fin d, (transFlow (coord c)).energy u

/-- `√ρ ∈ H¹(ℝ^d)`, for a finite measure `ρ`: there is a function `u = √ρ ≥ 0` such that
`ρ = u² dx` and `∫ |∇u|² < ∞`. -/
def SqrtH1 {d : ℕ} (ρ : Measure (X d)) : Prop :=
  ∃ u : X d → ℝ, Measurable u ∧ (∀ x, 0 ≤ u x) ∧ ρ = volume.withDensity (fun x => ‖u x‖ₑ ^ 2) ∧
    gradE u < ∞

/-! ### General facts on marginals -/

lemma lintegral_mul_marg {P Z E : Type*} [MeasurableSpace P] [MeasurableSpace Z]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] (μ : Measure P) [SFinite μ]
    (ν : Measure Z) [SFinite ν] {f : P × Z → E} (hf : Measurable f)
    (hfin : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞) {φ : Z → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x * ‖Flow.marg μ f x‖ₑ ^ 2 ∂ν = ∫⁻ z, φ z.2 * ‖f z‖ₑ ^ 2 ∂(μ.prod ν) := by
  have hm : Measurable fun z => ‖f z‖ₑ ^ 2 := hf.eNorm.pow_const 2
  have hae : ∀ᵐ z ∂ν, ∫⁻ p, ‖f (p, z)‖ₑ ^ 2 ∂μ ≠ ∞ := by
    rw [lintegral_prod_symm' _ hm] at hfin
    filter_upwards [ae_lt_top (hm.lintegral_prod_left') hfin] with z hz using hz.ne
  have hm0 : Measurable fun z : P × Z => φ z.2 * ‖f z‖ₑ ^ 2 := (hφ.comp measurable_snd).mul hm
  rw [lintegral_prod_symm' _ hm0]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with x hx
  have hm1 : Measurable fun p => ‖f (p, x)‖ₑ ^ 2 := hm.comp measurable_prodMk_right
  rw [Flow.enorm_marg_sq μ f x hx, lintegral_const_mul _ hm1]

lemma lintegral_countable_prod {J Z : Type*} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]
    {H : J × Z → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H z ∂((Measure.count : Measure J).prod ν) = ∑' j, ∫⁻ z, H (j, z) ∂ν := by
  rw [lintegral_prod _ hH.aemeasurable, lintegral_count]

lemma energy_countable_prod_le {J Z : Type*} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] [MeasurableSpace Z] {ν : Measure Z} [SFinite ν] (τ : Flow Z ν)
    {f : J × Z → ℝ} (hf : Measurable f) :
    (τ.prodRight (Measure.count : Measure J)).energy f ≤ ∑' j, τ.energy fun z => f (j, z) := by
  refine iSup_le fun k => ?_
  have h1 : Measurable fun w => ‖f ((τ.prodRight (Measure.count : Measure J)).act (step k) w)
      - f w‖ₑ ^ 2 := ((hf.comp (Flow.mp _ _).measurable).sub hf).eNorm.pow_const 2
  unfold Flow.quot Flow.incr
  rw [lintegral_countable_prod ν h1, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun j => τ.quot_le_energy (fun z => f (j, z)) k

/-! ### The Hoffmann-Ostenhof inequality -/

section ho

variable {d q : ℕ} {s : Stat}

/-- The square root of the density of one particle of a component. -/
lemma Comp.exists_marg {n : ℕ} (C : Comp d q s n) (i : Fin n) :
    ∃ u : X d → ℝ, Measurable u ∧ (∀ φ : X d → ℝ≥0∞, Measurable φ →
      ∫⁻ x, φ x * ‖u x‖ₑ ^ 2 = C.ex fun z => φ (z i).1) ∧ gradE u ≤ kinOne C.μ i C.ψ := by
  let S : Finset (Fin n) := {i}
  let e : Fin 1 ≃ {k // k ∈ S} :=
    ⟨fun _ => ⟨i, Finset.mem_singleton_self i⟩, fun _ => 0, fun _ => Subsingleton.elim _ _,
      fun k => Subtype.ext (Finset.mem_singleton.1 k.2).symm⟩
  let ν := restMeas C.μ d q S
  let κ : ((C.Ω × ({k // ¬ k ∈ S} → Pt d q)) × Fin q) × X d
      → (C.Ω × ({k // ¬ k ∈ S} → Pt d q)) × (Fin 1 → Pt d q) :=
    fun y => (y.1.1, fun _ => (y.2, y.1.2))
  have hκ : MeasurePreserving κ ((ν.prod (Measure.count : Measure (Fin q))).prod volume)
      (ν.prod (confMeas d q (Fin 1))) := by
    have k1 := measurePreserving_prodAssoc ν (Measure.count : Measure (Fin q))
      (volume : Measure (X d))
    have k0 : MeasurePreserving (fun p : Pt d q => fun _ : Fin 1 => p) (ptMeas d q)
        (confMeas d q (Fin 1)) := by
      have h := (measurePreserving_funUnique (ptMeas d q) (Fin 1)).symm
      have e0 : (fun p : Pt d q => fun _ : Fin 1 => p)
          = ⇑(MeasurableEquiv.funUnique (Fin 1) (Pt d q)).symm := by
        ext1 p
        apply (MeasurableEquiv.funUnique (Fin 1) (Pt d q)).injective
        rw [MeasurableEquiv.apply_symm_apply]; rfl
      rw [e0]
      unfold confMeas
      convert h
    have k2 : MeasurePreserving (fun p : Fin q × X d => fun _ : Fin 1 => ((p.2, p.1) : Pt d q))
        ((Measure.count : Measure (Fin q)).prod (volume : Measure (X d)))
        (confMeas d q (Fin 1)) := k0.comp Measure.measurePreserving_swap
    exact ((MeasurePreserving.id ν).prod k2).comp k1
  let g := C.ψ ∘ glue C.Ω d q S e
  have hg : Measurable g := C.meas.comp (measurePreserving_glue C.μ S e).measurable
  have hh : Measurable (g ∘ κ) := hg.comp hκ.measurable
  have hfin : ∫⁻ z, ‖(g ∘ κ) z‖ₑ ^ 2
      ∂((ν.prod (Measure.count : Measure (Fin q))).prod volume) ≠ ∞ := by
    have h1 := hκ.lintegral_comp (f := fun z => ‖g z‖ₑ ^ 2) (hg.eNorm.pow_const 2)
    have h2 : mass ν g = mass C.μ C.ψ := mass_glue C.μ S e C.meas
    intro htop
    exact C.fin (h2.symm.trans (h1.symm.trans htop))
  refine ⟨Flow.marg (ν.prod (Measure.count : Measure (Fin q))) (g ∘ κ),
    Flow.measurable_marg _ hh, fun φ hφ => ?_, ?_⟩
  · rw [lintegral_mul_marg _ _ hh hfin hφ]
    have hF : Measurable fun x : Fin 1 → Pt d q => φ (x 0).1 := hφ.comp (by fun_prop)
    have h1 := hκ.lintegral_comp (f := fun z => φ (z.2 0).1 * ‖g z‖ₑ ^ 2)
      ((hF.comp measurable_snd).mul (hg.eNorm.pow_const 2))
    exact h1.trans (expect_glue C.μ S e C.meas hF)
  · have h2 : kinOne ν 0 g = kinOne C.μ i C.ψ := kinOne_glue C.μ S e 0 C.meas
    rw [← h2]
    unfold gradE kinOne
    refine Finset.sum_le_sum fun c _ => ?_
    refine ((transFlow (coord c)).energy_marg_le _ hh hfin).trans (le_of_eq ?_)
    refine Flow.energy_comp _ _ hκ (fun t y => ?_) hg
    refine Prod.ext rfl ?_
    ext1 j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact (moveOne_same (0 : Fin 1) (t • coord c) (κ y).2).symm

lemma Comp.ex_oneSum {n : ℕ} (C : Comp d q s n) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    C.ex (oneSum φ Finset.univ) = ∑ i, C.ex fun z => φ (z i).1 := by
  have hm : ∀ i : Fin n, Measurable fun z : Fin n → Pt d q => φ (z i).1 := fun i =>
    hφ.comp (by fun_prop)
  simp_rw [← C.lintegral_law (measurable_oneSum hφ _), ← C.lintegral_law (hm _)]
  unfold oneSum
  exact lintegral_finsetSum _ fun i _ => hm i

lemma tsum_dite_lt (n : ℕ) (a : Fin n → ℝ≥0∞) :
    ∑' i : ℕ, (if h : i < n then a ⟨i, h⟩ else 0) = ∑ i, a i := by
  rw [tsum_eq_sum (s := Finset.range n), Finset.sum_range]
  · simp
  · intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]

lemma tsum_dite_prod (a : (n : ℕ) → Fin n → ℝ≥0∞) :
    ∑' p : ℕ × ℕ, (if h : p.2 < p.1 then a p.1 ⟨p.2, h⟩ else 0) = ∑' n, ∑ i, a n i :=
  (tsum_prod (f := fun n i : ℕ => if h : i < n then a n ⟨i, h⟩ else 0)).trans
    (tsum_congr fun n => tsum_dite_lt n (a n))

/-- **Hoffmann-Ostenhof inequality** (`lem:HO`): the density of a state `Γ` of finite mass is of the
form `ρ_Γ = u² dx` with `u = √ρ_Γ ≥ 0` and `∫ |∇√ρ_Γ|² ≤ 𝒯(Γ)`. -/
theorem hoffmann_ostenhof (Γ : GC d q s) (hfin : Γ.dens Set.univ ≠ ∞) :
    ∃ u : X d → ℝ, Measurable u ∧ (∀ x, 0 ≤ u x) ∧
      Γ.dens = volume.withDensity (fun x => ‖u x‖ₑ ^ 2) ∧ gradE u ≤ Γ.kinetic := by
  choose U hU1 hU2 hU3 using fun (n : ℕ) (i : Fin n) => (Γ n).exists_marg i
  let f : (ℕ × ℕ) × X d → ℝ := fun y =>
    if h : y.1.2 < y.1.1 then U y.1.1 ⟨y.1.2, h⟩ y.2 else 0
  have hf : Measurable f := by
    refine measurable_from_prod_countable_right fun p => ?_
    by_cases h : p.2 < p.1
    · simpa [f, h] using hU1 p.1 ⟨p.2, h⟩
    · simp [f, h]
  have key : ∀ φ : X d → ℝ≥0∞, Measurable φ →
      ∫⁻ z, φ z.2 * ‖f z‖ₑ ^ 2 ∂((Measure.count : Measure (ℕ × ℕ)).prod volume)
        = ∫⁻ x, φ x ∂Γ.dens := by
    intro φ hφ
    have hm : Measurable fun z : (ℕ × ℕ) × X d => φ z.2 * ‖f z‖ₑ ^ 2 :=
      (hφ.comp measurable_snd).mul (hf.eNorm.pow_const 2)
    rw [lintegral_countable_prod _ hm, GC.lintegral_dens]
    have h1 : ∀ p : ℕ × ℕ, ∫⁻ x, φ x * ‖f (p, x)‖ₑ ^ 2
        = if h : p.2 < p.1 then (Γ p.1).ex (fun z => φ (z ⟨p.2, h⟩).1) else 0 := by
      intro p
      by_cases h : p.2 < p.1
      · simp only [f, h, dite_true]; exact hU2 p.1 ⟨p.2, h⟩ φ hφ
      · simp [f, h]
    rw [tsum_congr h1]
    refine (tsum_dite_prod fun n i => (Γ n).ex fun z => φ (z i).1).trans ?_
    refine tsum_congr fun n => ?_
    rw [(Γ n).lintegral_dens hφ, (Γ n).ex_oneSum hφ]
  have hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂((Measure.count : Measure (ℕ × ℕ)).prod volume) ≠ ∞ := by
    have := key 1 measurable_one
    simp only [Pi.one_apply, one_mul, lintegral_one] at this
    rw [this]; exact hfin
  set u := Flow.marg (Measure.count : Measure (ℕ × ℕ)) f with hu
  have hum : Measurable u := Flow.measurable_marg _ hf
  refine ⟨u, hum, fun x => Real.sqrt_nonneg _, ?_, ?_⟩
  · refine Comp.measure_ext_lintegral fun φ hφ => ?_
    have hm : Measurable fun x => ‖u x‖ₑ ^ 2 := hum.eNorm.pow_const 2
    rw [lintegral_withDensity_eq_lintegral_mul _ hm hφ, ← key φ hφ,
      ← lintegral_mul_marg _ _ hf hf2 hφ]
    exact lintegral_congr fun x => mul_comm _ _
  · have h1 : gradE u ≤ ∑' p : ℕ × ℕ, gradE fun x => f (p, x) := by
      unfold gradE
      rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      refine Finset.sum_le_sum fun c _ => ?_
      exact ((transFlow (coord c)).energy_marg_le _ hf hf2).trans (energy_countable_prod_le _ hf)
    have h0 : gradE (fun _ : X d => (0 : ℝ)) = 0 := by simp [gradE]
    have h2 : ∀ p : ℕ × ℕ, gradE (fun x => f (p, x))
        ≤ if h : p.2 < p.1 then kinOne (Γ p.1).μ ⟨p.2, h⟩ (Γ p.1).ψ else 0 := by
      intro p
      by_cases h : p.2 < p.1
      · simp only [f, h, dite_true]; exact hU3 p.1 ⟨p.2, h⟩
      · simp [f, h, h0]
    exact h1.trans ((tsum_le_tsum h2).trans
      (tsum_dite_prod fun n i => kinOne (Γ n).μ i (Γ n).ψ).le)

end ho

/-- If `F^ħ(ρ) < ∞` with `ħ > 0`, then `√ρ ∈ H¹`. This holds for bosons and fermions and for all
costs `w ≥ 0`. -/
theorem sqrtH1_of_universalF_lt_top {d q : ℕ} {s : Stat} {ħ : ℝ} (hħ : 0 < ħ) {w : X d → ℝ≥0∞}
    {ρ : Measure (X d)} [IsFiniteMeasure ρ] (h : GC.universalF d q s ħ w ρ < ∞) : SqrtH1 ρ := by
  unfold GC.universalF at h
  simp only [iInf_lt_iff] at h
  obtain ⟨Γ, -, h2, h3⟩ := h
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hoffmann_ostenhof Γ (by rw [h2]; exact measure_ne_top _ _)
  refine ⟨u, hu1, hu2, h2 ▸ hu3, hu4.trans_lt ?_⟩
  have h4 : ENNReal.ofReal (ħ ^ 2) * Γ.kinetic < ∞ := lt_of_le_of_lt le_self_add h3
  by_contra h5
  rw [not_lt, top_le_iff] at h5
  rw [h5, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at h4
  exact lt_irrefl _ h4

/-! ### Products of one-particle functions -/

section product

variable {d q : ℕ}

lemma lintegral_prod_conf (n : ℕ) (G : Fin n → Pt d q → ℝ≥0∞) (hG : ∀ i, Measurable (G i)) :
    ∫⁻ z, ∏ i, G i (z i) ∂(confMeas d q (Fin n)) = ∏ i, ∫⁻ p, G i p ∂(ptMeas d q) := by
  induction n with
  | zero =>
    simp [confMeas]
  | succ n ih =>
    have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ptMeas d q) 0
    have hT : Measurable fun x : Fin n → Pt d q => ∏ i, G i.succ (x i) :=
      Finset.measurable_fun_prod _ fun i _ => (hG _).comp (measurable_pi_apply i)
    have hm : Measurable fun p : Pt d q × (Fin n → Pt d q) =>
        G 0 p.1 * ∏ i, G i.succ (p.2 i) :=
      ((hG 0).comp measurable_fst).mul (hT.comp measurable_snd)
    have h2 := h1.lintegral_comp hm
    rw [Fin.prod_univ_succ, ← ih (fun i => G i.succ) fun i => hG _]
    have h3 := lintegral_prod_mul (μ := ptMeas d q) (ν := confMeas d q (Fin n))
      (hG 0).aemeasurable hT.aemeasurable
    rw [← h3]
    refine Eq.trans (lintegral_congr fun z => ?_) h2
    rw [Fin.prod_univ_succ]; rfl

variable [NeZero q]

/-- A function of the position, with the spin in the first state. -/
noncomputable def spinUp (u : X d → ℝ) (p : Pt d q) : ℂ := if p.2 = 0 then (u p.1 : ℂ) else 0

lemma measurable_spinUp {u : X d → ℝ} (hu : Measurable u) : Measurable (spinUp (q := q) u) := by
  unfold spinUp
  exact Measurable.ite (measurable_snd (measurableSet_singleton 0))
    (Complex.measurable_ofReal.comp (hu.comp measurable_fst)) measurable_const

lemma lintegral_spinUp {g : X d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p : Pt d q, (if p.2 = 0 then g p.1 else 0) ∂(ptMeas d q) = ∫⁻ x, g x := by
  have hm : Measurable fun p : Pt d q => if p.2 = 0 then g p.1 else 0 :=
    Measurable.ite (measurable_snd (measurableSet_singleton 0)) (hg.comp measurable_fst)
      measurable_const
  unfold ptMeas
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_count, tsum_fintype]
  simp

lemma enorm_spinUp_sq (u : X d → ℝ) (p : Pt d q) :
    ‖spinUp u p‖ₑ ^ 2 = if p.2 = 0 then ‖u p.1‖ₑ ^ 2 else 0 := by
  unfold spinUp
  split_ifs
  · rw [← ofReal_norm, Complex.norm_real, ofReal_norm]
  · simp

lemma enorm_prod_sq {n : ℕ} (f : Fin n → ℂ) : ‖∏ i, f i‖ₑ ^ 2 = ∏ i, ‖f i‖ₑ ^ 2 := by
  simp_rw [Flow.enorm_sq_eq_ofReal]
  rw [norm_prod, ← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]

/-- The wave function `u ⊗ ⋯ ⊗ u`. -/
noncomputable def prodFun (d q : ℕ) [NeZero q] (n : ℕ) (u : X d → ℝ)
    (z : Unit × (Fin n → Pt d q)) : ℂ := ∏ i, spinUp u (z.2 i)

lemma measurable_prodFun (n : ℕ) {u : X d → ℝ} (hu : Measurable u) :
    Measurable (prodFun d q n u) :=
  Finset.measurable_fun_prod _ fun i _ =>
    (measurable_spinUp hu).comp ((measurable_pi_apply i).comp measurable_snd)

lemma lintegral_unit_conf (n : ℕ) {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z.2 ∂((Measure.dirac ()).prod (confMeas d q (Fin n)))
      = ∫⁻ z, F z ∂(confMeas d q (Fin n)) :=
  (measurePreserving_snd (μ := Measure.dirac ())).lintegral_comp hF

/-- Expectation of a function of one particle in the product state. -/
lemma expect_prodFun {n : ℕ} {u : X d → ℝ} (hu : Measurable u) {φ : X d → ℝ≥0∞}
    (hφ : Measurable φ) (i : Fin n) :
    expect (Measure.dirac ()) (prodFun d q n u) (fun z => φ (z i).1)
      = (∫⁻ x, φ x * ‖u x‖ₑ ^ 2) * (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (n - 1) := by
  let G : Fin n → Pt d q → ℝ≥0∞ := fun j p =>
    if p.2 = 0 then (if j = i then φ p.1 * ‖u p.1‖ₑ ^ 2 else ‖u p.1‖ₑ ^ 2) else 0
  have hu2 : Measurable fun x => ‖u x‖ₑ ^ 2 := hu.eNorm.pow_const 2
  have hg : ∀ j, Measurable fun x => if j = i then φ x * ‖u x‖ₑ ^ 2 else ‖u x‖ₑ ^ 2 := by
    intro j; by_cases hj : j = i
    · simpa [hj] using hφ.fun_mul hu2
    · simpa [hj] using hu2
  have hG : ∀ j, Measurable (G j) := fun j =>
    Measurable.ite (measurable_snd (measurableSet_singleton 0)) ((hg j).comp measurable_fst)
      measurable_const
  have hm : Measurable fun z : Fin n → Pt d q => ∏ j, G j (z j) :=
    Finset.measurable_fun_prod _ fun j _ => (hG j).comp (measurable_pi_apply j)
  have h1 : expect (Measure.dirac ()) (prodFun d q n u) (fun z => φ (z i).1)
      = ∫⁻ z, ∏ j, G j (z j) ∂(confMeas d q (Fin n)) := by
    rw [← lintegral_unit_conf n hm]
    unfold expect
    refine lintegral_congr fun z => ?_
    unfold prodFun
    rw [enorm_prod_sq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => G j (z.2 j)) (Finset.mem_univ i), ← mul_assoc]
    congr 1
    · simp only [enorm_spinUp_sq, G, ite_true]; split_ifs <;> simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp only [enorm_spinUp_sq, G, Finset.ne_of_mem_erase hj, ite_false]
  rw [h1, lintegral_prod_conf n G hG, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h2 : ∀ j, ∫⁻ p, G j p ∂(ptMeas d q)
      = ∫⁻ x, if j = i then φ x * ‖u x‖ₑ ^ 2 else ‖u x‖ₑ ^ 2 := fun j =>
    lintegral_spinUp (hg j)
  congr 1
  · rw [h2]; simp
  · rw [Finset.prod_congr rfl (g := fun _ => ∫⁻ x, ‖u x‖ₑ ^ 2) fun j hj => by
      rw [h2]; simp [Finset.ne_of_mem_erase hj]]
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]

lemma mass_prodFun (n : ℕ) {u : X d → ℝ} (hu : Measurable u) :
    mass (Measure.dirac ()) (prodFun d q n u) = (∫⁻ x, ‖u x‖ₑ ^ 2) ^ n := by
  rcases n with _ | n
  · unfold mass prodFun
    simp [confMeas, Measure.prod_apply]
  · have h := expect_prodFun (q := q) hu (φ := 1) measurable_one (0 : Fin (n + 1))
    rw [mass_eq_expect]
    refine Eq.trans h ?_
    simp [pow_succ, mul_comm]

/-- Kinetic energy of one particle in the product state. -/
lemma kinOne_prodFun_le {n : ℕ} {u : X d → ℝ} (hu : Measurable u) (i : Fin n) :
    kinOne (Measure.dirac ()) i (prodFun d q n u)
      ≤ gradE u * (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (n - 1) := by
  unfold kinOne gradE
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => iSup_le fun k => ?_
  set v : X d := step k • coord c with hv
  let D : X d → ℝ≥0∞ := fun x => ‖u (x + v) - u x‖ₑ ^ 2
  have hD : Measurable D := ((hu.comp (measurable_add_const v)).sub hu).eNorm.pow_const 2
  let G : Fin n → Pt d q → ℝ≥0∞ := fun j p =>
    if p.2 = 0 then (if j = i then D p.1 else ‖u p.1‖ₑ ^ 2) else 0
  have hu2 : Measurable fun x => ‖u x‖ₑ ^ 2 := hu.eNorm.pow_const 2
  have hg : ∀ j, Measurable fun x => if j = i then D x else ‖u x‖ₑ ^ 2 := by
    intro j; by_cases hj : j = i
    · simpa [hj] using hD
    · simpa [hj] using hu2
  have hG : ∀ j, Measurable (G j) := fun j =>
    Measurable.ite (measurable_snd (measurableSet_singleton 0)) ((hg j).comp measurable_fst)
      measurable_const
  have hm : Measurable fun z : Fin n → Pt d q => ∏ j, G j (z j) :=
    Finset.measurable_fun_prod _ fun j _ => (hG j).comp (measurable_pi_apply j)
  have h1 : ((partFlow d q (Fin n) i (coord c)).prodRight (Measure.dirac ())).incr
      (prodFun d q n u) (step k) = ∫⁻ z, ∏ j, G j (z j) ∂(confMeas d q (Fin n)) := by
    rw [← lintegral_unit_conf n hm]
    unfold Flow.incr
    refine lintegral_congr fun z => ?_
    have e1 : prodFun d q n u
        (((partFlow d q (Fin n) i (coord c)).prodRight (Measure.dirac ())).act (step k) z)
        = spinUp u (Pt.shift v (z.2 i)) * ∏ j ∈ Finset.univ.erase i, spinUp u (z.2 j) := by
      show ∏ j, spinUp u (moveOne i v z.2 j) = _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), moveOne_same]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by rw [moveOne_of_ne (Finset.ne_of_mem_erase hj)]
    have e2 : prodFun d q n u z
        = spinUp u (z.2 i) * ∏ j ∈ Finset.univ.erase i, spinUp u (z.2 j) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have e3 : ‖∏ j ∈ Finset.univ.erase i, spinUp u (z.2 j)‖ₑ ^ 2
        = ∏ j ∈ Finset.univ.erase i, ‖spinUp u (z.2 j)‖ₑ ^ 2 := by
      simp_rw [Flow.enorm_sq_eq_ofReal]
      rw [norm_prod, ← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    rw [e1, e2, ← sub_mul, eNorm_mul, mul_pow, e3,
      ← Finset.mul_prod_erase _ (fun j => G j (z.2 j)) (Finset.mem_univ i)]
    congr 1
    · simp only [G, D, ite_true, spinUp, Pt.shift_fst, Pt.shift_snd]
      by_cases h : (z.2 i).2 = 0
      · simp only [h, ite_true]
        rw [← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real, ofReal_norm]
      · simp [h]
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp only [enorm_spinUp_sq, G, Finset.ne_of_mem_erase hj, ite_false]
  have h2 : ∀ j, ∫⁻ p, G j p ∂(ptMeas d q) = ∫⁻ x, if j = i then D x else ‖u x‖ₑ ^ 2 := fun j =>
    lintegral_spinUp (hg j)
  have h3 : ∫⁻ z, ∏ j, G j (z j) ∂(confMeas d q (Fin n))
      = (transFlow (coord c)).incr u (step k) * (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (n - 1) := by
    rw [lintegral_prod_conf n G hG, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · rw [h2]; simp only [ite_true]; rfl
    · rw [Finset.prod_congr rfl (g := fun _ => ∫⁻ x, ‖u x‖ₑ ^ 2) fun j hj => by
        rw [h2]; simp [Finset.ne_of_mem_erase hj]]
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
  unfold Flow.quot
  rw [h1, h3, ← mul_assoc]
  gcongr
  exact (transFlow (coord c)).quot_le_energy u k

/-- The bosonic component `|u ⊗ ⋯ ⊗ u⟩⟨u ⊗ ⋯ ⊗ u|`. -/
noncomputable def prodComp (d q : ℕ) [NeZero q] (n : ℕ) {u : X d → ℝ} (hu : Measurable u)
    (hfin : ∫⁻ x, ‖u x‖ₑ ^ 2 ≠ ∞) : Comp d q .boson n where
  Ω := Unit
  mΩ := inferInstance
  μ := Measure.dirac ()
  sf := inferInstance
  ψ := prodFun d q n u
  meas := measurable_prodFun n hu
  symm := by
    intro π ω z
    simp only [Stat.sgn, one_mul, prodFun, Function.comp_apply]
    exact Equiv.prod_comp π fun i => spinUp u (z i)
  fin := by rw [mass_prodFun n hu]; exact ENNReal.pow_ne_top hfin

variable (n : ℕ) {u : X d → ℝ} (hu : Measurable u) (hfin : ∫⁻ x, ‖u x‖ₑ ^ 2 ≠ ∞)

lemma prodComp_trace : (prodComp d q n hu hfin).trace = (∫⁻ x, ‖u x‖ₑ ^ 2) ^ n :=
  mass_prodFun n hu

lemma prodComp_dens {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂(prodComp d q n hu hfin).dens
      = n * (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (n - 1) * ∫⁻ x, φ x * ‖u x‖ₑ ^ 2 := by
  rw [Comp.lintegral_dens _ hφ, Comp.ex_oneSum _ hφ]
  have h : ∀ i, (prodComp d q n hu hfin).ex (fun z => φ (z i).1)
      = (∫⁻ x, φ x * ‖u x‖ₑ ^ 2) * (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (n - 1) := fun i =>
    expect_prodFun hu hφ i
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma prodComp_kinetic_le : (prodComp d q n hu hfin).kinetic
    ≤ n * (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (n - 1) * gradE u := by
  show ∑ i, kinOne (Measure.dirac ()) i (prodFun d q n u) ≤ _
  refine (Finset.sum_le_sum fun i _ => kinOne_prodFun_le (q := q) hu i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end product

/-- The cost of a component is finite if `w` is bounded. -/
lemma Comp.cost_ne_top {d q n : ℕ} {s : Stat} (C : Comp d q s n) {w : X d → ℝ≥0∞} {M : ℝ}
    (hwM : ∀ x, w x ≤ ENNReal.ofReal M) : C.cost w ≠ ∞ := by
  have h : C.cost w ≤ (∑ j : Fin n, ∑ k ∈ Finset.Ioi j, ENNReal.ofReal M) * C.trace := by
    unfold Comp.cost Comp.ex expect Comp.trace mass
    rw [← lintegral_const_mul _ C.measurable_sq]
    refine lintegral_mono fun z => ?_
    gcongr
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hwM _
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ C.trace_ne_top) h
  exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun k _ => ENNReal.ofReal_ne_top

/-- If `√ρ ∈ H¹` and `w` is bounded, then `F^ħ(ρ) < ∞` for bosons: the trial state is the mixture of
the vacuum and of `|u ⊗ ⋯ ⊗ u⟩⟨u ⊗ ⋯ ⊗ u|` with `u` proportional to `√ρ`. -/
theorem universalF_lt_top_of_sqrtH1 {d q : ℕ} [NeZero q] (ħ : ℝ) {w : X d → ℝ≥0∞}
    (hw : Measurable w) {M : ℝ} (hwM : ∀ x, w x ≤ ENNReal.ofReal M) {ρ : Measure (X d)}
    [IsFiniteMeasure ρ] (h : SqrtH1 ρ) : GC.universalF d q .boson ħ w ρ < ∞ := by
  obtain ⟨u, hu, -, hρ, hE⟩ := h
  have hu2 : Measurable fun x => ‖u x‖ₑ ^ 2 := hu.eNorm.pow_const 2
  have hρφ : ∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂ρ = ∫⁻ x, φ x * ‖u x‖ₑ ^ 2 := by
    intro φ hφ
    rw [hρ, lintegral_withDensity_eq_lintegral_mul _ hu2 hφ]
    exact lintegral_congr fun x => mul_comm _ _
  set l := ∫⁻ x, ‖u x‖ₑ ^ 2 with hl
  have hlρ : l = ρ Set.univ := by
    have := hρφ 1 measurable_one
    simpa using this.symm
  have hlfin : l ≠ ∞ := by rw [hlρ]; exact measure_ne_top _ _
  -- it suffices to find a state
  suffices hs : ∃ Γ : GC d q .boson, Γ.tot = 1 ∧ Γ.dens = ρ ∧ Γ.energy ħ w < ∞ by
    obtain ⟨Γ, h1, h2, h3⟩ := hs
    exact lt_of_le_of_lt (iInf_le_of_le Γ (iInf_le_of_le h1 (iInf_le_of_le h2 le_rfl))) h3
  let V : Comp d q .boson 0 := prodComp d q 0 hu hlfin
  have hV1 : V.trace = 1 := by rw [prodComp_trace, pow_zero]
  have hV2 : V.dens = 0 := by
    rw [← Measure.measure_univ_eq_zero, Comp.dens_univ]; simp
  have hV3 : V.energy ħ w < ∞ := by
    unfold Comp.energy
    have h1 : V.kinetic = 0 := by unfold Comp.kinetic kin; simp
    rw [h1, mul_zero, zero_add]
    exact (V.cost_ne_top hwM).lt_top
  by_cases hl0 : l = 0
  · refine ⟨GC.single 0 V, by rw [GC.tot_single, hV1], ?_, by rw [GC.energy_single]; exact hV3⟩
    rw [GC.dens_single, hV2, eq_comm, ← Measure.measure_univ_eq_zero, ← hlρ, hl0]
  -- the number of particles
  obtain ⟨n, hn⟩ : ∃ n : ℕ, l ≤ n :=
    (ENNReal.exists_nat_gt hlfin).imp fun _ h => h.le
  have hn0 : (n : ℝ≥0∞) ≠ 0 := fun h => hl0 (by rw [h] at hn; exact le_bot_iff.1 hn)
  have hn0' : n ≠ 0 := by exact_mod_cast hn0
  set p := (n : ℝ≥0∞) * l ^ (n - 1) with hp
  have hp0 : p ≠ 0 := mul_ne_zero hn0 (pow_ne_zero _ hl0)
  have hpt : p ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.pow_ne_top hlfin)
  have hpi : p⁻¹ * p = 1 := ENNReal.inv_mul_cancel hp0 hpt
  have hpit : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hp0
  set a : ℝ≥0 := (p⁻¹).toNNReal with ha
  have ha' : (a : ℝ≥0∞) = p⁻¹ := ENNReal.coe_toNNReal hpit
  have hln : l ^ n = l ^ (n - 1) * l := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0')]
  have hal : (a : ℝ≥0∞) * l ^ n ≤ 1 := by
    rw [ha', hln, ← hpi]
    gcongr
    rw [hp, mul_comm (n : ℝ≥0∞)]
    gcongr
  set b : ℝ≥0 := (1 - (a : ℝ≥0∞) * l ^ n).toNNReal with hb
  have hb' : (b : ℝ≥0∞) = 1 - (a : ℝ≥0∞) * l ^ n :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  let C : Comp d q .boson n := prodComp d q n hu hlfin
  refine ⟨(GC.single 0 (V.smul b)).add (GC.single n (C.smul a)), ?_, ?_, ?_⟩
  · rw [GC.tot_add, GC.tot_single, GC.tot_single, Comp.trace_smul, Comp.trace_smul, hV1, mul_one,
      prodComp_trace, hb']
    exact tsub_add_cancel_of_le hal
  · refine Comp.measure_ext_lintegral fun φ hφ => ?_
    rw [GC.dens_add, GC.dens_single, GC.dens_single, Comp.dens_smul, Comp.dens_smul, hV2,
      smul_zero, zero_add, lintegral_smul_measure, prodComp_dens n hu hlfin hφ, hρφ φ hφ]
    show (a : ℝ≥0∞) * _ = _
    rw [← mul_assoc, ← hl, ← hp, ha', hpi, one_mul]
  · refine lt_of_le_of_lt (GC.energy_add_le ħ hw _ _) ?_
    rw [GC.energy_single, GC.energy_single, Comp.energy_smul, Comp.energy_smul]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hV3,
      ENNReal.mul_lt_top (by simp) ?_⟩
    unfold Comp.energy
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_,
      (C.cost_ne_top hwM).lt_top⟩
    exact lt_of_le_of_lt (prodComp_kinetic_le n hu hlfin)
      (ENNReal.mul_lt_top hpt.lt_top hE)

/-- **Finiteness of `F^ħ(ρ)`** (first part of `thm:support_bounded_quantum`) for bosons: for a
bounded cost, `F^ħ(ρ) < ∞` if and only if `√ρ ∈ H¹(ℝ^d)`. -/
theorem universalF_lt_top_iff_boson {d q : ℕ} [NeZero q] {ħ : ℝ} (hħ : 0 < ħ) {w : X d → ℝ≥0∞}
    (hw : Measurable w) {M : ℝ} (hwM : ∀ x, w x ≤ ENNReal.ofReal M) (ρ : Measure (X d))
    [IsFiniteMeasure ρ] : GC.universalF d q .boson ħ w ρ < ∞ ↔ SqrtH1 ρ :=
  ⟨sqrtH1_of_universalF_lt_top hħ, universalF_lt_top_of_sqrtH1 ħ hw hwM⟩

end GCOT
