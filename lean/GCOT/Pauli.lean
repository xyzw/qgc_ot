import GCOT.MargDeriv
import GCOT.OneBody

/-!
# The Pauli principle

For a fermionic wave function `ψ` and a normalized function `u` on `ℝ^d`, the average number of particles in the
`q`-dimensional space `u ⊗ ℂ^q` is at most `q` (`pauli`). If `u` is supported in `B`, then it is at most the average of
`min(n_B, q)`, with `n_B` the number of particles in `B` (`pauli_min`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

lemma enorm_ofReal' (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

/-- Bessel's inequality in the form used here. -/
lemma bessel_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι] (x : H) (v : ι → H)
    (h1 : ∀ i, ⟪v i, x⟫_ℂ = ((‖v i‖ ^ 2 : ℝ) : ℂ)) (h2 : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ∑ i, ‖v i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  have h3 : ⟪∑ i, v i, ∑ i, v i⟫_ℂ = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hj => h2 i j hj.symm) (by simp), inner_self_eq_norm_sq_to_K]
    rfl
  have h4 : ⟪∑ i, v i, x⟫_ℂ = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [h1]; push_cast; rfl
  have h5 := @norm_sub_sq ℂ H _ _ _ x (∑ i, v i)
  have h6 : ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i, v i)
    rw [h3] at this
    have h7 : ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = ((‖∑ i, v i‖ ^ 2 : ℝ) : ℂ) := by rw [this]; push_cast; rfl
    exact (Complex.ofReal_injective h7).symm
  have h7 : RCLike.re ⟪x, ∑ i, v i⟫_ℂ = ∑ i, ‖v i‖ ^ 2 := by
    rw [← inner_conj_symm, h4, Complex.conj_ofReal]; exact Complex.ofReal_re _
  rw [h7, h6] at h5
  nlinarith [sq_nonneg ‖x - ∑ i, v i‖]

variable {d q m : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]

/-- The component of `ψ` along `u` in the variable `x_i`. -/
noncomputable def compU (u : X d → ℝ) (ψ : Ω × (Fin (m + 1) → Pt d q) → ℂ) (i : Fin (m + 1))
    (y : Ω × ((Fin m → Pt d q) × Fin q)) : ℂ := ∫ x, (u x : ℂ) * ψ (ins i (y, x))

/-- The other variables. -/
def restOf (i : Fin (m + 1)) (z : Ω × (Fin (m + 1) → Pt d q)) : Ω × ((Fin m → Pt d q) × Fin q) :=
  (z.1, (fun k => z.2 (i.succAbove k), (z.2 i).2))

lemma measurable_restOf (i : Fin (m + 1)) : Measurable (restOf (Ω := Ω) (d := d) (q := q) i) := by
  unfold restOf
  refine measurable_fst.prodMk (Measurable.prodMk ?_ ?_)
  · exact Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_snd
  · exact measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)

lemma restOf_ins (i : Fin (m + 1)) (y : Ω × ((Fin m → Pt d q) × Fin q)) (x : X d) : restOf i (ins i (y, x)) = y := by
  unfold restOf ins
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext1 k; simp
  · simp

lemma ins_snd_self (i : Fin (m + 1)) (y : Ω × ((Fin m → Pt d q) × Fin q)) (x : X d) :
    (ins i (y, x)).2 i = (x, y.2.2) := by unfold ins; simp

/-- The Cauchy-Schwarz inequality. -/
lemma enorm_integral_mul_sq_le {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {f g : Z → ℂ} (hf : Measurable f)
    (hg : Measurable g) : ‖∫ z, f z * g z ∂ν‖ₑ ^ 2 ≤ (∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν) * ∫⁻ z, ‖g z‖ₑ ^ 2 ∂ν := by
  have h1 : ‖∫ z, f z * g z ∂ν‖ₑ ≤ ∫⁻ z, ‖f z‖ₑ * ‖g z‖ₑ ∂ν := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun z => ?_))
    rw [eNorm_mul]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.two_two)
    hf.eNorm.aemeasurable hg.eNorm.aemeasurable
  have h5 := pow_le_pow_left (h1.trans h2) 2
  refine h5.trans (le_of_eq ?_)
  simp only [ENNReal.rpow_two, mul_pow]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- The scalar product in `L²`. -/
lemma inner_toLp {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {f g : Z → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ z, (starRingEnd ℂ) (f z) * g z ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z a1 a2
  rw [a1, a2, RCLike.inner_apply, mul_comm]

lemma integrable_conj_mul {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {f g : Z → ℂ} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) : Integrable (fun z => (starRingEnd ℂ) (f z) * g z) ν := by
  have h := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)
  refine h.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z a1 a2
  rw [a1, a2, RCLike.inner_apply, mul_comm]

/-! ### Insertion of two particles -/

/-- Insertion of the particle `i.succAbove k`, keeping the spin of the particle `i`. -/
def insB (k : Fin (m + 1)) (w : ((Ω × ((Fin m → Pt d q) × Fin q)) × Fin q) × X d) :
    Ω × ((Fin (m + 1) → Pt d q) × Fin q) := (w.1.1.1, (insC k (w.1.1.2, w.2), w.1.2))

lemma measurePreserving_insB (k : Fin (m + 1)) : MeasurePreserving (insB (Ω := Ω) (d := d) (q := q) k)
    (((restM d q m μ).prod (Measure.count : Measure (Fin q))).prod volume) (restM d q (m + 1) μ) := by
  unfold restM
  set R := (confMeas d q (Fin m)).prod (Measure.count : Measure (Fin q))
  have a1 := measurePreserving_prodAssoc (μ.prod R) (Measure.count : Measure (Fin q)) (volume : Measure (X d))
  have a2 := (MeasurePreserving.id (μ.prod R)).prod
    (Measure.measurePreserving_swap (μ := (Measure.count : Measure (Fin q))) (ν := (volume : Measure (X d))))
  have a3 := measurePreserving_prodAssoc μ R ((volume : Measure (X d)).prod (Measure.count : Measure (Fin q)))
  have a4 := (MeasurePreserving.id μ).prod ((measurePreserving_prodAssoc R (volume : Measure (X d))
    (Measure.count : Measure (Fin q))).symm MeasurableEquiv.prodAssoc)
  have a5 := (MeasurePreserving.id μ).prod ((measurePreserving_insC (d := d) (q := q) k).prod
    (MeasurePreserving.id (Measure.count : Measure (Fin q))))
  exact a5.comp (a4.comp (a3.comp (a2.comp a1)))

/-- Insertion of two particles. -/
def insD (i : Fin (m + 2)) (k : Fin (m + 1)) (w : ((Ω × ((Fin m → Pt d q) × Fin q)) × Fin q) × (X d × X d)) :
    Ω × (Fin (m + 2) → Pt d q) := ins i (insB k (w.1, w.2.1), w.2.2)

lemma measurePreserving_insD (i : Fin (m + 2)) (k : Fin (m + 1)) :
    MeasurePreserving (insD (Ω := Ω) (d := d) (q := q) i k)
      (((restM d q m μ).prod (Measure.count : Measure (Fin q))).prod (volume.prod volume))
      (μ.prod (confMeas d q (Fin (m + 2)))) := by
  have a1 := (measurePreserving_prodAssoc ((restM d q m μ).prod (Measure.count : Measure (Fin q)))
    (volume : Measure (X d)) (volume : Measure (X d))).symm MeasurableEquiv.prodAssoc
  have a2 := (measurePreserving_insB (d := d) (q := q) μ k).prod (MeasurePreserving.id (volume : Measure (X d)))
  exact (measurePreserving_ins i μ).comp (a2.comp a1)

/-- Exchanging the positions of the two inserted particles, when they have the same spin. -/
lemma insD_swap (i : Fin (m + 2)) (k : Fin (m + 1)) (r : Ω × ((Fin m → Pt d q) × Fin q)) (a b : X d) :
    insD i k ((r, r.2.2), (b, a))
      = ((insD i k ((r, r.2.2), (a, b))).1, (insD i k ((r, r.2.2), (a, b))).2 ∘ Equiv.swap i (i.succAbove k)) := by
  refine Prod.ext rfl ?_
  ext1 j
  unfold insD ins insB insC
  simp only [Function.comp_apply]
  by_cases h1 : j = i
  · subst h1; simp
  by_cases h2 : j = i.succAbove k
  · subst h2; simp
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h1
  have h3 : l ≠ k := fun h => h2 (by rw [h])
  obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq h3
  simp

section vectors

variable {u : X d → ℝ} (hu : Measurable u) (hu1 : ∫⁻ x, ‖u x‖ₑ ^ 2 = 1) {ψ : Ω × (Fin (m + 1) → Pt d q) → ℂ}
  (hψ : Measurable ψ) (hψ2 : ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) ≠ ∞)
include hu hu1 hψ hψ2

lemma measurable_compU (i : Fin (m + 1)) : Measurable (compU u ψ i) := by
  have h : Measurable fun z : (Ω × ((Fin m → Pt d q) × Fin q)) × X d => (u z.2 : ℂ) * ψ (ins i z) :=
    (Complex.measurable_ofReal.comp (hu.comp measurable_snd)).mul
      (hψ.comp (measurePreserving_ins i μ).measurable)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

omit [SFinite μ] hu hu1 hψ hψ2 in
lemma lintegral_ins [SFinite μ] (i : Fin (m + 1)) {f : Ω × (Fin (m + 1) → Pt d q) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, (∫⁻ x, f (ins i (y, x))) ∂(restM d q m μ) = ∫⁻ z, f z ∂(μ.prod (confMeas d q (Fin (m + 1)))) := by
  have hp := measurePreserving_ins (d := d) (q := q) i μ
  rw [← hp.lintegral_comp hf]
  exact (lintegral_prod _ (hf.comp hp.measurable).aemeasurable).symm

lemma slice_sq_ne_top (i : Fin (m + 1)) : ∀ᵐ y ∂(restM d q m μ), ∫⁻ x, ‖ψ (ins i (y, x))‖ₑ ^ 2 ≠ ∞ := by
  have hm : Measurable fun z => ‖ψ z‖ₑ ^ 2 := hψ.eNorm.pow_const 2
  have h := (measurePreserving_ins (d := d) (q := q) i μ).lintegral_comp hm
  have hm2 : Measurable fun z : (Ω × ((Fin m → Pt d q) × Fin q)) × X d => ‖ψ (ins i z)‖ₑ ^ 2 :=
    hm.comp (measurePreserving_ins i μ).measurable
  rw [lintegral_prod _ hm2.aemeasurable] at h
  have := ae_lt_top hm2.lintegral_prod_right' (by rw [h]; exact hψ2)
  filter_upwards [this] with y hy using hy.ne

lemma compU_sq_le (i : Fin (m + 1)) (y : Ω × ((Fin m → Pt d q) × Fin q)) :
    ‖compU u ψ i y‖ₑ ^ 2 ≤ ∫⁻ x, ‖ψ (ins i (y, x))‖ₑ ^ 2 := by
  have hm : Measurable fun x => ψ (ins i (y, x)) :=
    hψ.comp ((measurePreserving_ins i μ).measurable.comp measurable_prodMk_left)
  have h := enorm_integral_mul_sq_le (ν := volume) (Complex.measurable_ofReal.comp hu) hm
  refine h.trans (le_of_eq ?_)
  have : ∫⁻ x, ‖(Complex.ofReal ∘ u) x‖ₑ ^ 2 = 1 := by
    rw [← hu1]
    refine lintegral_congr fun x => ?_
    rw [Function.comp_apply, enorm_ofReal']
  rw [this, one_mul]

/-- The vector `1(σ_i = σ₀) u(x_i) ⟨u, ψ⟩_i`. -/
noncomputable def compV (u : X d → ℝ) (ψ : Ω × (Fin (m + 1) → Pt d q) → ℂ) (σ₀ : Fin q) (i : Fin (m + 1))
    (z : Ω × (Fin (m + 1) → Pt d q)) : ℂ :=
  (if (z.2 i).2 = σ₀ then (u (z.2 i).1 : ℂ) else 0) * compU u ψ i (restOf i z)

lemma compV_ins (σ₀ : Fin q) (i : Fin (m + 1)) (y : Ω × ((Fin m → Pt d q) × Fin q)) (x : X d) :
    compV u ψ σ₀ i (ins i (y, x)) = (if y.2.2 = σ₀ then (u x : ℂ) else 0) * compU u ψ i y := by
  unfold compV
  rw [restOf_ins, ins_snd_self]

lemma measurable_compV (σ₀ : Fin q) (i : Fin (m + 1)) : Measurable (compV u ψ σ₀ i) := by
  unfold compV
  refine Measurable.mul ?_ ((measurable_compU μ hu hu1 hψ hψ2 i).comp (measurable_restOf i))
  have h1 : Measurable fun z : Ω × (Fin (m + 1) → Pt d q) => z.2 i := (measurable_pi_apply i).comp measurable_snd
  exact Measurable.ite ((measurable_snd.comp h1) (measurableSet_singleton σ₀))
    (Complex.measurable_ofReal.comp (hu.comp (measurable_fst.comp h1))) measurable_const

lemma lintegral_compV (σ₀ : Fin q) (i : Fin (m + 1)) :
    ∫⁻ z, ‖compV u ψ σ₀ i z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1))))
      = ∫⁻ y, (if y.2.2 = σ₀ then ‖compU u ψ i y‖ₑ ^ 2 else 0) ∂(restM d q m μ) := by
  have hm := (measurable_compV μ hu hu1 hψ hψ2 σ₀ i).eNorm.pow_const 2
  rw [← lintegral_ins μ i hm]
  refine lintegral_congr fun y => ?_
  simp_rw [compV_ins μ hu hu1 hψ hψ2]
  split_ifs with h
  · simp_rw [eNorm_mul, mul_pow, enorm_ofReal']
    rw [lintegral_mul_const _ (hu.eNorm.pow_const 2), hu1, one_mul]
  · simp

lemma compV_ne_top (σ₀ : Fin q) (i : Fin (m + 1)) :
    ∫⁻ z, ‖compV u ψ σ₀ i z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) ≠ ∞ := by
  rw [lintegral_compV μ hu hu1 hψ hψ2]
  have hm : Measurable fun z => ‖ψ z‖ₑ ^ 2 := hψ.eNorm.pow_const 2
  refine ne_top_of_le_ne_top hψ2 ?_
  rw [← lintegral_ins μ i hm]
  refine lintegral_mono fun y => ?_
  split_ifs
  · exact compU_sq_le μ hu hu1 hψ hψ2 i y
  · exact zero_le

lemma integral_compV (σ₀ : Fin q) (i : Fin (m + 1)) :
    ∫ z, (starRingEnd ℂ) (compV u ψ σ₀ i z) * ψ z ∂(μ.prod (confMeas d q (Fin (m + 1))))
      = ∫ z, (starRingEnd ℂ) (compV u ψ σ₀ i z) * compV u ψ σ₀ i z ∂(μ.prod (confMeas d q (Fin (m + 1)))) := by
  have hV := measurable_compV μ hu hu1 hψ hψ2 σ₀ i
  have hV2 := Flow.memLp_two hV (compV_ne_top μ hu hu1 hψ hψ2 σ₀ i)
  have h1 := integrable_conj_mul hV2 (Flow.memLp_two hψ hψ2)
  have h2 := integrable_conj_mul hV2 hV2
  have hp := measurePreserving_ins (d := d) (q := q) i μ
  have hmap := hp.map_eq
  rw [← hmap] at h1 h2 ⊢
  have e1 := h1.comp_aemeasurable hp.measurable.aemeasurable
  have e2 := h2.comp_aemeasurable hp.measurable.aemeasurable
  rw [integral_map hp.measurable.aemeasurable h1.aestronglyMeasurable,
    integral_map hp.measurable.aemeasurable h2.aestronglyMeasurable]
  erw [integral_prod _ e1, integral_prod _ e2]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Function.comp_apply, compV_ins μ hu hu1 hψ hψ2]
  split_ifs with h
  · have a1 : ∀ x, (starRingEnd ℂ) ((u x : ℂ) * compU u ψ i y) * ψ (ins i (y, x))
        = (starRingEnd ℂ) (compU u ψ i y) * ((u x : ℂ) * ψ (ins i (y, x))) := fun x => by
      rw [map_mul, Complex.conj_ofReal]; ring
    have a2 : ∀ x, (starRingEnd ℂ) ((u x : ℂ) * compU u ψ i y) * ((u x : ℂ) * compU u ψ i y)
        = ((starRingEnd ℂ) (compU u ψ i y) * compU u ψ i y) * ((u x ^ 2 : ℝ) : ℂ) := fun x => by
      rw [map_mul, Complex.conj_ofReal]; push_cast; ring
    simp_rw [a1, a2]
    rw [integral_const_mul, integral_const_mul, integral_complex_ofReal]
    have a3 : ∫ x, u x ^ 2 = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) (hu.pow_const 2).aestronglyMeasurable]
      have : ∫⁻ x, ENNReal.ofReal (u x ^ 2) = 1 := by
        rw [← hu1]
        refine lintegral_congr fun x => ?_
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [this, ENNReal.toReal_one]
    rw [a3]
    unfold compU
    simp
  · simp

end vectors

section ortho

variable {u : X d → ℝ} (hu : Measurable u) (hu1 : ∫⁻ x, ‖u x‖ₑ ^ 2 = 1) {ψ : Ω × (Fin (m + 2) → Pt d q) → ℂ}
  (hψ : Measurable ψ) (hψ2 : ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 2)))) ≠ ∞)
  (ha : ∀ i j : Fin (m + 2), i ≠ j → ∀ ω z, ψ (ω, z ∘ Equiv.swap i j) = - ψ (ω, z))

omit [SFinite μ] in
/-- Antisymmetry of the average of an antisymmetric function. -/
lemma integral_antisym {F : X d → X d → ℂ} (hF : Integrable (fun z : X d × X d => F z.1 z.2) (volume.prod volume))
    (h : ∀ a b, F b a = - F a b) : ∫ a, ∫ b, F a b = 0 := by
  have h1 := integral_integral_swap (f := F) (μ := (volume : Measure (X d))) (ν := (volume : Measure (X d))) hF
  have h2 : ∫ y, ∫ x, F x y = - ∫ a, ∫ b, F a b := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => h y x)
  rw [h2] at h1
  have h3 : (2 : ℂ) * ∫ a, ∫ b, F a b = 0 := by linear_combination h1
  simpa using h3

include hu hu1 hψ hψ2 ha

lemma ortho_compV (σ₀ : Fin q) (i : Fin (m + 2)) (k : Fin (m + 1)) :
    ∫ z, (starRingEnd ℂ) (compV u ψ σ₀ i z) * compV u ψ σ₀ (i.succAbove k) z
      ∂(μ.prod (confMeas d q (Fin (m + 2)))) = 0 := by
  have hV := fun i => measurable_compV μ hu hu1 hψ hψ2 σ₀ i
  have hV2 := fun i => Flow.memLp_two (hV i) (compV_ne_top μ hu hu1 hψ hψ2 σ₀ i)
  have h1 := integrable_conj_mul (hV2 i) (hV2 (i.succAbove k))
  have hp := measurePreserving_insD (d := d) (q := q) μ i k
  have hmap := hp.map_eq
  have hm2 : Measurable fun z => ‖ψ z‖ₑ ^ 2 := hψ.eNorm.pow_const 2
  -- almost all the slices are square integrable
  have hsl : ∀ᵐ r ∂((restM d q m μ).prod (Measure.count : Measure (Fin q))),
      ∫⁻ z, ‖ψ (insD i k (r, z))‖ₑ ^ 2 ∂(volume.prod volume) ≠ ∞ := by
    have h := hp.lintegral_comp hm2
    have hm3 : Measurable fun z => ‖ψ (insD i k z)‖ₑ ^ 2 := hm2.comp hp.measurable
    rw [lintegral_prod _ hm3.aemeasurable] at h
    have := ae_lt_top hm3.lintegral_prod_right' (by rw [h]; exact hψ2)
    filter_upwards [this] with y hy using hy.ne
  rw [← hmap] at h1 ⊢
  have e1 := h1.comp_aemeasurable hp.measurable.aemeasurable
  rw [integral_map hp.measurable.aemeasurable h1.aestronglyMeasurable]
  erw [integral_prod _ e1]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hsl] with r hr
  obtain ⟨⟨ω, y, σ⟩, σ'⟩ := r
  simp only [Function.comp_apply, Pi.zero_apply]
  set F : X d → X d → ℂ := fun a b => ψ (insD i k (((ω, y, σ), σ'), (a, b))) with hF
  have c1 : ∀ z : X d × X d, compV u ψ σ₀ i (insD i k (((ω, y, σ), σ'), z))
      = (if σ' = σ₀ then (u z.2 : ℂ) else 0) * ∫ x, (u x : ℂ) * F z.1 x := fun z =>
    compV_ins μ hu hu1 hψ hψ2 σ₀ i _ _
  have c2 : ∀ z : X d × X d, compV u ψ σ₀ (i.succAbove k) (insD i k (((ω, y, σ), σ'), z))
      = (if σ = σ₀ then (u z.1 : ℂ) else 0) * ∫ x, (u x : ℂ) * F x z.2 := by
    intro z
    unfold compV compU
    have d1 : (insD i k (((ω, y, σ), σ'), z)).2 (i.succAbove k) = (z.1, σ) := by
      unfold insD ins insB insC; simp
    rw [d1]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    congr 2
    refine Prod.ext rfl ?_
    ext1 j
    unfold restOf insD ins insB insC
    dsimp only
    by_cases h1 : j = i.succAbove k
    · subst h1; simp
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h1
      rw [Fin.insertNth_apply_succAbove]
      by_cases h2 : (i.succAbove k).succAbove l = i
      · rw [h2]; simp
      · obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq h2
        rw [← hl']
        have h3 : l' ≠ k := fun h => h1 (by rw [← hl', h])
        obtain ⟨l'', rfl⟩ := Fin.exists_succAbove_eq h3
        simp
  simp_rw [c1, c2]
  by_cases h1 : σ = σ₀
  swap
  · simp [h1]
  by_cases h2 : σ' = σ₀
  swap
  · simp [h2]
  subst h2
  subst h1
  simp only [ite_true]
  -- the remaining function is antisymmetric
  have hanti : ∀ a b, F b a = - F a b := by
    intro a b
    rw [hF]
    dsimp only
    have := insD_swap i k (ω, y, σ) a b
    dsimp only at this
    rw [this]
    exact ha i (i.succAbove k) (Fin.succAbove_ne i k).symm _ _
  have hFm : Measurable fun z : X d × X d => F z.1 z.2 := hψ.comp (hp.measurable.comp measurable_prodMk_left)
  have huu : Measurable fun z : X d × X d => ((u z.1 * u z.2 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((hu.comp measurable_fst).mul (hu.comp measurable_snd))
  have huu2 : ∫⁻ z : X d × X d, ‖((u z.1 * u z.2 : ℝ) : ℂ)‖ₑ ^ 2 ∂(volume.prod volume) ≠ ∞ := by
    have : ∀ z : X d × X d, ‖((u z.1 * u z.2 : ℝ) : ℂ)‖ₑ ^ 2 = ‖u z.1‖ₑ ^ 2 * ‖u z.2‖ₑ ^ 2 := fun z => by
      rw [enorm_ofReal', eNorm_mul, mul_pow]
    simp_rw [this]
    rw [lintegral_prod_mul (hu.eNorm.pow_const 2).aemeasurable (hu.eNorm.pow_const 2).aemeasurable, hu1]
    simp
  have hint : Integrable (fun z : X d × X d => ((u z.1 : ℂ) * (u z.2 : ℂ)) * F z.1 z.2) (volume.prod volume) := by
    refine (integrable_conj_mul (Flow.memLp_two huu huu2) (Flow.memLp_two hFm hr)).congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [Complex.conj_ofReal]; push_cast; ring
  have hJ := integral_antisym (F := fun a b => ((u a : ℂ) * (u b : ℂ)) * F a b) hint fun a b => by
    rw [hanti a b]; ring
  have e2 : ∀ z : X d × X d, (starRingEnd ℂ) ((u z.2 : ℂ) * ∫ x, (u x : ℂ) * F z.1 x)
      * ((u z.1 : ℂ) * ∫ x, (u x : ℂ) * F x z.2)
      = ((u z.1 : ℂ) * (starRingEnd ℂ) (∫ x, (u x : ℂ) * F z.1 x)) * ((u z.2 : ℂ) * ∫ x, (u x : ℂ) * F x z.2) := by
    intro z
    rw [map_mul, Complex.conj_ofReal]; ring
  simp_rw [e2]
  rw [integral_prod_mul (fun a => (u a : ℂ) * (starRingEnd ℂ) (∫ x, (u x : ℂ) * F a x))
    (fun b => (u b : ℂ) * ∫ x, (u x : ℂ) * F x b)]
  have e3 : ∫ a, (u a : ℂ) * (starRingEnd ℂ) (∫ x, (u x : ℂ) * F a x)
      = (starRingEnd ℂ) (∫ a, ∫ b, ((u a : ℂ) * (u b : ℂ)) * F a b) := by
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    simp_rw [mul_assoc]
    rw [integral_const_mul, map_mul, Complex.conj_ofReal]
  rw [e3, hJ]
  simp

end ortho

section pauli

variable {u : X d → ℝ} (hu : Measurable u) (hu1 : ∫⁻ x, ‖u x‖ₑ ^ 2 = 1)

include hu hu1

/-- **The Pauli principle.** The average number of particles in the space `u ⊗ ℂ^q` is at most `q`. -/
theorem pauli {ψ : Ω × (Fin (m + 1) → Pt d q) → ℂ}
    (hψ : Measurable ψ) (hψ2 : ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) ≠ ∞)
    (ha : ∀ i j : Fin (m + 1), i ≠ j → ∀ ω z, ψ (ω, z ∘ Equiv.swap i j) = - ψ (ω, z)) :
    ∑ i, ∫⁻ y, ‖compU u ψ i y‖ₑ ^ 2 ∂(restM d q m μ)
      ≤ q * ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) := by
  classical
  -- decomposition with respect to the spin
  have h1 : ∀ i, ∫⁻ y, ‖compU u ψ i y‖ₑ ^ 2 ∂(restM d q m μ)
      = ∑ σ₀ : Fin q, ∫⁻ z, ‖compV u ψ σ₀ i z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) := by
    intro i
    simp_rw [lintegral_compV μ hu hu1 hψ hψ2]
    have hm := (measurable_compU μ hu hu1 hψ hψ2 i).eNorm.pow_const 2
    have hm' : ∀ σ₀ : Fin q, Measurable fun y : Ω × ((Fin m → Pt d q) × Fin q) =>
        if y.2.2 = σ₀ then ‖compU u ψ i y‖ₑ ^ 2 else 0 := fun σ₀ => Measurable.ite
      ((measurable_snd.comp measurable_snd) (measurableSet_singleton σ₀)) hm measurable_const
    rw [← lintegral_finsetSum _ fun σ₀ _ => hm' σ₀]
    refine lintegral_congr fun y => ?_
    rw [Finset.sum_ite_eq Finset.univ y.2.2]
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ σ₀ : Fin q, ∑ i, ∫⁻ z, ‖compV u ψ σ₀ i z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1))))
      ≤ ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) := by
    intro σ₀
    have hV2 := fun i => Flow.memLp_two (measurable_compV μ hu hu1 hψ hψ2 σ₀ i) (compV_ne_top μ hu hu1 hψ hψ2 σ₀ i)
    have hL := Flow.memLp_two hψ hψ2
    have hb := bessel_sum (hL.toLp ψ) (fun i => (hV2 i).toLp _) (fun i => ?_) (fun i j hij => ?_)
    · have := ENNReal.ofReal_le_ofReal hb
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, Flow.norm_toLp_two hL] at this
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
      exact (Flow.norm_toLp_two (hV2 i)).symm
    · rw [inner_toLp (hV2 i) hL, integral_compV μ hu hu1 hψ hψ2 σ₀ i, ← inner_toLp (hV2 i) (hV2 i),
        inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    · rw [inner_toLp (hV2 i) (hV2 j)]
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
      cases m with
      | zero => exact k.elim0
      | succ m => rw [← hk]; exact ortho_compV μ hu hu1 hψ hψ2 ha σ₀ i k
  refine (Finset.sum_le_sum fun σ₀ _ => h2 σ₀).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end pauli

/-- The number of particles in `B`. -/
noncomputable def numIn (B : Set (X d)) {n : ℕ} (τ : Fin n → Pt d q) : ℕ :=
  by classical exact (Finset.univ.filter fun i => (τ i).1 ∈ B).card

lemma numIn_eq_sum (B : Set (X d)) {n : ℕ} (τ : Fin n → Pt d q) :
    numIn B τ = ∑ i, B.indicator (fun _ => 1) (τ i).1 := by
  classical
  unfold numIn
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [indicator_apply]

lemma numIn_cast (B : Set (X d)) {n : ℕ} (τ : Fin n → Pt d q) :
    (numIn B τ : ℝ≥0∞) = ∑ i, B.indicator (fun _ => 1) (τ i).1 := by
  rw [numIn_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (τ i).1 ∈ B <;> simp [h]

lemma measurable_numIn {B : Set (X d)} (hB : MeasurableSet B) {n : ℕ} :
    Measurable (numIn (q := q) B (n := n)) := by
  have : numIn (q := q) B (n := n) = fun τ => ∑ i, B.indicator (fun _ => 1) (τ i).1 := by
    ext1 τ; exact numIn_eq_sum B τ
  rw [this]
  exact Finset.measurable_sum _ fun i _ => (measurable_const.indicator hB).comp
    (measurable_fst.comp (measurable_pi_apply i))

lemma numIn_perm (B : Set (X d)) {n : ℕ} (τ : Fin n → Pt d q) (π : Equiv.Perm (Fin n)) :
    numIn B (τ ∘ π) = numIn B τ := by
  rw [numIn_eq_sum, numIn_eq_sum]
  exact Equiv.sum_comp π fun i => B.indicator (fun _ => 1) (τ i).1

lemma numIn_ins (B : Set (X d)) (i : Fin (m + 1)) (y : Ω × ((Fin m → Pt d q) × Fin q)) {x : X d} (hx : x ∈ B) :
    numIn B (ins i (y, x)).2 = numIn B y.2.1 + 1 := by
  rw [numIn_eq_sum, numIn_eq_sum, Fin.sum_univ_succAbove _ i]
  unfold ins
  simp [hx, add_comm]

/-- **The Pauli principle with the number of particles in `B`**, for `u` supported in `B`. -/
theorem pauli_min {u : X d → ℝ} (hu : Measurable u) (hu1 : ∫⁻ x, ‖u x‖ₑ ^ 2 = 1) {B : Set (X d)}
    (hB : MeasurableSet B) (huB : ∀ x, x ∉ B → u x = 0) {ψ : Ω × (Fin (m + 1) → Pt d q) → ℂ}
    (hψ : Measurable ψ) (hψ2 : ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) ≠ ∞)
    (ha : ∀ i j : Fin (m + 1), i ≠ j → ∀ ω z, ψ (ω, z ∘ Equiv.swap i j) = - ψ (ω, z)) :
    ∑ i, ∫⁻ y, ‖compU u ψ i y‖ₑ ^ 2 ∂(restM d q m μ)
      ≤ ∫⁻ z, ((min (numIn B z.2) q : ℕ) : ℝ≥0∞) * ‖ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) := by
  classical
  have hN : Measurable fun z : Ω × (Fin (m + 1) → Pt d q) => numIn B z.2 := (measurable_numIn hB).comp measurable_snd
  have hN' : Measurable fun y : Ω × ((Fin m → Pt d q) × Fin q) => numIn B y.2.1 :=
    (measurable_numIn hB).comp (measurable_fst.comp measurable_snd)
  set φ : ℕ → Ω × (Fin (m + 1) → Pt d q) → ℂ := fun k z => if numIn B z.2 = k then ψ z else 0 with hφ
  have mφ : ∀ k, Measurable (φ k) := fun k => Measurable.ite (hN (measurableSet_singleton k)) hψ measurable_const
  have leφ : ∀ k z, ‖φ k z‖ₑ ^ 2 ≤ ‖ψ z‖ₑ ^ 2 := by
    intro k z
    rw [hφ]; dsimp only
    split_ifs
    · exact le_rfl
    · simp
  have fφ : ∀ k, ∫⁻ z, ‖φ k z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) ≠ ∞ := fun k =>
    ne_top_of_le_ne_top hψ2 (lintegral_mono (leφ k))
  have aφ : ∀ k, ∀ i j : Fin (m + 1), i ≠ j → ∀ ω z, φ k (ω, z ∘ Equiv.swap i j) = - φ k (ω, z) := by
    intro k i j hij ω z
    rw [hφ]; dsimp only
    rw [numIn_perm, ha i j hij]
    split_ifs <;> simp
  -- the components of `φ k`
  have cφ : ∀ k i y, compU u (φ k) i y = if numIn B y.2.1 + 1 = k then compU u ψ i y else 0 := by
    intro k i y
    have h : ∀ x, (u x : ℂ) * φ k (ins i (y, x))
        = if numIn B y.2.1 + 1 = k then (u x : ℂ) * ψ (ins i (y, x)) else 0 := by
      intro x
      by_cases hx : x ∈ B
      · rw [hφ]; dsimp only
        rw [numIn_ins B i y hx]
        split_ifs <;> simp
      · rw [huB x hx]; simp
    unfold compU
    simp_rw [h]
    split_ifs <;> simp
  -- the two bounds for `φ k`
  have b1 := fun k => pauli μ hu hu1 (mφ k) (fφ k) (aφ k)
  have b2 : ∀ k, ∑ i, ∫⁻ y, ‖compU u (φ k) i y‖ₑ ^ 2 ∂(restM d q m μ)
      ≤ k * ∫⁻ z, ‖φ k z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) := by
    intro k
    have mp : ∀ i : Fin (m + 1), Measurable fun z : Ω × (Fin (m + 1) → Pt d q) => (z.2 i).1 := fun i =>
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
    set χ : Fin (m + 1) → Ω × (Fin (m + 1) → Pt d q) → ℂ := fun i z => if (z.2 i).1 ∈ B then φ k z else 0 with hχ
    have mχ : ∀ i, Measurable (χ i) := fun i => Measurable.ite (mp i hB) (mφ k) measurable_const
    have eχ : ∀ i z, ‖χ i z‖ₑ ^ 2 = B.indicator (fun _ => (1 : ℝ≥0∞)) (z.2 i).1 * ‖φ k z‖ₑ ^ 2 := by
      intro i z
      rw [hχ]; dsimp only
      by_cases h : (z.2 i).1 ∈ B <;> simp [h]
    have e1 : ∀ i y, compU u (φ k) i y = compU u (χ i) i y := by
      intro i y
      unfold compU
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      by_cases hx : x ∈ B
      · rw [hχ]; dsimp only
        rw [ins_snd_self, ite_eq_left hx]
      · rw [huB x hx]; simp
    have leχ : ∀ i, ∫⁻ z, ‖χ i z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) ≠ ∞ := fun i =>
      ne_top_of_le_ne_top (fφ k) (lintegral_mono fun z => by
        rw [eχ]
        refine mul_le_of_le_one_left' ?_
        exact indicator_le_self' (fun _ _ => zero_le) _)
    calc _ ≤ ∑ i, ∫⁻ z, ‖χ i z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← lintegral_ins μ i ((mχ i).eNorm.pow_const 2)]
          refine lintegral_mono fun y => ?_
          rw [e1]
          exact compU_sq_le μ hu hu1 (mχ i) (leχ i) i y
      _ = ∫⁻ z, (numIn B z.2 : ℝ≥0∞) * ‖φ k z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) := by
          rw [← lintegral_finsetSum _ fun i _ => (mχ i).eNorm.pow_const 2]
          refine lintegral_congr fun z => ?_
          rw [numIn_cast, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => eχ i z
      _ = _ := by
          rw [← lintegral_const_mul _ ((mφ k).eNorm.pow_const 2)]
          refine lintegral_congr fun z => ?_
          rw [hφ]; dsimp only
          split_ifs with h
          · rw [h]
          · simp
  -- summation over `k`
  have s1 : ∀ i y, ‖compU u ψ i y‖ₑ ^ 2 = ∑' k, ‖compU u (φ k) i y‖ₑ ^ 2 := by
    intro i y
    rw [tsum_eq_single (numIn B y.2.1 + 1)]
    · rw [cφ, ite_eq_left rfl]
    · intro k hk
      rw [cφ, ite_eq_right hk.symm]; simp
  have s2 : ∀ z : Ω × (Fin (m + 1) → Pt d q), ((min (numIn B z.2) q : ℕ) : ℝ≥0∞) * ‖ψ z‖ₑ ^ 2
      = ∑' k, ((min k q : ℕ) : ℝ≥0∞) * ‖φ k z‖ₑ ^ 2 := by
    intro z
    rw [tsum_eq_single (numIn B z.2)]
    · rw [hφ]; simp
    · intro k hk
      rw [hφ]; dsimp only
      rw [ite_eq_right hk.symm]; simp
  simp_rw [s1, s2]
  rw [lintegral_tsum fun k => (((mφ k).eNorm.pow_const 2).const_mul _).aemeasurable]
  have s3 : ∀ i, ∫⁻ y, ∑' k, ‖compU u (φ k) i y‖ₑ ^ 2 ∂(restM d q m μ)
      = ∑' k, ∫⁻ y, ‖compU u (φ k) i y‖ₑ ^ 2 ∂(restM d q m μ) := fun i =>
    lintegral_tsum fun k => ((measurable_compU μ hu hu1 (mφ k) (fφ k) i).eNorm.pow_const 2).aemeasurable
  simp_rw [s3]
  rw [← Summable.tsum_finsetSum fun i _ => CompleteLattice.summable]
  refine tsum_le_tsum fun k => ?_
  rw [lintegral_const_mul _ ((mφ k).eNorm.pow_const 2)]
  rcases le_total k q with h | h
  · rw [min_eq_left h]; exact b2 k
  · rw [min_eq_right h]; exact b1 k

end GCOT
