import GCOT.Pauli

/-!
# Creation and annihilation in one variable

For a one-particle function `φ` with `∫ |φ|² = 1`, the operator `LFT φ i` multiplies a function of the other variables by `φ(z_i)`. It is an
isometry between `L²` spaces and its adjoint `ANN φ i` is the integration against `φ` in the variable `z_i`. The commutation relations
between these operators give the Pauli principle for arbitrary orbitals.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GCOT

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] {m : ℕ}

/-- The measure on `Ω × Y^m`. -/
noncomputable abbrev cfgM (m : ℕ) : Measure (Ω × (Fin m → Y)) := μ.prod (Measure.pi fun _ : Fin m => ν)

/-- Insertion of the variable `i`. -/
def insO (i : Fin (m + 1)) (w : (Ω × (Fin m → Y)) × Y) : Ω × (Fin (m + 1) → Y) := (w.1.1, i.insertNth (α := fun _ => Y) w.2 w.1.2)

lemma measurable_insO (i : Fin (m + 1)) : Measurable (insO (Ω := Ω) (Y := Y) i) := by
  unfold insO
  refine (measurable_fst.comp measurable_fst).prodMk ?_
  exact ((MeasurableEquiv.piFinSuccAbove (fun _ => Y) i).symm.measurable).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))

/-- Removal of the variable `i`. -/
def remO (i : Fin (m + 1)) (z : Ω × (Fin (m + 1) → Y)) : Ω × (Fin m → Y) := (z.1, fun k => z.2 (i.succAbove k))

omit [MeasurableSpace Y] [MeasurableSpace Ω] in
@[simp] lemma remO_insO (i : Fin (m + 1)) (w : (Ω × (Fin m → Y)) × Y) : remO i (insO i w) = w.1 := by
  unfold remO insO; simp

omit [MeasurableSpace Y] [MeasurableSpace Ω] in
@[simp] lemma insO_at (i : Fin (m + 1)) (w : (Ω × (Fin m → Y)) × Y) : (insO i w).2 i = w.2 := by
  unfold insO; simp

omit [MeasurableSpace Y] [MeasurableSpace Ω] in
lemma insO_remO (i : Fin (m + 1)) (z : Ω × (Fin (m + 1) → Y)) : insO i (remO i z, z.2 i) = z := by
  refine Prod.ext rfl ?_
  ext1 j
  unfold insO remO
  by_cases h : j = i
  · subst h; simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp

lemma measurable_remO (i : Fin (m + 1)) : Measurable (remO (Ω := Ω) (Y := Y) i) := by
  unfold remO
  exact measurable_fst.prodMk (Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_snd)

lemma measurePreserving_insO (i : Fin (m + 1)) : MeasurePreserving (insO (Ω := Ω) (Y := Y) i) ((cfgM ν μ m).prod ν) (cfgM ν μ (m + 1)) := by
  have h1 := measurePreserving_prodAssoc μ (Measure.pi fun _ : Fin m => ν) ν
  have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) i).symm (MeasurableEquiv.piFinSuccAbove (fun _ => Y) i)
  have h3 := Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin m => ν) (ν := ν)
  exact ((MeasurePreserving.id μ).prod (h2.comp h3)).comp h1

lemma quasi_remO (i : Fin (m + 1)) : QuasiMeasurePreserving (remO (Ω := Ω) (Y := Y) i) (cfgM ν μ (m + 1)) (cfgM ν μ m) := by
  refine ⟨(measurable_remO i).aemeasurable, ?_⟩
  rw [← (measurePreserving_insO ν μ i).map_eq, Measure.map_map (measurable_remO i) (measurePreserving_insO ν μ i).measurable]
  have : remO (Ω := Ω) (Y := Y) i ∘ insO i = Prod.fst := by ext1 w; exact remO_insO i w
  rw [this]
  exact Measure.quasiMeasurePreserving_fst.absolutelyContinuous

/-- Multiplication by `φ(z_i)`. -/
def lft (φ : Y → ℂ) (i : Fin (m + 1)) (g : Ω × (Fin m → Y) → ℂ) (z : Ω × (Fin (m + 1) → Y)) : ℂ := φ (z.2 i) * g (remO i z)

/-- Integration against `φ` in the variable `z_i`. -/
noncomputable def ann (φ : Y → ℂ) (i : Fin (m + 1)) (ψ : Ω × (Fin (m + 1) → Y) → ℂ) (y : Ω × (Fin m → Y)) : ℂ :=
  ∫ p, conj (φ p) * ψ (insO i (y, p)) ∂ν

variable {φ χ : Y → ℂ}

lemma measurable_lft (hφ : Measurable φ) (i : Fin (m + 1)) {g : Ω × (Fin m → Y) → ℂ} (hg : Measurable g) : Measurable (lft φ i g) :=
  (hφ.comp ((measurable_pi_apply i).comp measurable_snd)).mul (hg.comp (measurable_remO i))

lemma measurable_ann (hφ : Measurable φ) (i : Fin (m + 1)) {ψ : Ω × (Fin (m + 1) → Y) → ℂ} (hψ : Measurable ψ) : Measurable (ann ν φ i ψ) := by
  have h : Measurable fun z : (Ω × (Fin m → Y)) × Y => conj (φ z.2) * ψ (insO i z) :=
    (Complex.continuous_conj.measurable.comp (hφ.comp measurable_snd)).mul (hψ.comp (measurable_insO i))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma lintegral_insO (i : Fin (m + 1)) {f : Ω × (Fin (m + 1) → Y) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, (∫⁻ p, f (insO i (y, p)) ∂ν) ∂(cfgM ν μ m) = ∫⁻ z, f z ∂(cfgM ν μ (m + 1)) := by
  have hp := measurePreserving_insO ν μ i
  rw [← hp.lintegral_comp hf]
  exact (lintegral_prod _ (hf.comp hp.measurable).aemeasurable).symm

omit [MeasurableSpace Y] [MeasurableSpace Ω] in
@[simp] lemma lft_insO (i : Fin (m + 1)) (g : Ω × (Fin m → Y) → ℂ) (y : Ω × (Fin m → Y)) (p : Y) : lft φ i g (insO i (y, p)) = φ p * g y := by
  unfold lft; rw [insO_at, remO_insO]

lemma lintegral_lft (hφ : Measurable φ) (i : Fin (m + 1)) {g : Ω × (Fin m → Y) → ℂ} (hg : Measurable g) :
    ∫⁻ z, ‖lft φ i g z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) = (∫⁻ p, ‖φ p‖ₑ ^ 2 ∂ν) * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂(cfgM ν μ m) := by
  rw [← lintegral_insO ν μ i ((measurable_lft hφ i hg).eNorm.pow_const 2), ← lintegral_const_mul _ (hg.eNorm.pow_const 2)]
  refine lintegral_congr fun y => ?_
  simp_rw [lft_insO, eNorm_mul, mul_pow]
  rw [lintegral_mul_const _ (hφ.eNorm.pow_const 2)]

lemma ann_sq_le (hφ : Measurable φ) (i : Fin (m + 1)) {ψ : Ω × (Fin (m + 1) → Y) → ℂ} (hψ : Measurable ψ) (y : Ω × (Fin m → Y)) :
    ‖ann ν φ i ψ y‖ₑ ^ 2 ≤ (∫⁻ p, ‖φ p‖ₑ ^ 2 ∂ν) * ∫⁻ p, ‖ψ (insO i (y, p))‖ₑ ^ 2 ∂ν := by
  have h := enorm_integral_mul_sq_le (ν := ν) (Complex.continuous_conj.measurable.comp hφ) (hψ.comp ((measurable_insO i).comp measurable_prodMk_left) : Measurable fun p => ψ (insO i (y, p)))
  refine h.trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun p => ?_
  rw [Function.comp_apply, RCLike.eNorm_conj]

lemma lintegral_ann_le (hφ : Measurable φ) (i : Fin (m + 1)) {ψ : Ω × (Fin (m + 1) → Y) → ℂ} (hψ : Measurable ψ) :
    ∫⁻ y, ‖ann ν φ i ψ y‖ₑ ^ 2 ∂(cfgM ν μ m) ≤ (∫⁻ p, ‖φ p‖ₑ ^ 2 ∂ν) * ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) := by
  have hm := hψ.eNorm.pow_const 2
  have hm' : Measurable fun y : Ω × (Fin m → Y) => ∫⁻ p, ‖ψ (insO i (y, p))‖ₑ ^ 2 ∂ν := (hm.comp (measurable_insO i)).lintegral_prod_right'
  rw [← lintegral_insO ν μ i hm, ← lintegral_const_mul _ hm']
  exact lintegral_mono fun y => ann_sq_le ν hφ i hψ y

/-- The two operators are adjoint to each other. -/
lemma integral_lft (hφ : Measurable φ) (hφ2 : ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂ν ≠ ∞) (i : Fin (m + 1)) {g : Ω × (Fin m → Y) → ℂ} (hg : Measurable g)
    (hg2 : ∫⁻ y, ‖g y‖ₑ ^ 2 ∂(cfgM ν μ m) ≠ ∞) {ψ : Ω × (Fin (m + 1) → Y) → ℂ} (hψ : Measurable ψ)
    (hψ2 : ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) ≠ ∞) :
    ∫ z, conj (lft φ i g z) * ψ z ∂(cfgM ν μ (m + 1)) = ∫ y, conj (g y) * ann ν φ i ψ y ∂(cfgM ν μ m) := by
  have hV := measurable_lft hφ i hg
  have hV2 := Flow.memLp_two hV (by rw [lintegral_lft ν μ hφ i hg]; exact ENNReal.mul_ne_top hφ2 hg2)
  have h1 := integrable_conj_mul hV2 (Flow.memLp_two hψ hψ2)
  have hp := measurePreserving_insO ν μ i
  have hmap := hp.map_eq
  rw [← hmap] at h1
  have e1 := h1.comp_aemeasurable hp.measurable.aemeasurable
  rw [← hmap, integral_map hp.measurable.aemeasurable h1.aestronglyMeasurable]
  erw [integral_prod _ e1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  unfold ann
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Function.comp_apply, lft_insO, map_mul]; ring

lemma ann_lft_self (i : Fin (m + 1)) (g : Ω × (Fin m → Y) → ℂ) (y : Ω × (Fin m → Y)) :
    ann ν χ i (lft φ i g) y = (∫ p, conj (χ p) * φ p ∂ν) * g y := by
  unfold ann
  simp_rw [lft_insO, ← mul_assoc]
  rw [integral_mul_const]

omit [MeasurableSpace Y] [MeasurableSpace Ω] in
lemma remO_insO_ne (i : Fin (m + 2)) (k : Fin (m + 1)) (y : Ω × (Fin (m + 1) → Y)) (p : Y) :
    remO (i.succAbove k) (insO i (y, p)) = insO (k.predAbove i) (remO k y, p) := by
  refine Prod.ext rfl ?_
  ext1 l
  by_cases h : l = k.predAbove i
  · subst h
    show (insO i (y, p)).2 ((i.succAbove k).succAbove (k.predAbove i)) = _
    rw [Fin.succAbove_succAbove_predAbove]; simp [insO]
  · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq h
    show (insO i (y, p)).2 ((i.succAbove k).succAbove ((k.predAbove i).succAbove l')) = _
    rw [Fin.succAbove_succAbove_succAbove_predAbove]; simp [insO, remO]

/-- Operators on different variables commute. -/
lemma ann_lft_ne (i : Fin (m + 2)) (k : Fin (m + 1)) (g : Ω × (Fin (m + 1) → Y) → ℂ) (y : Ω × (Fin (m + 1) → Y)) :
    ann ν χ i (lft φ (i.succAbove k) g) y = lft φ k (ann ν χ (k.predAbove i) g) y := by
  unfold ann lft
  simp_rw [remO_insO_ne]
  have : ∀ p, (insO i (y, p)).2 (i.succAbove k) = y.2 k := fun p => by simp [insO]
  simp_rw [this]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only; ring

lemma ann_congr (i : Fin (m + 1)) {ψ ψ' : Ω × (Fin (m + 1) → Y) → ℂ} (h : ψ =ᵐ[cfgM ν μ (m + 1)] ψ') :
    ann ν φ i ψ =ᵐ[cfgM ν μ m] ann ν φ i ψ' := by
  have h1 := (measurePreserving_insO ν μ i).quasiMeasurePreserving.ae h
  have h2 := Measure.ae_ae_of_ae_prod h1
  filter_upwards [h2] with y hy
  unfold ann
  refine integral_congr_ae ?_
  filter_upwards [hy] with p hp
  rw [hp]

lemma lft_congr (i : Fin (m + 1)) {g g' : Ω × (Fin m → Y) → ℂ} (h : g =ᵐ[cfgM ν μ m] g') : lft φ i g =ᵐ[cfgM ν μ (m + 1)] lft φ i g' := by
  filter_upwards [(quasi_remO ν μ i).ae h] with z hz
  unfold lft; rw [hz]

/-- Antisymmetry of the average of an antisymmetric function. -/
lemma integral_antisym' {F : Y → Y → ℂ} (hF : Integrable (fun z : Y × Y => F z.1 z.2) (ν.prod ν)) (h : ∀ a b, F b a = - F a b) :
    ∫ a, ∫ b, F a b ∂ν ∂ν = 0 := by
  have h1 := integral_integral_swap (f := F) (μ := ν) (ν := ν) hF
  have h2 : ∫ y, ∫ x, F x y ∂ν ∂ν = - ∫ a, ∫ b, F a b ∂ν ∂ν := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => h y x)
  rw [h2] at h1
  have h3 : (2 : ℂ) * ∫ a, ∫ b, F a b ∂ν ∂ν = 0 := by linear_combination h1
  simpa using h3

omit [MeasurableSpace Y] [MeasurableSpace Ω] in
lemma insO_swap (i : Fin (m + 2)) (k : Fin (m + 1)) (y : Ω × (Fin m → Y)) (a b : Y) :
    insO i (insO k (y, a), b) = ((insO i (insO k (y, b), a)).1, (insO i (insO k (y, b), a)).2 ∘ Equiv.swap i (i.succAbove k)) := by
  refine Prod.ext rfl ?_
  ext1 j
  unfold insO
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

/-- The square of an annihilation operator vanishes on antisymmetric functions. -/
lemma ann_ann (hφ : Measurable φ) (hφ2 : ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂ν ≠ ∞) {ψ : Ω × (Fin (m + 2) → Y) → ℂ} (hψ : Measurable ψ)
    (hψ2 : ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(cfgM ν μ (m + 2)) ≠ ∞) (ha : ∀ i j : Fin (m + 2), i ≠ j → ∀ ω z, ψ (ω, z ∘ Equiv.swap i j) = - ψ (ω, z))
    (i : Fin (m + 2)) (k : Fin (m + 1)) : ann ν φ k (ann ν φ i ψ) =ᵐ[cfgM ν μ m] 0 := by
  have hm : Measurable fun z => ‖ψ z‖ₑ ^ 2 := hψ.eNorm.pow_const 2
  have hm2 : Measurable fun w => ∫⁻ p, ‖ψ (insO i (w, p))‖ₑ ^ 2 ∂ν := (hm.comp (measurable_insO i)).lintegral_prod_right'
  have hM : Measurable fun z : (Ω × (Fin m → Y)) × (Y × Y) => ψ (insO i (insO k (z.1, z.2.1), z.2.2)) :=
    hψ.comp ((measurable_insO i).comp (((measurable_insO k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)))
  have h1 : ∫⁻ y, (∫⁻ a, ∫⁻ b, ‖ψ (insO i (insO k (y, a), b))‖ₑ ^ 2 ∂ν ∂ν) ∂(cfgM ν μ m) ≠ ∞ := by
    rw [lintegral_insO ν μ k hm2, lintegral_insO ν μ i hm]; exact hψ2
  have h2 := ae_lt_top (Measurable.lintegral_prod_right' (f := fun z : (Ω × (Fin m → Y)) × Y => ∫⁻ b, ‖ψ (insO i (insO k z, b))‖ₑ ^ 2 ∂ν) (hm2.comp (measurable_insO k))) h1
  filter_upwards [h2] with y hy
  show ∫ a, conj (φ a) * (∫ b, conj (φ b) * ψ (insO i (insO k (y, a), b)) ∂ν) ∂ν = 0
  have hFm : Measurable fun z : Y × Y => ψ (insO i (insO k (y, z.1), z.2)) := hM.comp measurable_prodMk_left
  have hF2 : ∫⁻ z : Y × Y, ‖ψ (insO i (insO k (y, z.1), z.2))‖ₑ ^ 2 ∂(ν.prod ν) ≠ ∞ := by
    rw [lintegral_prod _ (hFm.eNorm.pow_const 2).aemeasurable]; exact hy.ne
  have hum : Measurable fun z : Y × Y => φ z.1 * φ z.2 := (hφ.comp measurable_fst).mul (hφ.comp measurable_snd)
  have hu2 : ∫⁻ z : Y × Y, ‖φ z.1 * φ z.2‖ₑ ^ 2 ∂(ν.prod ν) ≠ ∞ := by
    simp_rw [eNorm_mul, mul_pow]
    rw [lintegral_prod_mul (hφ.eNorm.pow_const 2).aemeasurable (hφ.eNorm.pow_const 2).aemeasurable]
    exact ENNReal.mul_ne_top hφ2 hφ2
  have hI := integrable_conj_mul (Flow.memLp_two hum hu2) (Flow.memLp_two hFm hF2)
  have h3 := integral_antisym' ν (F := fun a b => conj (φ a * φ b) * ψ (insO i (insO k (y, a), b))) hI fun a b => by
    rw [insO_swap i k y b a, ha i (i.succAbove k) (Fin.succAbove_ne i k).symm]
    rw [mul_comm (φ b)]; ring
  rw [← h3]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  simp only [map_mul]; ring

/-- The norm of an annihilated function as a scalar product. -/
lemma integral_lft_ann (hφ : Measurable φ) (hφ2 : ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂ν = 1) (i : Fin (m + 1)) {ψ : Ω × (Fin (m + 1) → Y) → ℂ} (hψ : Measurable ψ)
    (hψ2 : ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) ≠ ∞) :
    ∫ z, conj (lft φ i (ann ν φ i ψ) z) * ψ z ∂(cfgM ν μ (m + 1))
      = ∫ z, conj (lft φ i (ann ν φ i ψ) z) * lft φ i (ann ν φ i ψ) z ∂(cfgM ν μ (m + 1)) := by
  have hg := measurable_ann ν hφ i hψ
  have h1' : ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂ν ≠ ∞ := by rw [hφ2]; exact ENNReal.one_ne_top
  have hg2 : ∫⁻ y, ‖ann ν φ i ψ y‖ₑ ^ 2 ∂(cfgM ν μ m) ≠ ∞ := by
    refine ne_top_of_le_ne_top hψ2 ((lintegral_ann_le ν μ hφ i hψ).trans ?_)
    rw [hφ2, one_mul]
  rw [integral_lft ν μ hφ h1' i hg hg2 hψ hψ2, integral_lft ν μ hφ h1' i hg hg2 (measurable_lft hφ i hg)
    (by rw [lintegral_lft ν μ hφ i hg, hφ2, one_mul]; exact hg2)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [ann_lft_self]
  have h2 : ∫ p, conj (φ p) * φ p ∂ν = 1 := by
    have e1 : ∀ p, conj (φ p) * φ p = ((‖φ p‖ ^ 2 : ℝ) : ℂ) := fun p => by rw [Complex.conj_mul']; push_cast; rfl
    simp_rw [e1]
    rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _) (hφ.norm.pow_const 2).aestronglyMeasurable]
    have : ∫⁻ p, ENNReal.ofReal (‖φ p‖ ^ 2) ∂ν = 1 := by
      rw [← hφ2]
      refine lintegral_congr fun p => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [this, ENNReal.toReal_one]; rfl
  rw [h2, one_mul]

/-- Bessel's inequality with the case of equality. -/
lemma bessel_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι] (x : H) (v : ι → H)
    (h1 : ∀ i, ⟪v i, x⟫_ℂ = ((‖v i‖ ^ 2 : ℝ) : ℂ)) (h2 : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0) (h : ‖x‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2) :
    x = ∑ i, v i := by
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
  have h8 : ‖x - ∑ i, v i‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa using h8))

section bessel

variable {ι : Type*} [Fintype ι] {W : Type*} [MeasurableSpace W] {P : Measure W} [SFinite P]

/-- Bessel's inequality for functions, with the case of equality. -/
lemma bessel_fun {ψ : W → ℂ} (hψ : Measurable ψ) (hψ2 : ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂P ≠ ∞) {v : ι → W → ℂ} (hv : ∀ i, Measurable (v i))
    (hv2 : ∀ i, ∫⁻ z, ‖v i z‖ₑ ^ 2 ∂P ≠ ∞) (h1 : ∀ i, ∫ z, conj (v i z) * ψ z ∂P = ∫ z, conj (v i z) * v i z ∂P)
    (h2 : ∀ i j, i ≠ j → ∫ z, conj (v i z) * v j z ∂P = 0) :
    ∑ i, ∫⁻ z, ‖v i z‖ₑ ^ 2 ∂P ≤ ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂P ∧
      (∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂P ≤ ∑ i, ∫⁻ z, ‖v i z‖ₑ ^ 2 ∂P → ψ =ᵐ[P] fun z => ∑ i, v i z) := by
  have hV := fun i => Flow.memLp_two (hv i) (hv2 i)
  have hL := Flow.memLp_two hψ hψ2
  have a1 : ∀ i, ⟪(hV i).toLp _, hL.toLp ψ⟫_ℂ = ((‖(hV i).toLp _‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [inner_toLp (hV i) hL, h1 i, ← inner_toLp (hV i) (hV i), inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have a2 : ∀ i j, i ≠ j → ⟪(hV i).toLp _, (hV j).toLp _⟫_ℂ = 0 := fun i j hij => by
    rw [inner_toLp (hV i) (hV j), h2 i j hij]
  have a3 : ∑ i, ∫⁻ z, ‖v i z‖ₑ ^ 2 ∂P = ENNReal.ofReal (∑ i, ‖(hV i).toLp _‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    exact Finset.sum_congr rfl fun i _ => (Flow.norm_toLp_two (hV i)).symm
  constructor
  · have := ENNReal.ofReal_le_ofReal (bessel_sum (hL.toLp ψ) (fun i => (hV i).toLp _) a1 a2)
    rwa [← a3, Flow.norm_toLp_two hL] at this
  · intro h
    rw [a3, ← Flow.norm_toLp_two hL, ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => by positivity)] at h
    have b := bessel_eq (hL.toLp ψ) (fun i => (hV i).toLp _) a1 a2 h
    have b1 := hL.coeFn_toLp
    have b2 := (MeasureTheory.Lp.coeFn_fun_finsetSum (μ := P) (p := 2) Finset.univ fun i => (hV i).toLp _)
    have b3 : ∀ᵐ z ∂P, ∀ i, ((hV i).toLp _ : W → ℂ) z = v i z := ae_all_iff.mpr fun i => (hV i).coeFn_toLp
    rw [← b] at b2
    filter_upwards [b1, b2, b3] with z c1 c2 c3
    rw [← c1, c2]
    exact Finset.sum_congr rfl fun i _ => c3 i

end bessel

/-- Integrals of the squares of the vectors. -/
lemma lintegral_lft_ann (hφ : Measurable φ) (hφ2 : ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂ν = 1) (i : Fin (m + 1)) {ψ : Ω × (Fin (m + 1) → Y) → ℂ} (hψ : Measurable ψ) :
    ∫⁻ z, ‖lft φ i (ann ν φ i ψ) z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) = ∫⁻ y, ‖ann ν φ i ψ y‖ₑ ^ 2 ∂(cfgM ν μ m) := by
  rw [lintegral_lft ν μ hφ i (measurable_ann ν hφ i hψ), hφ2, one_mul]

lemma ann_ne_top (hφ : Measurable φ) (hφ2 : ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂ν = 1) (i : Fin (m + 1)) {ψ : Ω × (Fin (m + 1) → Y) → ℂ} (hψ : Measurable ψ)
    (hψ2 : ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) ≠ ∞) : ∫⁻ y, ‖ann ν φ i ψ y‖ₑ ^ 2 ∂(cfgM ν μ m) ≠ ∞ := by
  refine ne_top_of_le_ne_top hψ2 ((lintegral_ann_le ν μ hφ i hψ).trans ?_)
  rw [hφ2, one_mul]

/-- **The Pauli principle for general orbitals.** -/
theorem pauli_orb (hφ : Measurable φ) (hφ2 : ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂ν = 1) {ψ : Ω × (Fin (m + 1) → Y) → ℂ} (hψ : Measurable ψ)
    (hψ2 : ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) ≠ ∞) (ha : ∀ i j : Fin (m + 1), i ≠ j → ∀ ω z, ψ (ω, z ∘ Equiv.swap i j) = - ψ (ω, z)) :
    ∑ i, ∫⁻ y, ‖ann ν φ i ψ y‖ₑ ^ 2 ∂(cfgM ν μ m) ≤ ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) := by
  have h1' : ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂ν ≠ ∞ := by rw [hφ2]; exact ENNReal.one_ne_top
  have hg := fun i => measurable_ann ν hφ i hψ
  have hg2 := fun i => ann_ne_top ν μ hφ hφ2 i hψ hψ2
  have hv := fun i => measurable_lft hφ i (hg i)
  have hv2 : ∀ i, ∫⁻ z, ‖lft φ i (ann ν φ i ψ) z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) ≠ ∞ := fun i => by rw [lintegral_lft_ann ν μ hφ hφ2 i hψ]; exact hg2 i
  have h := (bessel_fun hψ hψ2 hv hv2 (fun i => integral_lft_ann ν μ hφ hφ2 i hψ hψ2) fun i j hij => ?_).1
  · simp_rw [lintegral_lft_ann ν μ hφ hφ2 _ hψ] at h; exact h
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    cases m with
    | zero => exact k.elim0
    | succ m =>
      rw [← hk, integral_lft ν μ hφ h1' i (hg i) (hg2 i) (hv _) (hv2 _)]
      refine integral_eq_zero_of_ae ?_
      have e1 := lft_congr ν μ (φ := φ) k (ann_ann ν μ hφ h1' hψ hψ2 ha (i.succAbove k) (k.predAbove i))
      filter_upwards [e1] with y hy
      rw [ann_lft_ne, hy]
      unfold lft; simp

/-- **Bessel's inequality** in one variable, with the case of equality. -/
theorem bessel_orb {K : Type*} [Fintype K] {φ : K → Y → ℂ} (hφ : ∀ a, Measurable (φ a)) (hφ2 : ∀ a, ∫⁻ p, ‖φ a p‖ₑ ^ 2 ∂ν = 1)
    (hφ0 : ∀ a b, a ≠ b → ∫ p, conj (φ a p) * φ b p ∂ν = 0) (i : Fin (m + 1)) {ψ : Ω × (Fin (m + 1) → Y) → ℂ} (hψ : Measurable ψ)
    (hψ2 : ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) ≠ ∞) :
    ∑ a, ∫⁻ y, ‖ann ν (φ a) i ψ y‖ₑ ^ 2 ∂(cfgM ν μ m) ≤ ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) ∧
      (∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) ≤ ∑ a, ∫⁻ y, ‖ann ν (φ a) i ψ y‖ₑ ^ 2 ∂(cfgM ν μ m) →
        ψ =ᵐ[cfgM ν μ (m + 1)] fun z => ∑ a, lft (φ a) i (ann ν (φ a) i ψ) z) := by
  have h1' : ∀ a, ∫⁻ p, ‖φ a p‖ₑ ^ 2 ∂ν ≠ ∞ := fun a => by rw [hφ2]; exact ENNReal.one_ne_top
  have hg := fun a => measurable_ann ν (hφ a) i hψ
  have hg2 := fun a => ann_ne_top ν μ (hφ a) (hφ2 a) i hψ hψ2
  have hv := fun a => measurable_lft (hφ a) i (hg a)
  have hv2 : ∀ a, ∫⁻ z, ‖lft (φ a) i (ann ν (φ a) i ψ) z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) ≠ ∞ := fun a => by
    rw [lintegral_lft_ann ν μ (hφ a) (hφ2 a) i hψ]; exact hg2 a
  have h := bessel_fun hψ hψ2 hv hv2 (fun a => integral_lft_ann ν μ (hφ a) (hφ2 a) i hψ hψ2) fun a b hab => ?_
  · simp_rw [lintegral_lft_ann ν μ (hφ _) (hφ2 _) i hψ] at h; exact h
  · rw [integral_lft ν μ (hφ a) (h1' a) i (hg a) (hg2 a) (hv _) (hv2 _)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [ann_lft_self, hφ0 a b hab]; simp

end GCOT
