import GCOT.Poisson

/-!
# Purity of the components of the bosonic minimizers

* `Comp.parallel`: if there is equality in the Hoffmann-Ostenhof inequality, then `√P ∂ψ = ψ ∂√P`;
* `Comp.RankOne`: the component is `λ |Ψ⟩⟨Ψ|`; its kernel is computed in `Comp.RankOne.kernel`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat} {n : ℕ}

/-- The component is of the form `λ |Ψ⟩⟨Ψ|`: its purification is `c(ω) Ψ(z)`. -/
def Comp.RankOne (C : Comp d q s n) (Ψ : (Fin n → Pt d q) → ℝ) : Prop :=
  ∃ c : C.Ω → ℂ, Measurable c ∧ ∀ᵐ z ∂(C.μ.prod (confMeas d q (Fin n))), C.ψ z = c z.1 * Ψ z.2

/-- The kernel of the density matrix `Γ_n`. -/
noncomputable def Comp.kernel (C : Comp d q s n) (z z' : Fin n → Pt d q) : ℂ :=
  ∫ ω, C.ψ (ω, z) * (starRingEnd ℂ) (C.ψ (ω, z')) ∂C.μ

lemma Comp.kinetic_reg (C : Comp d q s n) (hk : C.kinetic ≠ ∞) (i : Fin n) (c : Fin d) :
    ((partFlow d q (Fin n) i (coord c)).prodRight C.μ).Reg C.ψ := by
  refine ⟨C.meas, C.fin, fun h => hk ?_⟩
  unfold Comp.kinetic kin kinOne
  exact ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ _, ENNReal.sum_eq_top.2 ⟨c, Finset.mem_univ _, h⟩⟩

lemma sum_eq_of_le {ι : Type*} {S : Finset ι} {a b : ι → ℝ≥0∞} (h : ∀ i ∈ S, a i ≤ b i) (hb : ∑ i ∈ S, b i ≠ ∞)
    (he : ∑ i ∈ S, b i ≤ ∑ i ∈ S, a i) : ∀ i ∈ S, a i = b i := by
  classical
  intro i hi
  refine le_antisymm (h i hi) ?_
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi] at he
  have h1 : ∑ j ∈ S.erase i, a j ≤ ∑ j ∈ S.erase i, b j :=
    Finset.sum_le_sum fun j hj => h j (Finset.mem_of_mem_erase hj)
  have h2 : ∑ j ∈ S.erase i, b j ≠ ∞ := by
    refine ne_top_of_le_ne_top hb ?_
    exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  exact (ENNReal.add_le_add_iff_right h2).1 (he.trans (by gcongr))

/-- Equality in the Hoffmann-Ostenhof inequality. -/
lemma Comp.parallel (C : Comp d q s n) (hk : C.kinetic ≠ ∞) (he : C.kinetic ≤ C.amp_wave.comp.kinetic)
    (i : Fin n) (c : Fin d) : ∀ᵐ z ∂(C.μ.prod (confMeas d q (Fin n))),
      C.amp z.2 • ((partFlow d q (Fin n) i (coord c)).prodRight C.μ).deriv C.ψ z
        = pd i c C.amp z.2 • C.ψ z := by
  set τ := partFlow d q (Fin n) i (coord c) with hτ
  have hr := C.kinetic_reg hk i c
  have hu : τ.Reg C.amp := C.amp_reg hk i c
  -- equality of the energies in the direction (i, c)
  have h1 : τ.energy C.amp = (τ.prodRight C.μ).energy C.ψ := by
    rw [C.amp_wave.kinetic] at he
    have hle : ∀ i c, (partFlow d q (Fin n) i (coord c)).energy C.amp
        ≤ ((partFlow d q (Fin n) i (coord c)).prodRight C.μ).energy C.ψ := fun i c =>
      Flow.energy_marg_le _ C.μ C.meas C.fin
    have a1 := sum_eq_of_le (S := Finset.univ) (fun i _ => Finset.sum_le_sum fun c _ => hle i c) hk he i
      (Finset.mem_univ _)
    have hk' : ∑ c, ((partFlow d q (Fin n) i (coord c)).prodRight C.μ).energy C.ψ ≠ ∞ := fun h => hk (by
      unfold Comp.kinetic kin kinOne
      exact ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ _, h⟩)
    exact sum_eq_of_le (S := Finset.univ) (fun c _ => hle i c) hk' a1.ge c (Finset.mem_univ _)
  set u' : (Fin n → Pt d q) → ℝ := τ.deriv C.amp with hu'
  have hm : Measurable fun z : C.Ω × (Fin n → Pt d q) =>
      ‖(τ.prodRight C.μ).deriv C.ψ z - (u' z.2 / C.amp z.2) • C.ψ z‖ₑ ^ 2 := by
    have m1 : Measurable u' := Flow.measurable_deriv _
    exact ((Flow.measurable_deriv _).sub (((m1.div hu.meas).comp measurable_snd).smul C.meas)).eNorm.pow_const 2
  have hm2 : Measurable fun z : C.Ω × (Fin n → Pt d q) => ‖(τ.prodRight C.μ).deriv C.ψ z‖ₑ ^ 2 :=
    (Flow.measurable_deriv _).eNorm.pow_const 2
  have h2 : (τ.prodRight C.μ).energy C.ψ
      = ∫⁻ z, ‖(τ.prodRight C.μ).deriv C.ψ z - (u' z.2 / C.amp z.2) • C.ψ z‖ₑ ^ 2
          ∂(C.μ.prod (confMeas d q (Fin n))) + τ.energy C.amp := by
    rw [← hr.lintegral_deriv, lintegral_prod_symm' _ hm2, lintegral_prod_symm' _ hm, ← hu.lintegral_deriv,
      ← lintegral_add_left hm.lintegral_prod_left']
    refine lintegral_congr_ae ?_
    filter_upwards [hr.marg_deriv C.μ] with z hz
    exact hz.2.2
  have h3 : ∫⁻ z, ‖(τ.prodRight C.μ).deriv C.ψ z - (u' z.2 / C.amp z.2) • C.ψ z‖ₑ ^ 2
      ∂(C.μ.prod (confMeas d q (Fin n))) = 0 := by
    rw [← h1] at h2
    have : 0 + τ.energy C.amp = _ + τ.energy C.amp := (zero_add _).trans h2
    exact ((ENNReal.add_left_inj hu.en).1 this).symm
  rw [lintegral_eq_zero_iff hm] at h3
  have h4 : ∀ᵐ z ∂(C.μ.prod (confMeas d q (Fin n))), C.amp z.2 = 0 → u' z.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae hu.deriv_eq_zero
  filter_upwards [h3, h4] with z a1 a2
  have a3 : (τ.prodRight C.μ).deriv C.ψ z - (u' z.2 / C.amp z.2) • C.ψ z = 0 := by simpa using a1
  show C.amp z.2 • (τ.prodRight C.μ).deriv C.ψ z = u' z.2 • C.ψ z
  by_cases h0 : C.amp z.2 = 0
  · rw [h0, a2 h0]; simp
  · rw [sub_eq_zero.1 a3, smul_smul]
    congr 1
    field_simp

/-- `ψ(ω, ·)` vanishes where `P = 0`. -/
lemma Comp.ψ_zero (C : Comp d q s n) : ∀ᵐ z ∂(C.μ.prod (confMeas d q (Fin n))), C.amp z.2 = 0 → C.ψ z = 0 := by
  have hT : MeasurableSet {z | C.amp z = 0} := C.amp_wave.meas (measurableSet_singleton 0)
  have hT' : MeasurableSet {z : C.Ω × (Fin n → Pt d q) | C.amp z.2 = 0} := measurable_snd hT
  have h := C.lintegral_amp_mul (F := {z | C.amp z = 0}.indicator fun _ => 1) (measurable_const.indicator hT)
  have h0 : ∫⁻ z, {z | C.amp z = 0}.indicator (fun _ => 1) z * ‖C.amp z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) = 0 := by
    rw [lintegral_congr (g := fun _ => 0)]
    · simp
    · intro z
      by_cases hz : z ∈ {z | C.amp z = 0}
      · have : C.amp z = 0 := hz
        simp [this]
      · rw [indicator_of_notMem hz, zero_mul]
  rw [h0] at h
  unfold Comp.ex expect at h
  have hm : Measurable fun z : C.Ω × (Fin n → Pt d q) =>
      {z | C.amp z = 0}.indicator (fun _ => (1 : ℝ≥0∞)) z.2 * ‖C.ψ z‖ₑ ^ 2 :=
    ((measurable_const.indicator hT).comp measurable_snd).mul C.measurable_sq
  have h2 := (lintegral_eq_zero_iff hm).1 h.symm
  filter_upwards [h2] with z hz h3
  have h4 : z.2 ∈ {z | C.amp z = 0} := h3
  rw [indicator_of_mem h4] at hz
  simpa using hz

/-- If almost all the functions `ψ(ω, ·)` are proportional to `Ψ`, then the component has rank one. -/
lemma Comp.rankOne_of_ae (C : Comp d q s n) {Ψ : (Fin n → Pt d q) → ℝ} (hΨ : Measurable Ψ)
    (h1 : ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) = 1)
    (h : ∀ᵐ ω ∂C.μ, ∃ a : ℂ, ∀ᵐ z ∂(confMeas d q (Fin n)), C.ψ (ω, z) = a * Ψ z) : C.RankOne Ψ := by
  have hΨc : Measurable fun z => (Ψ z : ℂ) := Complex.measurable_ofReal.comp hΨ
  set c : C.Ω → ℂ := fun ω => ∫ z, C.ψ (ω, z) * Ψ z ∂(confMeas d q (Fin n)) with hc
  have hcm : Measurable c := by
    have : Measurable fun z : C.Ω × (Fin n → Pt d q) => C.ψ z * Ψ z.2 := C.meas.mul (hΨc.comp measurable_snd)
    exact (this.stronglyMeasurable.integral_prod_right').measurable
  refine ⟨c, hcm, ?_⟩
  have hm : MeasurableSet {z : C.Ω × (Fin n → Pt d q) | C.ψ z = c z.1 * Ψ z.2} :=
    measurableSet_eq_fun C.meas ((hcm.comp measurable_fst).mul (hΨc.comp measurable_snd))
  refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
  have h2 : ∫ z, (Ψ z : ℂ) * Ψ z ∂(confMeas d q (Fin n)) = 1 := by
    have e1 : ∀ z, (Ψ z : ℂ) * Ψ z = ((Ψ z ^ 2 : ℝ) : ℂ) := fun z => by push_cast; ring
    simp only [e1]
    rw [integral_complex_ofReal]
    have e2 : ∫ z, Ψ z ^ 2 ∂(confMeas d q (Fin n)) = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
        (hΨ.pow_const 2).aestronglyMeasurable]
      simp only [← Flow.enorm_real_sq]
      rw [h1]; rfl
    rw [e2]; rfl
  filter_upwards [h] with ω hω
  obtain ⟨a, ha⟩ := hω
  have h3 : c ω = a := by
    have : ∀ᵐ z ∂(confMeas d q (Fin n)), C.ψ (ω, z) * Ψ z = a * ((Ψ z : ℂ) * Ψ z) := by
      filter_upwards [ha] with z hz
      rw [hz]; ring
    rw [hc]
    dsimp only
    rw [integral_congr_ae this, integral_const_mul, h2, mul_one]
  filter_upwards [ha] with z hz
  show C.ψ (ω, z) = c ω * Ψ z
  rw [h3, hz]

/-- The kernel of a component of rank one: `Γ_n = Tr(Γ_n) |Ψ⟩⟨Ψ|`. -/
lemma Comp.RankOne.kernel {C : Comp d q s n} {Ψ : (Fin n → Pt d q) → ℝ} (h : C.RankOne Ψ) (hΨ : Measurable Ψ)
    (h1 : ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) = 1) :
    ∀ᵐ z ∂(confMeas d q (Fin n)), ∀ᵐ z' ∂(confMeas d q (Fin n)),
      C.kernel z z' = C.trace.toReal * Ψ z * Ψ z' := by
  obtain ⟨c, hcm, hc⟩ := h
  have h2 : ∀ᵐ z ∂(confMeas d q (Fin n)), ∀ᵐ ω ∂C.μ, C.ψ (ω, z) = c ω * Ψ z :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hc)
  have htr : C.trace = ∫⁻ ω, ‖c ω‖ₑ ^ 2 ∂C.μ := by
    unfold Comp.trace mass
    have e : ∀ᵐ z ∂(C.μ.prod (confMeas d q (Fin n))), ‖C.ψ z‖ₑ ^ 2 = ‖c z.1‖ₑ ^ 2 * ‖Ψ z.2‖ₑ ^ 2 := by
      filter_upwards [hc] with z hz
      rw [hz, eNorm_mul, mul_pow, enorm_ofReal_sq]
    rw [lintegral_congr_ae e, lintegral_prod_mul (hcm.eNorm.pow_const 2).aemeasurable
      (hΨ.eNorm.pow_const 2).aemeasurable, h1, mul_one]
  have htr2 : ∫ ω, c ω * (starRingEnd ℂ) (c ω) ∂C.μ = (C.trace.toReal : ℂ) := by
    have e1 : ∀ ω, c ω * (starRingEnd ℂ) (c ω) = ((‖c ω‖ ^ 2 : ℝ) : ℂ) := fun ω => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [e1]
    rw [integral_complex_ofReal, htr, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
      (hcm.norm.pow_const 2).aestronglyMeasurable]
    congr 2
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  filter_upwards [h2] with z hz
  filter_upwards [h2] with z' hz'
  unfold Comp.kernel
  have : ∀ᵐ ω ∂C.μ, C.ψ (ω, z) * (starRingEnd ℂ) (C.ψ (ω, z')) = (c ω * (starRingEnd ℂ) (c ω)) * (Ψ z * Ψ z') := by
    filter_upwards [hz, hz'] with ω a1 a2
    rw [a1, a2, map_mul, Complex.conj_ofReal]; ring
  rw [integral_congr_ae this, integral_mul_const, htr2]
  ring

lemma Comp.RankOne.law {C : Comp d q s n} {Ψ : (Fin n → Pt d q) → ℝ} (h : C.RankOne Ψ) (hΨ : Measurable Ψ)
    (h1 : ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) = 1) :
    C.law = C.trace • (confMeas d q (Fin n)).withDensity fun z => ‖Ψ z‖ₑ ^ 2 := by
  obtain ⟨c, hcm, hc⟩ := h
  have hΨ2 : Measurable fun z => ‖Ψ z‖ₑ ^ 2 := hΨ.eNorm.pow_const 2
  have key : ∀ F : (Fin n → Pt d q) → ℝ≥0∞, Measurable F → C.ex F
      = (∫⁻ ω, ‖c ω‖ₑ ^ 2 ∂C.μ) * ∫⁻ z, F z * ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) := by
    intro F hF
    unfold Comp.ex expect
    have e : ∀ᵐ z ∂(C.μ.prod (confMeas d q (Fin n))), F z.2 * ‖C.ψ z‖ₑ ^ 2
        = ‖c z.1‖ₑ ^ 2 * (F z.2 * ‖Ψ z.2‖ₑ ^ 2) := by
      filter_upwards [hc] with z hz
      rw [hz, eNorm_mul, mul_pow, enorm_ofReal_sq]; ring
    rw [lintegral_congr_ae e]
    exact lintegral_prod_mul (hcm.eNorm.pow_const 2).aemeasurable (hF.mul hΨ2).aemeasurable
  have htr : C.trace = ∫⁻ ω, ‖c ω‖ₑ ^ 2 ∂C.μ := by
    rw [C.trace_eq_ex, key 1 measurable_one]
    simp [h1]
  refine Comp.measure_ext_lintegral fun F hF => ?_
  rw [C.lintegral_law hF, key F hF, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hΨ2 hF,
    ← htr, smul_eq_mul]
  congr 1
  exact lintegral_congr fun z => mul_comm _ _

/-- A component with trace zero. -/
lemma Comp.ψ_of_trace_zero (C : Comp d q s n) (h : C.trace = 0) :
    ∀ᵐ z ∂(C.μ.prod (confMeas d q (Fin n))), C.ψ z = 0 := by
  have h1 := (lintegral_eq_zero_iff C.measurable_sq).1 h
  filter_upwards [h1] with z hz
  simpa using hz

lemma Comp.trace_eq_amp (C : Comp d q s n) : C.trace = ∫⁻ z, ‖C.amp z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) := by
  have h := C.lintegral_amp_mul (F := 1) measurable_one
  simp only [Pi.one_apply, one_mul] at h
  rw [h, ← C.trace_eq_ex]

end GCOT
