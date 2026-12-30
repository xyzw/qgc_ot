import GCOT.UEGBall
import GCOT.FinFermi
import GCOT.ShiftCont
import GCOT.ExistFermi

/-!
# The smoothed balls have a density with `√ρ ∈ H¹`

In `cor:ueg_charge` the density `ρ_L = ρ₀ 1_{B_{L-2δ}} * χ_δ` satisfies `√ρ_L ∈ H¹(ℝ³)` when `√χ ∈ H¹(ℝ³)`. Hence the minimizers exist.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- The energy of a dilated function. -/
lemma energy_dilate {d : ℕ} (v : X d) {g : X d → ℂ} (hg : Measurable g) (hg2 : ∫⁻ x, ‖g x‖ₑ ^ 2 ≠ ∞) {c : ℝ} (hc : 0 < c) :
    (trFlow d v).energy (fun x => g (c • x)) ≤ ENNReal.ofReal |(c ^ d)⁻¹| * (ENNReal.ofReal (c ^ 2) * (trFlow d v).energy g) := by
  refine iSup_le fun k => ?_
  have hk := step_pos k
  unfold Flow.quot Flow.incr
  set F : X d → ℝ≥0∞ := fun x => ‖g (x + (c * step k) • v) - g x‖ₑ ^ 2 with hF
  have hFm : Measurable F := ((hg.comp (measurable_id.add_const _)).sub hg).eNorm.pow_const 2
  have e1 : ∫⁻ x, ‖g (c • (trFlow d v).act (step k) x) - g (c • x)‖ₑ ^ 2 = ENNReal.ofReal |(c ^ d)⁻¹| * ∫⁻ x, F x := by
    have h0 := Measure.map_addHaar_smul (volume : Measure (X d)) hc.ne'
    rw [finrank_euclideanSpace, Fintype.card_fin] at h0
    have h1 : ∫⁻ x : X d, F (c • x) = ENNReal.ofReal |(c ^ d)⁻¹| * ∫⁻ y, F y := by
      rw [← lintegral_map hFm (measurable_const_smul c), h0, lintegral_smul_measure, smul_eq_mul]
    rw [← h1]
    refine lintegral_congr fun x => ?_
    show ‖g (c • (x + step k • v)) - g (c • x)‖ₑ ^ 2 = ‖g (c • x + (c * step k) • v) - g (c • x)‖ₑ ^ 2
    rw [smul_add, smul_smul]
  have e2 : ∫⁻ x, F x ≤ ENNReal.ofReal ((c * step k) ^ 2) * (trFlow d v).energy g := by
    have h1 := (trFlow d v).nincr_le hg ?_ (c * step k)
    · have h2 := (trFlow d v).nincr_sq hg (c * step k)
      calc ∫⁻ x, F x = (trFlow d v).nincr g (c * step k) ^ 2 := h2.symm
        _ ≤ (ENNReal.ofReal |c * step k| * (trFlow d v).energy g ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
        _ = _ := by
            rw [mul_pow, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
    · rw [tendsto_iff_seq_tendsto]
      intro t ht
      have h3 : Tendsto (fun j => t j • v) atTop (𝓝 0) := by simpa using ht.smul_const v
      exact tendsto_shift_L2 volume (memLp_two_of hg hg2) h3
  rw [e1]
  have h4 : 4 ^ k * ENNReal.ofReal ((c * step k) ^ 2) = ENNReal.ofReal (c ^ 2) := by
    have : (4 : ℝ≥0∞) ^ k = ENNReal.ofReal (4 ^ k) := by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [this, ← ENNReal.ofReal_mul (by positivity), mul_pow, mul_left_comm, step_sq_mul, mul_one]
  calc 4 ^ k * (ENNReal.ofReal |(c ^ d)⁻¹| * ∫⁻ x, F x) ≤ 4 ^ k * (ENNReal.ofReal |(c ^ d)⁻¹| * (ENNReal.ofReal ((c * step k) ^ 2) * (trFlow d v).energy g)) := by gcongr
    _ = ENNReal.ofReal |(c ^ d)⁻¹| * ((4 ^ k * ENNReal.ofReal ((c * step k) ^ 2)) * (trFlow d v).energy g) := by ring
    _ = _ := by rw [h4]

lemma energy_ofReal {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} (τ : Flow Z ν) (u : Z → ℝ) : τ.energy (fun z => (u z : ℂ)) = τ.energy u := by
  unfold Flow.energy Flow.quot Flow.incr
  simp_rw [← Complex.ofReal_sub, enorm_ofReal']

lemma ae_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) {p : X d → Prop} (h : ∀ᵐ x : X d, p x) : ∀ᵐ x : X d, p (c • x) := by
  have hq : QuasiMeasurePreserving (fun y : X d => c • y) volume volume := by
    refine ⟨(measurable_const_smul _).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul (volume : Measure (X d)) hc]
    exact Measure.smul_absolutelyContinuous
  exact hq.ae h

variable {ρ₀ L δ : ℝ} {χ : X 3 → ℝ≥0∞}

set_option maxHeartbeats 1000000 in
/-- The density `ρ₀ 1_{B_{L-2δ}} * χ_δ` is the marginal of a function with a finite energy. -/
theorem sqrtH1_ballD (hδ : 0 < δ) (hχm : Measurable χ) (hχ : ∫⁻ x, χ x = 1) (h : SqrtH1 (volume.withDensity χ)) :
    SqrtH1 (volume.withDensity (ballD ρ₀ L δ χ)) := by
  obtain ⟨u, hu, -, hu1, hu2⟩ := h
  have hum2 : Measurable fun x => ‖u x‖ₑ ^ 2 := hu.eNorm.pow_const 2
  have hae : χ =ᵐ[volume] fun x => ‖u x‖ₑ ^ 2 :=
    (withDensity_eq_iff hχm.aemeasurable hum2.aemeasurable (by rw [hχ]; exact ENNReal.one_ne_top)).1 hu1
  have hus : ∫⁻ x, ‖u x‖ₑ ^ 2 = 1 := by rw [← lintegral_congr_ae hae, hχ]
  have hc : 0 < δ⁻¹ := inv_pos.2 hδ
  set B := Metric.ball (0 : X 3) (L - 2 * δ) with hB
  set κ : ℝ := √(ρ₀ ⊔ 0) * √((δ ^ 3)⁻¹) with hκ
  have hκ2 : ‖(κ : ℂ)‖ₑ ^ 2 = ENNReal.ofReal ρ₀ * ENNReal.ofReal (δ ^ 3)⁻¹ := by
    rw [enorm_ofReal', Flow.enorm_real_sq, hκ, mul_pow, Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt (by positivity),
      ENNReal.ofReal_mul (le_max_right _ _)]
    congr 1
    rw [ENNReal.ofReal_max]; simp
  set G : X 3 → ℂ := fun x => (u (δ⁻¹ • x) : ℂ) with hG
  have hGm : Measurable G := Complex.measurable_ofReal.comp (hu.comp (measurable_const_smul δ⁻¹))
  set f : X 3 × X 3 → ℂ := fun p => B.indicator (fun _ => (κ : ℂ)) p.1 * G (p.2 - p.1) with hf
  have hfm : Measurable f := ((measurable_const.indicator measurableSet_ball).comp measurable_fst).mul (hGm.comp (measurable_snd.sub measurable_fst))
  have hf2 : ∀ y x, ‖f (y, x)‖ₑ ^ 2 = B.indicator 1 y * (ENNReal.ofReal ρ₀ * (ENNReal.ofReal (δ ^ 3)⁻¹ * ‖u (δ⁻¹ • (x - y))‖ₑ ^ 2)) := fun y x => by
    rw [hf]; simp only
    rw [eNorm_mul, mul_pow, hG]; simp only
    rw [enorm_ofReal']
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, indicator_of_mem hy, hκ2]; simp only [Pi.one_apply]; ring
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]; simp
  have hmarg : ∀ x, ∫⁻ y, ‖f (y, x)‖ₑ ^ 2 = ballD ρ₀ L δ χ x := fun x => by
    simp_rw [hf2]
    unfold ballD
    have hae2 : ∀ᵐ y : X 3, χ (δ⁻¹ • y) = ‖u (δ⁻¹ • y)‖ₑ ^ 2 := ae_smul hc.ne' (p := fun y => χ y = ‖u y‖ₑ ^ 2) hae
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← lintegral_sub_left_eq_self (fun y => B.indicator 1 y * (ENNReal.ofReal ρ₀ * (ENNReal.ofReal (δ ^ 3)⁻¹ * ‖u (δ⁻¹ • (x - y))‖ₑ ^ 2))) x]
    refine lintegral_congr_ae ?_
    filter_upwards [hae2] with y hy
    rw [sub_sub_cancel, hy]; ring
  have hfin : ∀ x, ∫⁻ y, ‖f (y, x)‖ₑ ^ 2 ≠ ∞ := fun x => by
    rw [hmarg]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ballD_le hχm hχ hδ x)
  have hfin2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(volume.prod volume) ≠ ∞ := by
    rw [lintegral_prod_symm' _ (hfm.eNorm.pow_const 2)]
    simp_rw [hmarg]
    rw [lintegral_ballD hχm hχ hδ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  refine ⟨Flow.marg volume f, Flow.measurable_marg volume hfm, fun x => Real.sqrt_nonneg _, ?_, ?_⟩
  · congr 1; ext1 x
    rw [Flow.enorm_marg_sq volume f x (hfin x), hmarg]
  · refine lt_top_iff_ne_top.2 (ENNReal.sum_ne_top.2 fun c _ => ne_top_of_le_ne_top ?_ ((transFlow (coord c)).energy_marg_le volume hfm hfin2))
    have hGE : (trFlow 3 (coord c)).energy G ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (energy_dilate (coord c) (g := fun x => (u x : ℂ)) (Complex.measurable_ofReal.comp hu) (by
        simp_rw [enorm_ofReal']; rw [hus]; exact ENNReal.one_ne_top) hc)
      rw [energy_ofReal]
      have h1 : (trFlow 3 (coord c)).energy u ≠ ∞ :=
        ne_top_of_le_ne_top hu2.ne (Finset.single_le_sum (f := fun c => (transFlow (coord c)).energy u) (fun _ _ => zero_le) (Finset.mem_univ c))
      finiteness
    refine ne_top_of_le_ne_top (b := volume B * (‖(κ : ℂ)‖ₑ ^ 2 * (trFlow 3 (coord c)).energy G)) ?_ ?_
    · exact ENNReal.mul_ne_top measure_ball_lt_top.ne (ENNReal.mul_ne_top (by finiteness) hGE)
    refine iSup_le fun k => ?_
    have hm : Measurable fun z : X 3 × X 3 => ‖f (z.1, z.2 + step k • coord c) - f z‖ₑ ^ 2 :=
      ((hfm.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hfm).eNorm.pow_const 2
    have hmG : Measurable fun x => ‖G (x + step k • coord c) - G x‖ₑ ^ 2 := ((hGm.comp (measurable_id.add_const _)).sub hGm).eNorm.pow_const 2
    have e1 : ((transFlow (coord c)).prodRight volume).incr f (step k) = volume B * (‖(κ : ℂ)‖ₑ ^ 2 * (trFlow 3 (coord c)).incr G (step k)) := by
      show ∫⁻ z : X 3 × X 3, ‖f (z.1, z.2 + step k • coord c) - f z‖ₑ ^ 2 ∂(volume.prod volume) = _
      rw [lintegral_prod _ hm.aemeasurable]
      have e2 : ∀ y : X 3, ∫⁻ x, ‖f (y, x + step k • coord c) - f (y, x)‖ₑ ^ 2 = B.indicator 1 y * (‖(κ : ℂ)‖ₑ ^ 2 * (trFlow 3 (coord c)).incr G (step k)) := fun y => by
        have e3 : ∀ x, ‖f (y, x + step k • coord c) - f (y, x)‖ₑ ^ 2 = B.indicator 1 y * (‖(κ : ℂ)‖ₑ ^ 2 * ‖G (x - y + step k • coord c) - G (x - y)‖ₑ ^ 2) := fun x => by
          rw [hf]; simp only
          rw [← mul_sub, eNorm_mul, mul_pow, show x + step k • coord c - y = x - y + step k • coord c by abel]
          by_cases hy : y ∈ B
          · rw [indicator_of_mem hy, indicator_of_mem hy]; simp
          · rw [indicator_of_notMem hy, indicator_of_notMem hy]; simp
        simp_rw [e3]
        have hi : (B.indicator 1 y : ℝ≥0∞) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_le_self' (fun _ _ => zero_le) y)
        rw [lintegral_const_mul' _ _ hi, lintegral_const_mul' _ _ (by finiteness),
          lintegral_sub_right_eq_self (fun x => ‖G (x + step k • coord c) - G x‖ₑ ^ 2) y]
        rfl
      simp_rw [e2]
      rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_ball), lintegral_indicator_one measurableSet_ball]
    unfold Flow.quot
    rw [e1]
    calc 4 ^ k * (volume B * (‖(κ : ℂ)‖ₑ ^ 2 * (trFlow 3 (coord c)).incr G (step k)))
        = volume B * (‖(κ : ℂ)‖ₑ ^ 2 * (4 ^ k * (trFlow 3 (coord c)).incr G (step k))) := by ring
      _ ≤ _ := by gcongr; exact (trFlow 3 (coord c)).quot_le_energy G k

/-- Minimizers for the Coulomb cost and fermions exist for all the densities with `√ρ ∈ H¹(ℝ^d)`, `d ≥ 2`. -/
theorem exists_minimizer_coul {d q : ℕ} [NeZero q] (hd : 2 ≤ d) {ħ : ℝ} (hħ : 0 < ħ) {ρ : Measure (X d)} [IsFiniteMeasure ρ] (h : SqrtH1 ρ) :
    ∃ Γ : GC d q .fermion, Γ.IsMinimizer ħ coul ∧ Γ.dens = ρ := by
  have hF := (universalF_coul_lt_top_iff (q := q) (s := .fermion) hd hħ).2 h
  obtain ⟨Γ, h1, h2, h3⟩ := exists_minimizer_fermion (q := q) (measure_ne_top ρ _) hħ.ne' (measurable_pairC measurable_coul) (by rw [universalE_pairC]; exact hF.ne)
  rw [universalE_pairC, GC.energyE_pairC] at h3
  refine ⟨Γ, ⟨h1, by rw [h2]; exact measure_ne_top _ _, by rw [h3]; exact hF.ne, fun Γ' b1 b2 => ?_⟩, h2⟩
  rw [h3]
  exact iInf_le_of_le Γ' (iInf_le_of_le b1 (iInf_le_of_le (by rw [b2, h2]) le_rfl))

/-- **`cor:ueg_charge`**, third part, with the assumption of the paper `√χ ∈ H¹(ℝ³)`: for the smoothed balls, with `δ_L = L^{-1/2}`, we have
`√ρ_L ∈ H¹(ℝ³)`, hence minimizers exist, and all their occupied sectors are at distance `O(L^{3/2})` of the charge `ρ₀ |B_L|` of the
background. -/
theorem ueg_smoothed_ball {q : ℕ} [NeZero q] {ħ : ℝ} (hħ : 0 < ħ) (hρ₀ : 0 < ρ₀) (hχm : Measurable χ) (hχ : ∫⁻ x, χ x = 1) (h : SqrtH1 (volume.withDensity χ)) :
    ∃ C : ℝ, ∀ L : ℝ, 2 ≤ L →
      SqrtH1 (volume.withDensity (ballD ρ₀ L (L ^ (-(1 / 2) : ℝ)) χ)) ∧
      (∃ Γ : GC 3 q .fermion, Γ.IsMinimizer ħ coul ∧ Γ.dens = volume.withDensity (ballD ρ₀ L (L ^ (-(1 / 2) : ℝ)) χ)) ∧
      ∀ Γ : GC 3 q .fermion, Γ.IsMinimizer ħ coul → Γ.dens = volume.withDensity (ballD ρ₀ L (L ^ (-(1 / 2) : ℝ)) χ) →
        ∀ n ∈ Γ.supp, |(n : ℝ) - ρ₀ * (volume (Metric.ball (0 : X 3) L)).toReal| ≤ C * L ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := ueg_ball (q := q) (σ := .fermion) hħ hρ₀ hχm hχ
  refine ⟨C, fun L hL => ?_⟩
  have hδ : 0 < L ^ (-(1 / 2) : ℝ) := by positivity
  have h1 := sqrtH1_ballD (ρ₀ := ρ₀) (L := L) hδ hχm hχ h
  have hfi : IsFiniteMeasure (volume.withDensity (ballD ρ₀ L (L ^ (-(1 / 2) : ℝ)) χ)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_ballD hχm hχ hδ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  exact ⟨h1, exists_minimizer_coul (by norm_num) hħ h1, fun Γ => hC Γ L hL⟩

end GCOT
