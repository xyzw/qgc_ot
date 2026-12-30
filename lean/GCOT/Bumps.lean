import GCOT.LocalLap
import GCOT.Coherent

/-!
# Smooth functions of compact support, and smooth series of them
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d : ℕ}

/-- Lipschitz functions of compact support are regular. -/
lemma reg_of_lip {f : X d → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) (hc : HasCompactSupport f) (c : Fin d) :
    (trFlow d (coord c)).Reg f := by
  have hcont := hL.continuous
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hcont
  set K := Metric.cthickening 1 (tsupport f) with hK
  have hKc : IsCompact K := hc.isCompact.cthickening
  have hKt : volume K ≠ ∞ := hKc.measure_lt_top.ne
  have h0 : ∀ x, x ∉ K → f x = 0 := fun x hx => by
    by_contra h
    exact hx (Metric.self_subset_cthickening _ (subset_tsupport f h))
  refine ⟨hcont.measurable, ?_, ?_⟩
  · have h1 : ∀ x, ‖f x‖ₑ ^ 2 ≤ K.indicator (fun _ => ENNReal.ofReal (M ^ 2)) x := by
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Flow.enorm_real_sq]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
      · rw [h0 x hx]; simp
    refine ne_top_of_le_ne_top ?_ (lintegral_mono h1)
    rw [lintegral_indicator hKc.measurableSet, setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKt
  · have h2 : (trFlow d (coord c)).energy f ≤ ENNReal.ofReal (L ^ 2) * volume K := by
      refine iSup_le fun k => ?_
      unfold Flow.quot Flow.incr
      have h3 : ∀ x, ‖f (x + step k • coord c) - f x‖ₑ ^ 2 ≤ K.indicator (fun _ => ENNReal.ofReal ((L * step k) ^ 2)) x := by
        intro x
        have hst0 : 0 ≤ step k := by unfold step; positivity
        have hst1 : step k ≤ 1 := by unfold step; exact pow_le_one₀ (by norm_num) (by norm_num)
        have hdist : dist (x + step k • coord c) x ≤ step k := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hst0]
          exact mul_le_of_le_one_right hst0 (norm_coord_le c)
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx, Flow.enorm_real_sq]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs (f _ - f x)]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          have := hL.dist_le_mul (x + step k • coord c) x
          rw [Real.dist_eq] at this
          exact this.trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
        · have h4 : f (x + step k • coord c) = 0 := by
            by_contra h
            refine hx ?_
            refine Metric.mem_cthickening_of_dist_le x _ 1 _ (subset_tsupport f h) ?_
            rw [dist_comm]; exact hdist.trans hst1
          rw [h4, h0 x hx]; simp
      calc 4 ^ k * ∫⁻ x, ‖f (x + step k • coord c) - f x‖ₑ ^ 2
          ≤ 4 ^ k * ∫⁻ x, K.indicator (fun _ => ENNReal.ofReal ((L * step k) ^ 2)) x := by gcongr with x; exact h3 x
        _ = 4 ^ k * (ENNReal.ofReal ((L * step k) ^ 2) * volume K) := by
            rw [lintegral_indicator hKc.measurableSet, setLIntegral_const]
        _ = ENNReal.ofReal (L ^ 2) * volume K := by
            rw [← mul_assoc]
            congr 1
            have h5 : (4 : ℝ≥0∞) ^ k = ENNReal.ofReal (4 ^ k) := by
              rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
            rw [h5, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            unfold step
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num, mul_left_comm, ← mul_pow]
            norm_num
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKt) h2

/-- The von Weizsäcker energy of a Lipschitz function of compact support. -/
lemma weiz_eq_gradSq {f : X d → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) (hc : HasCompactSupport f) :
    weiz f = ∫⁻ x, gradSq f x := by
  unfold weiz gradSq
  rw [lintegral_finsetSum _ fun c _ => (measurable_lineDeriv hL.continuous).eNorm.pow_const 2]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := reg_of_lip hL hc c
  rw [← h.lintegral_deriv]
  refine lintegral_congr_ae ?_
  filter_upwards [deriv_eq_lineDeriv h (Eventually.of_forall fun _ => rfl) ((hL.ae_differentiableAt (μ := volume)).mono
      fun x hx => hx.lineDifferentiableAt)] with x hx
  rw [hx]

/-- Smooth normalized bumps. -/
lemma exists_bump (c : X d) {r : ℝ} (hr : 0 < r) : ∃ b : X d → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ (∀ x, 0 ≤ b x) ∧
    (∀ x, b x ≠ 0 ↔ x ∈ Metric.ball c r) ∧ HasCompactSupport b ∧ ∫⁻ x, ‖b x‖ₑ ^ 2 = 1 := by
  let f : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x => f x) := f.contDiff
  have hs : ∀ x, f x ≠ 0 ↔ x ∈ Metric.ball c r := fun x => by
    have := f.support_eq
    rw [← this]; rfl
  have hcs : HasCompactSupport fun x => f x := f.hasCompactSupport
  have hcont : Continuous fun x => f x := hf.continuous
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hcont
  set I := ∫⁻ x, ‖f x‖ₑ ^ 2 with hI
  have hIt : I ≠ ∞ := by
    obtain ⟨L, hL⟩ := hf.lipschitzWith_of_hasCompactSupport hcs (by simp)
    by_cases hd : Nonempty (Fin d)
    · exact (reg_of_lip hL hcs hd.some).sq
    · have h1 : ∀ x, ‖f x‖ₑ ^ 2 ≤ (tsupport f).indicator (fun _ => ENNReal.ofReal (M ^ 2)) x := by
        intro x
        by_cases hx : x ∈ tsupport f
        · rw [indicator_of_mem hx, Flow.enorm_real_sq]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs (f x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
        · rw [image_eq_zero_of_notMem_tsupport hx]; simp
      refine ne_top_of_le_ne_top ?_ (lintegral_mono h1)
      rw [lintegral_indicator hcs.isCompact.measurableSet, setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcs.isCompact.measure_lt_top.ne
  have hI0 : I ≠ 0 := by
    intro h0
    have hm : Measurable fun x => ‖f x‖ₑ ^ 2 := hcont.measurable.eNorm.pow_const 2
    have h1 := (lintegral_eq_zero_iff hm).1 h0
    have h2 : volume (Metric.ball c r) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h1)
      have := (hs x).2 hx
      simpa using this
    exact (Metric.measure_ball_pos volume c hr).ne' h2
  have hIp : 0 < I.toReal := ENNReal.toReal_pos hI0 hIt
  refine ⟨fun x => √(I.toReal⁻¹) * f x, contDiff_const.mul hf, fun x => mul_nonneg (Real.sqrt_nonneg _) f.nonneg, fun x => ?_,
    hcs.mul_left, ?_⟩
  · rw [← hs x]
    have : √(I.toReal⁻¹) ≠ 0 := (Real.sqrt_pos.2 (inv_pos.2 hIp)).ne'
    exact mul_ne_zero_iff.trans (and_iff_right this)
  · have e : ∀ x, ‖√(I.toReal⁻¹) * f x‖ₑ ^ 2 = ENNReal.ofReal (I.toReal⁻¹) * ‖f x‖ₑ ^ 2 := by
      intro x
      rw [eNorm_mul, mul_pow, Flow.enorm_real_sq, Real.sq_sqrt (inv_pos.2 hIp).le]
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hI]
    nth_rewrite 2 [← ENNReal.ofReal_toReal hIt]
    rw [← ENNReal.ofReal_mul (inv_pos.2 hIp).le, inv_mul_cancel₀ hIp.ne', ENNReal.ofReal_one]

/-- Coefficients for which a series of smooth functions of compact support is smooth. -/
lemma exists_coef {f : ℕ → X d → ℝ} (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) (hc : ∀ k, HasCompactSupport (f k)) :
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ HasSum (fun k => a k ^ 2) 1 ∧ ContDiff ℝ (⊤ : ℕ∞) fun x => ∑' k, a k * f k x := by
  -- bounds on the derivatives
  have hb : ∀ k n, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (f k) x‖ ≤ C := fun k n =>
    ((hc k).iteratedFDeriv n).exists_bound_of_continuous ((hf k).continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose C hC using hb
  have hC0 : ∀ k n, 0 ≤ C k n := fun k n => (norm_nonneg _).trans (hC k n 0)
  set M : ℕ → ℝ := fun k => 1 + ∑ n ∈ Finset.range (k + 1), C k n with hM
  have hM1 : ∀ k, 1 ≤ M k := fun k => by
    have := Finset.sum_nonneg (s := Finset.range (k + 1)) fun n _ => hC0 k n
    simp only [hM]; linarith
  have hMC : ∀ k n, n ≤ k → C k n ≤ M k := fun k n hn => by
    have := Finset.single_le_sum (s := Finset.range (k + 1)) (f := fun n => C k n) (fun n _ => hC0 k n)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    simp only [hM]; linarith
  set b : ℕ → ℝ := fun k => (1 / 2) ^ k / M k with hb
  have hb0 : ∀ k, 0 < b k := fun k => div_pos (by positivity) (by linarith [hM1 k])
  have hb1 : ∀ k, b k ≤ (1 / 2) ^ k := fun k => div_le_self (by positivity) (hM1 k)
  have hsum2 : Summable fun k : ℕ => ((1 : ℝ) / 2) ^ k := summable_geometric_two
  have hS : Summable fun k => b k ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) hsum2
    have h1 : b k ≤ 1 := (hb1 k).trans (pow_le_one₀ (by norm_num) (by norm_num))
    calc b k ^ 2 = b k * b k := sq _
      _ ≤ 1 * b k := mul_le_mul_of_nonneg_right h1 (hb0 k).le
      _ ≤ _ := by rw [one_mul]; exact hb1 k
  set T := ∑' k, b k ^ 2 with hT
  have hTp : 0 < T := hS.tsum_pos (fun k => sq_nonneg _) 0 (pow_pos (hb0 0) 2)
  have hsT : 0 < √T := Real.sqrt_pos.2 hTp
  refine ⟨fun k => b k / √T, fun k => div_pos (hb0 k) hsT, ?_, ?_⟩
  · have h1 := hS.hasSum.div_const T
    rw [← hT, div_self hTp.ne'] at h1
    refine h1.congr_fun ?_ |> fun h => h
    intro k
    rw [div_pow, Real.sq_sqrt hTp.le]
  · refine contDiff_tsum_of_eventually (v := fun _ k => (1 / 2) ^ k / √T) (fun k => contDiff_const.mul (hf k))
      (fun _ _ => hsum2.div_const _) fun n _ => ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop n] with k hk x
    have h1 : iteratedFDeriv ℝ n (fun x => b k / √T * f k x) x = (b k / √T) • iteratedFDeriv ℝ n (f k) x := by
      have := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := n) (a := b k / √T) (f := f k) (x := x)
        ((hf k).contDiffAt.of_le (by exact_mod_cast le_top))
      exact this
    rw [h1, norm_smul, Real.norm_of_nonneg (div_pos (hb0 k) hsT).le]
    calc b k / √T * ‖iteratedFDeriv ℝ n (f k) x‖ ≤ b k / √T * M k :=
          mul_le_mul_of_nonneg_left ((hC k n x).trans (hMC k n hk)) (div_pos (hb0 k) hsT).le
      _ = (1 / 2) ^ k / √T := by
          simp only [hb]
          have : M k ≠ 0 := by linarith [hM1 k]
          field_simp

end GCOT
