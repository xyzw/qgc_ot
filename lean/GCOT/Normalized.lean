import GCOT.SmallLoc

/-!
# Families of functions with a constant `L²` norm

If `∫ φ_t² dκ` does not depend on `t`, then `φ₀` is orthogonal to the derivative `φ'` of `φ_t` at
`t = 0`. This is the cancellation of the cross terms in the IMS formula.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GCOT

variable {Y : Type*} [MeasurableSpace Y] {κ : Measure Y} {φ : ℝ → Y → ℝ} {φ' G : Y → ℝ}

lemma step_le_one (k : ℕ) : step k ≤ 1 := by
  unfold step; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma abs_step_le_one (k : ℕ) : |step k| ≤ 1 := by
  rw [abs_of_pos (step_pos k)]; exact step_le_one k

lemma tendsto_slope_step {f : ℝ → ℝ} {f' : ℝ} (h : HasDerivAt f f' 0) :
    Tendsto (fun k => (step k)⁻¹ * (f (step k) - f 0)) atTop (𝓝 f') := by
  have h1 := h.tendsto_slope_zero
  have h2 : Tendsto step atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_step, Eventually.of_forall fun k => (step_pos k).ne'⟩
  have h3 := h1.comp h2
  simpa [Function.comp_def] using h3

/-- Orthogonality of `φ₀` and `φ'`, and the resulting identity for the norm of `A φ₀ + B φ'`. -/
theorem lintegral_sq_normalized (hm : ∀ t, AEMeasurable (φ t) κ) (h0 : MemLp (φ 0) 2 κ)
    (hG : MemLp G 2 κ) (hb : ∀ t, |t| ≤ 1 → ∀ᵐ y ∂κ, |φ t y - φ 0 y| ≤ |t| * G y)
    (hd : ∀ᵐ y ∂κ, HasDerivAt (fun t => φ t y) (φ' y) 0)
    (hc : ∀ t, |t| ≤ 1 → ∫⁻ y, ENNReal.ofReal (φ t y ^ 2) ∂κ = ∫⁻ y, ENNReal.ofReal (φ 0 y ^ 2) ∂κ)
    (A B : ℝ) :
    ∫⁻ y, ‖A * φ 0 y + B * φ' y‖ₑ ^ 2 ∂κ
      = ‖A‖ₑ ^ 2 * ∫⁻ y, ‖φ 0 y‖ₑ ^ 2 ∂κ + ‖B‖ₑ ^ 2 * ∫⁻ y, ‖φ' y‖ₑ ^ 2 ∂κ := by
  -- the derivative is square-integrable
  have hslope : ∀ᵐ y ∂κ, Tendsto (fun k => (step k)⁻¹ * (φ (step k) y - φ 0 y)) atTop
      (𝓝 (φ' y)) := by
    filter_upwards [hd] with y hy using tendsto_slope_step hy
  have hm' : AEMeasurable φ' κ :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun k => ((hm (step k)).sub (hm 0)).const_mul _) hslope
  have hbk : ∀ᵐ y ∂κ, ∀ k, |φ (step k) y - φ 0 y| ≤ step k * G y := by
    refine ae_all_iff.2 fun k => ?_
    filter_upwards [hb _ (abs_step_le_one k)] with y hy
    rwa [abs_of_pos (step_pos k)] at hy
  have hbd : ∀ᵐ y ∂κ, ∀ k, |(step k)⁻¹ * (φ (step k) y - φ 0 y)| ≤ G y := by
    filter_upwards [hbk] with y hy k
    rw [abs_mul, abs_of_pos (inv_pos.2 (step_pos k)), inv_mul_le_iff₀ (step_pos k)]
    exact hy k
  have hle : ∀ᵐ y ∂κ, |φ' y| ≤ G y := by
    filter_upwards [hbd, hslope] with y h1 h2
    exact le_of_tendsto' h2.abs h1
  have h1 : MemLp φ' 2 κ := hG.mono' hm'.aestronglyMeasurable hle
  -- orthogonality
  have i0 : Integrable (fun y => φ 0 y ^ 2) κ := h0.integrable_sq
  have hLp : ∀ k, MemLp (φ (step k)) 2 κ := by
    intro k
    have h2 : MemLp (fun y => φ (step k) y - φ 0 y) 2 κ := by
      refine (hG.const_mul (step k)).mono' ((hm _).sub (hm 0)).aestronglyMeasurable ?_
      filter_upwards [hbk] with y hy using hy k
    have := h2.add h0
    refine this.ae_eq (Eventually.of_forall fun y => ?_)
    simp
  have i1 : Integrable (fun y => φ 0 y * φ' y) κ := h0.integrable_mul h1
  have horth : ∫ y, φ 0 y * φ' y ∂κ = 0 := by
    have hF : ∀ k, ∫ y, (step k)⁻¹ * (φ (step k) y ^ 2 - φ 0 y ^ 2) ∂κ = 0 := by
      intro k
      rw [integral_const_mul, integral_sub (hLp k).integrable_sq i0]
      have e1 : ∀ t, ∫ y, φ t y ^ 2 ∂κ = (∫⁻ y, ENNReal.ofReal (φ t y ^ 2) ∂κ).toReal := fun t =>
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => sq_nonneg _)
          ((hm t).pow_const 2).aestronglyMeasurable
      rw [e1, e1, hc _ (abs_step_le_one k), sub_self, mul_zero]
    have hlim : Tendsto (fun k => ∫ y, (step k)⁻¹ * (φ (step k) y ^ 2 - φ 0 y ^ 2) ∂κ) atTop
        (𝓝 (∫ y, 2 * (φ 0 y * φ' y) ∂κ)) := by
      refine tendsto_integral_of_dominated_convergence (fun y => G y * (2 * |φ 0 y| + G y))
        (fun k => ((((hm _).pow_const 2).sub ((hm 0).pow_const 2)).const_mul _).aestronglyMeasurable)
        ?_ (fun k => ?_) ?_
      · have : MemLp (fun y => 2 * |φ 0 y| + G y) 2 κ := (h0.abs.const_mul 2).add hG
        exact hG.integrable_mul this
      · filter_upwards [hbd, hbk] with y h2 h3
        have e : (step k)⁻¹ * (φ (step k) y ^ 2 - φ 0 y ^ 2)
            = ((step k)⁻¹ * (φ (step k) y - φ 0 y)) * (2 * φ 0 y + (φ (step k) y - φ 0 y)) := by ring
        rw [e, Real.norm_eq_abs, abs_mul]
        have hG0 : 0 ≤ G y := (abs_nonneg _).trans (h2 0)
        refine mul_le_mul (h2 k) ?_ (abs_nonneg _) hG0
        refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        · exact (h3 k).trans (mul_le_of_le_one_left hG0 (step_le_one k))
      · filter_upwards [hd] with y hy
        have h2 := tendsto_slope_step (hy.fun_pow 2)
        have e : ((2 : ℕ) : ℝ) * φ 0 y ^ (2 - 1) * φ' y = 2 * (φ 0 y * φ' y) := by
          norm_num; ring
        rw [e] at h2
        exact h2
    simp_rw [hF] at hlim
    have := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [integral_const_mul] at this
    linarith
  -- expansion of the square
  have hconv : ∀ (f : Y → ℝ), MemLp f 2 κ →
      ∫⁻ y, ‖f y‖ₑ ^ 2 ∂κ = ENNReal.ofReal (∫ y, f y ^ 2 ∂κ) := by
    intro f hf
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (Eventually.of_forall fun y => sq_nonneg _)]
    refine lintegral_congr fun y => ?_
    rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]
  have hsum : MemLp (fun y => A * φ 0 y + B * φ' y) 2 κ := (h0.const_mul A).add (h1.const_mul B)
  have hAB : ∀ a : ℝ, ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := fun a => by
    rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]
  rw [hconv _ hsum, hconv _ h0, hconv _ h1, hAB, hAB, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))]
  congr 1
  have e2 : ∀ y, (A * φ 0 y + B * φ' y) ^ 2
      = (A ^ 2 * φ 0 y ^ 2 + B ^ 2 * φ' y ^ 2) + 2 * A * B * (φ 0 y * φ' y) := fun y => by ring
  simp_rw [e2]
  have j0 : Integrable (fun y => A ^ 2 * φ 0 y ^ 2) κ := i0.const_mul _
  have j1 : Integrable (fun y => B ^ 2 * φ' y ^ 2) κ := h1.integrable_sq.const_mul _
  have j2 : Integrable (fun y => A ^ 2 * φ 0 y ^ 2 + B ^ 2 * φ' y ^ 2) κ := j0.add j1
  rw [integral_add j2 (i1.const_mul _), integral_add j0 j1, integral_const_mul,
    integral_const_mul, integral_const_mul, horth, mul_zero, add_zero]

end GCOT
