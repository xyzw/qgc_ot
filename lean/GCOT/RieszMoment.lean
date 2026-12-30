import GCOT.Riesz
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The Riesz moment following `thm:exc_linear`

The square of the Riesz potential is integrable on the unit ball for
`2s < 3`. A density bound on `B` then gives a uniform estimate for all
translations of the potential, using only the mass of `B` for the tail.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GCOT

variable {s : ℝ} {ρ : Measure (X 3)} {B : Set (X 3)} {C : ℝ≥0∞}

/-- The singularity at the origin is integrable after squaring if `2s < 3`. -/
lemma riesz_sq_unit_ball_ne_top (hs : s < 3 / 2) :
    (∫⁻ x in Metric.ball (0 : X 3) 1, riesz 3 s x ^ 2) ≠ ∞ := by
  let f : X 3 → ℝ := fun x => ‖x‖ ^ (-(2 * s))
  have hf : IntegrableOn f (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2 * s) ?_ ?_ ?_ ?_
    · simp [finrank_euclideanSpace]
    · simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
      linarith
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul]
    · exact (show Measurable f from by unfold f; fun_prop).aestronglyMeasurable
  have he : (∫⁻ x in Metric.ball (0 : X 3) 1, riesz 3 s x ^ 2) =
      ∫⁻ x in Metric.ball (0 : X 3) 1, ‖f x‖ₑ := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne _ (0 : X 3)] with x hx
    unfold riesz f
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show -s * 2 = -(2 * s) by ring,
      ← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx), ← ofReal_norm,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [he]
  exact hf.hasFiniteIntegral.ne

/-- Splitting at distance one gives an upper bound independent of the center. -/
theorem riesz_omegaSq_le (hs : 0 < s) (hB : ρ.restrict B ≤ C • volume) :
    (⨆ z : X 3, ∫⁻ x in B, riesz 3 s (x - z) ^ 2 ∂ρ) ≤
      C * (∫⁻ u in Metric.ball (0 : X 3) 1, riesz 3 s u ^ 2) + ρ B := by
  let g := (Metric.ball (0 : X 3) 1).indicator fun u => riesz 3 s u ^ 2
  have hbound (u : X 3) : riesz 3 s u ^ 2 ≤ g u + 1 := by
    unfold g
    by_cases hu : u ∈ Metric.ball (0 : X 3) 1
    · rw [indicator_of_mem hu]; exact le_self_add
    rw [indicator_of_notMem hu, zero_add]
    have hu' : 1 ≤ ‖u‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hu
    have he : 1 ≤ ‖u‖ₑ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hu'
    exact pow_le_one₀ zero_le (ENNReal.rpow_le_one_of_one_le_of_neg he (neg_neg_of_pos hs))
  refine iSup_le fun z => ?_
  calc
    _ ≤ ∫⁻ x in B, g (x - z) + 1 ∂ρ := lintegral_mono fun x => hbound (x - z)
    _ = (∫⁻ x in B, g (x - z) ∂ρ) + ρ B := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, one_mul, Measure.restrict_apply_univ]
    _ ≤ (∫⁻ x, g (x - z) ∂(C • volume)) + ρ B := add_le_add_left (lintegral_mono' hB le_rfl) _
    _ = _ := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_sub_right_eq_self g z]
      unfold g
      rw [lintegral_indicator measurableSet_ball]

/-- The quantity `ω_ρ²` for a Riesz interaction is finite for `0 < s < 3/2`
when the density is bounded on `B` and has finite mass. -/
theorem riesz_omegaSq_ne_top (hs : 0 < s) (hs' : s < 3 / 2) (hρ : ρ univ ≠ ∞)
    (hC : C ≠ ∞) (hB : ρ.restrict B ≤ C • volume) :
    (⨆ z : X 3, ∫⁻ x in B, riesz 3 s (x - z) ^ 2 ∂ρ) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hC (riesz_sq_unit_ball_ne_top hs'),
    ne_top_of_le_ne_top hρ (measure_mono (subset_univ B))⟩) (riesz_omegaSq_le hs hB)

end GCOT
