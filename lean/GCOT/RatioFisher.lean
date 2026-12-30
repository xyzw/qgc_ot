import GCOT.Ratio
import GCOT.Truncation

/-!
# Truncated Fisher information for a pair of occupied waves

The ratio formula on the symmetric interval `(-R,R)` makes the truncated
information linear and the corresponding stability gain zero. Recall that
`truncFisher` denotes one quarter of the manuscript's information.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace GCOT

private lemma cutDensity_interval (R u v du dv : ℝ) :
    cutDensity R u v du dv = Ratio.interval (-R) R ⟨u,v⟩ ⟨du,dv⟩ := by
  change (if |v| < R * |u| then (u * dv - v * du) ^ 2 / u ^ 2 else 0) =
    if u ≠ 0 ∧ -R < v/u ∧ v/u < R then (dv - (v/u) * du)^2 else 0
  by_cases hu : u = 0
  · simp [hu, not_lt.mpr (abs_nonneg v)]
  simp only [← div_lt_iff₀ (abs_pos.mpr hu), ← abs_div, abs_lt]
  simp only [hu, ne_eq, not_false_eq_true, true_and]
  split
  · field_simp
  · rfl

private lemma cutInfo_mass {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {τ : Flow Z ν} {u v : Z → ℝ} (hu : τ.Reg u) (hv : τ.Reg v) (R : ℝ) :
    (τ.cutInfo R v u).toReal = Ratio.mass τ (Flow.cpl u v) (-R) R := by
  rw [Ratio.mass, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun _ => Ratio.interval_nonneg ..))
    (Ratio.interval_integrable (hu.cpl hv) (-R) R).aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hu.deriv_cpl hv] with z hz
  rw [hz,cutDensity_interval]
  rfl

variable {d q n : ℕ} {s : Stat} {u v : (Fin n → Pt d q) → ℝ}

lemma truncFisher_ratioMass (hu : ConfReg u) (hv : ConfReg v) (R : ℝ) :
    (truncFisher R v u).toReal = ratioMass u v (-R) R := by
  rw [Ratio.mass_eq hu hv,truncFisher,ENNReal.toReal_sum (fun i _ =>
    ENNReal.sum_ne_top.mpr fun c _ => (hu i c).cutInfo_fin (hv i c) R)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_sum (fun c _ => (hu i c).cutInfo_fin (hv i c) R)]
  exact Finset.sum_congr rfl fun c _ => cutInfo_mass (hu i c) (hv i c) R

/-- `thm:fer_nodes` (i), including the normalization of `eq:fer_truncated`
and the cancellation in the numerator of `eq:fer_stability`. -/
theorem nodes_truncFisher {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w)
    {Γ Γ' : GC d q s} (h : Γ.IsMinimizer ħ w) (h' : Γ'.IsMinimizer ħ w)
    (hρ : Γ'.dens = Γ.dens) (hu : RealWave s u) (hv : RealWave s v) {ε : ℝ≥0} (hε : ε ≠ 0)
    (hA : (Γ n).HasPart ε hu.comp) (hA' : (Γ' n).HasPart ε hv.comp) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ a b : ℝ, a < b → ratioMass u v a b = c * (b-a)) ∧
      ∀ R : ℝ, 0 < R → 4 * (truncFisher R v u).toReal = 8*c*R ∧
        fisherGain (truncFisher R v u) (truncFisher (2*R) v u) = 0 := by
  obtain ⟨gu,gv,c,hc,hr⟩ := nodes_ratio hħ hw h h' hρ hu hv hε hA hA'
  refine ⟨c,hc,hr,fun R hR => ?_⟩
  have eq (S : ℝ) (hS : 0 < S) : (truncFisher S v u).toReal = 2*c*S := by
    rw [truncFisher_ratioMass gu gv, hr _ _ (by linarith)]
    ring
  constructor
  · rw [eq R hR]; ring
  · rw [fisherGain, eq R hR, eq (2*R) (by positivity),
      show 2 * (2*c*R) - 2*c*(2*R) = 0 by ring]
    simp

/-- In the constant-sign case the ratio formula gives zero mass on every
interval: it suffices to test a single interval of negative ratios. -/
lemma ratio_constant_eq_zero {c : ℝ}
    (hr : ∀ a b : ℝ, a < b → ratioMass u v a b = c * (b-a))
    (hp : ∀ᵐ z ∂confMeas d q (Fin n), 0 ≤ u z * v z) : c = 0 := by
  have hzero : ratioMass u v (-1) 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      integral_eq_zero_of_ae ?_
    filter_upwards [hp] with z hz
    by_cases hu : u z = 0
    · simp [hu]
    have h : 0 ≤ v z / u z := by
      rw [← mul_div_mul_right (v z) (u z) hu]
      · exact div_nonneg (by rwa [mul_comm]) (mul_self_nonneg _)
    simp [not_lt.mpr h]
  simpa [hr _ _ (by norm_num : (-1 : ℝ) < 0)] using hzero

end GCOT
