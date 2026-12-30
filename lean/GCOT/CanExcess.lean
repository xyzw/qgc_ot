import GCOT.CanAverage
import GCOT.CanRepair

/-!
# Canonical upper bound on the excess (`prop:canonical_excess`)

Deleting the marked particle releases its full conditional kinetic energy.
Inserting a fresh particle with the same density costs the von Weizsäcker
part of this energy. Exchange with a third copy then returns every system
to its original particle number. The fermionic proof also averages over
the position of an auxiliary localization ball.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
set_option maxHeartbeats 1200000

namespace GCOT.CanEx
variable {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {C : Comp d q s N}

variable [NeZero q] {r R p : ℝ}

lemma excess_of_repair (hN : 2 ≤ N) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (h : C.IsCanonical ħ w) (hs : CanScale C r R p) (hħ : ħ ≠ 0)
    (hrp : Repair C ħ w (canB N s ħ w r R p)) {χ : X d → ℝ} (hχ : BL χ) :
    ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, ENNReal.ofReal (χ x ^ 2) * (GC.single N C).theta x)
        + (∫⁻ z, ENNReal.ofReal (χ z.1 ^ 2) * w (z.1 - z.2) ∂C.pair)
      ≤ ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * canBEx N s ħ w r R p +
        ENNReal.ofReal (ħ ^ 2) * ‖fderiv ℝ χ x‖ₑ ^ 2 ∂C.dens := by
  rw [← gradSq_dens hχ C.dens_ac, lintegral_add_right _
    ((measurable_gradSq hχ.continuous).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_mul_const _ ((hχ.continuous.measurable.pow_const 2).ennreal_ofReal), mul_comm _ (canBEx N s ħ w r R p)]
  change Bound C ħ w (canBEx N s ħ w r R p) χ
  have hB : canBEx N s ħ w r R p =
      base N ħ w r R p (canB N s ħ w r R p) + s.bC d * ENNReal.ofReal (ħ ^ 2 / r ^ 2) := by
    unfold canBEx base
    rw [add_right_comm]
  rw [hB]
  cases s with
  | boson =>
    simp only [Stat.bC, zero_mul, add_zero]
    exact local_bound (by omega) h hħ hw hwe hrp hs hχ (by simp)
  | fermion =>
    refine optimize C hχ fun f hf => ?_
    have hΦ := locFam_const hf hs.pos
    refine average hw hχ hΦ fun z => ?_
    refine local_bound (by omega) h hħ hw hwe hrp hs ((hΦ.bl_left z).mul hχ) fun _ x y hx hy => ?_
    exact hΦ.excl x y z (left_ne_zero_of_mul hx) (left_ne_zero_of_mul hy)

end GCOT.CanEx

namespace GCOT

lemma canBEx_ne_top {d N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {r R p : ℝ}
    (hM : supW w r ≠ ∞) : canBEx N s ħ w r R p ≠ ∞ := by
  have hb : canB N s ħ w r R p ≠ ∞ := canB_ne_top hM
  have hc : s.bC d ≠ ∞ := s.bC_ne_top
  unfold canBEx
  finiteness

/-- **Canonical upper bound on the excess** (`prop:canonical_excess`).
Here `GC.single N C` regards the normalized N-particle state as a state with one sector.
The variational hypothesis concerns only competitors in that same sector. -/
theorem canonical_excess {d q N : ℕ} [NeZero q] {s : Stat} {ħ r R p : ℝ}
    {w : X d → ℝ≥0∞} {C : Comp d q s N}
    (hN : 2 ≤ N) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (h : C.IsCanonical ħ w) (hs : CanScale C r R p)
    (hħ : ħ ≠ 0) {χ : X d → ℝ} (hχ : BL χ) :
    ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, ENNReal.ofReal (χ x ^ 2) * (GC.single N C).theta x)
        + (∫⁻ z, ENNReal.ofReal (χ z.1 ^ 2) * w (z.1 - z.2) ∂C.pair)
      ≤ ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * canBEx N s ħ w r R p +
        ENNReal.ofReal (ħ ^ 2) * ‖fderiv ℝ χ x‖ₑ ^ 2 ∂C.dens :=
  CanEx.excess_of_repair hN hw hwe h hs hħ
    (fun D E he hD hE _ hδ => can_repair hN hw hwe hs D E he hD hE hħ hδ) hχ

end GCOT
