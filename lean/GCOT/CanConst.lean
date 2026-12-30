import GCOT.DiagBound

/-! Constants in the fixed-particle estimates, at independent radii r and R. -/
open MeasureTheory
open scoped ENNReal NNReal

namespace GCOT

noncomputable def canB {d : ℕ} (N : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞)
    (r R p : ℝ) : ℝ≥0∞ :=
  2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r + 2 * s.bC d * ENNReal.ofReal (ħ ^ 2 / r ^ 2) +
   ENNReal.ofReal (ħ ^ 2) * ENNReal.ofReal (4 * p / ((1 - 2*p) * (R-r)^2))

noncomputable def canBEx {d : ℕ} (N : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞)
    (r R p : ℝ) : ℝ≥0∞ :=
  canB N s ħ w r R p + ((N - 1 : ℕ) : ℝ≥0∞) * supW w r +
  s.bC d * ENNReal.ofReal (ħ ^ 2 / r ^ 2) +
  ENNReal.ofReal (ħ ^ 2) * ENNReal.ofReal (2 * p / ((1-p) * (R-r)^2))

lemma canB_ne_top {d N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {r R p : ℝ}
    (hM : supW w r ≠ ∞) : canB N s ħ w r R p ≠ ∞ := by
  unfold canB
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)) hM,
     ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (s.bC_ne_top)) ENNReal.ofReal_ne_top⟩,
     ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

end GCOT
