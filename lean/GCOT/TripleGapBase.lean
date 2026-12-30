import GCOT.SwapEnergy
import GCOT.Exclusion

/-!
# The centered derivative on one particle

The local form G is the sum of the squared centered derivatives in the
three spatial directions of a single tagged particle.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace GCOT.Triple

variable {P ι : Type} [MeasurableSpace P] [Fintype ι] [DecidableEq ι]
    (μ : Measure P) [SFinite μ] (r : X 3 → ℝ)

/-- The derivative with the logarithmic derivative of r removed. -/
def centered (u : P × (ι → Pt 3 1) → ℂ) (i : ι) (c : Fin 3) (z : P × (ι → Pt 3 1)) : ℂ :=
  (Swap.shift μ 1 i c).deriv u z -
    ((trFlow 3 (coord c)).deriv r (z.2 i).1 / r (z.2 i).1) • u z

/-- Local weighted Dirichlet form in coordinate i. -/
def G (B : Set (X 3)) (u : P × (ι → Pt 3 1) → ℂ) (i : ι) : ℝ≥0∞ :=
  ∑ c : Fin 3, ∫⁻ z, B.indicator (1 : X 3 → ℝ≥0∞) (z.2 i).1 *
    ‖centered μ r u i c z‖ₑ ^ 2 ∂μ.prod (confMeas 3 1 ι)

lemma measurable_centered {r : X 3 → ℝ} {u : P × (ι → Pt 3 1) → ℂ}
    (hr : Measurable r) (hu : Measurable u) (i : ι) (c : Fin 3) :
    Measurable (centered μ r u i c) := by
  have hi : Measurable fun z : P × (ι → Pt 3 1) => (z.2 i).1 :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  exact (Flow.measurable_deriv (τ := Swap.shift μ 1 i c) u).sub
    ((((trFlow 3 (coord c)).measurable_deriv r).div hr).comp hi |>.smul hu)

/-- Swap a fresh position with particle i, holding all other variables fixed. -/
def resample (i : ι) (p : (P × (ι → Pt 3 1)) × X 3) : (P × (ι → Pt 3 1)) × X 3 :=
  ((p.1.1, Function.update p.1.2 i (p.2, 0)), (p.1.2 i).1)

end GCOT.Triple
end
