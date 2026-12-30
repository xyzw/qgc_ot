import GCOT.SwapForm

/-!
# The real kinetic bilinear form for the swap variation
-/

open MeasureTheory

noncomputable section
namespace GCOT.Swap

variable {ι P : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace P]
    (μ : Measure P) [SFinite μ] {d q : ℕ}

/-- Translation of the particle labelled i in the coordinate direction c. -/
abbrev shift (q : ℕ) (i : ι) (c : Fin d) := (partFlow d q ι i (coord c)).prodRight μ

/-- Real part of the integrated gradient pairing. -/
def kinCross (f g : P × (ι → Pt d q) → ℂ) : ℝ :=
  ∑ i, ∑ c : Fin d, ∫ z, inner ℝ ((shift μ q i c).deriv f z)
    ((shift μ q i c).deriv g z) ∂μ.prod (confMeas d q ι)

end GCOT.Swap
end
