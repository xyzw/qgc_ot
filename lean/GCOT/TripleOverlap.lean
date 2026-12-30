import GCOT.TripleGapBase

/-!
# The two-sector overlap for three distinguished particles
-/

open scoped ComplexConjugate

namespace GCOT.Triple

/-- Overlap in the two coordinates z and x, with the second sector
evaluated at the shared position x. -/
noncomputable def overlap {A D : Type} (f : A → X 3 → X 3 → ℂ) (g : D → X 3 → ℂ)
    (p : A × D) (v : X 3 × X 3) : ℂ :=
  f p.1 v.1 v.2 * conj (g p.2 v.2)

end GCOT.Triple
