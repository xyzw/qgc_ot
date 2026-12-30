import GCOT.LinearEstimates
import GCOT.TripleNormalizedBase

/-!
# The kernel of a variation with three marked particles

The arguments are the third particle z and the two exchanged positions x,y.
-/

noncomputable section
namespace GCOT.Triple

def joint {s : Stat} (Γ : GC 3 1 s) {n m : ℕ}
    (i : Fin (n+2)) (k : Fin (n+1)) (j : Fin (m+1)) (p : A Γ n × D Γ m)
    (z x y : X 3) : Fin (n+2) ⊕ Fin (m+1) → Pt 3 1 :=
  Sum.elim (insert2 Γ i k (p.1,z,x)).2 (ins j (p.2,y)).2

def kernel (ψ χ : X 3 → ℝ) (δ : X 3 → X 3 → X 3 → ℝ)
    (v : X 3 × X 3 × X 3) : ℝ :=
  (ψ v.2.1 * χ v.2.2 - χ v.2.1 * ψ v.2.2) * ψ v.1 * δ v.1 v.2.1 v.2.2

end GCOT.Triple
end
