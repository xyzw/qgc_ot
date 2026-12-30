import GCOT.SwapVariation
import GCOT.SwapGradient
import GCOT.SwapPotential

/-!
# Theorem C.1. Euler–Lagrange equations without a potential

The auxiliary variables of the two components carry the ensemble weights.
For discrete spectral data take ψ(j,X) = √μⱼ Ψⱼ(X) and counting measure.
At d = 3 and q = 1 the integral is the weighted sum in (eq:exc_swaps).
For q > 1 the exchange acts on both position and spin.
-/

open MeasureTheory
open scoped ENNReal

namespace GCOT

open Swap

variable {d q n m : ℕ} [NeZero d] [NeZero q] {s : Stat} {Γ : GC d q s}
    {ħ : ℝ} {w : X d → ℝ≥0∞}

/-- Theorem C.1 (`lem:exc_swaps`) for a marked pair of particles in arbitrary
sectors of a minimizer. The test is symmetric in the remaining labels of
each sector and odd under the marked exchange. The gradient term includes
every spatial coordinate of both sectors. No division by sector traces is needed. -/
theorem GC.IsMinimizer.exc_swaps (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w Γ.dens Γ.dens ≠ ∞)
    (i : Fin n × Fin m) {α : (Fin n ⊕ Fin m → X d) → ℝ} (hα : BL α)
    (hs : ∀ (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)),
      π i.1 = i.1 → τ i.2 = i.2 → ∀ x, α (x ∘ Equiv.Perm.sumCongr π τ) = α x)
    (ho : ∀ x, α (x ∘ exchange i) = -α x) :
    let μ := (Γ n).μ.prod (Γ m).μ
    let u := tens (Γ n).ψ (Γ m).ψ
    let u' := fun z : ((Γ n).Ω × (Γ m).Ω) × (Fin n ⊕ Fin m → Pt d q) =>
      u (z.1, z.2 ∘ exchange i)
    let F := fun z => potential w i α u z + ħ^2 * Swap.current μ α u u' z
    Integrable F (μ.prod (confMeas d q (Fin n ⊕ Fin m))) ∧
      (∫ z, F z ∂μ.prod (confMeas d q (Fin n ⊕ Fin m))) = 0 := by
  intro μ u u' F
  have ha := tagged_bl i hα
  have odd := tagged_odd i ho
  have he := tagged_equivariant i hs
  have hz := tagged_stationary h hħ hw hwe hD ha he odd i
  have hf : Measurable u := measurable_tens (Γ n).meas (Γ m).meas
  have hm := tens_mass_ne_top (Γ n) (Γ m)
  have hk := tens_kin_ne_top h hħ n m
  have hp := tagged_potential μ hw hwe ha odd hf (tens_pair_ne_top h hw hwe hD n m) i
  have hg := tagged_kinetic μ ha odd hf hm hk i
  have hint := current_integrable μ ha hf hm hk i
  unfold pairing at hz
  rw [hp.2] at hz
  rw [tagged_self] at hz hp hg hint
  refine ⟨hp.1.add (hint.const_mul (ħ^2)), ?_⟩
  unfold F u'
  rw [integral_add hp.1 (hint.const_mul (ħ^2)), integral_const_mul, ← hg]
  linarith only [hz]

end GCOT
