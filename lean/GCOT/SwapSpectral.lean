import GCOT.SwapIdentity
import GCOT.Slice
import GCOT.SwapSeries

/-!
# The double series in Theorem C.1

In a discrete ensemble the singleton masses are the spectral weights.
Slicing the weak derivatives gives precisely the derivatives of each
individual product wave function and its exchange.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace GCOT

variable {d q n m : ℕ} {s : Stat} {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞}

namespace Swap

/-- The real integrand of (eq:exc_swaps) for one product wave function u. -/
def integrand (ħ : ℝ) (w : X d → ℝ≥0∞) (i : Fin n × Fin m)
    (α : (Fin n ⊕ Fin m → X d) → ℝ) (u : (Fin n ⊕ Fin m → Pt d q) → ℂ)
    (z : Fin n ⊕ Fin m → Pt d q) : ℝ :=
  let v := fun x => u (x ∘ exchange i)
  α (pos z) * inner ℝ (v z) (u z) * delta w i z +
    ħ^2 * ∑ j, ∑ c : Fin d, lineDeriv ℝ α (pos z) (dirP j c) *
      (inner ℝ (v z) ((partFlow d q _ j (coord c)).deriv u z) -
       inner ℝ (u z) ((partFlow d q _ j (coord c)).deriv v z))

variable {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ]

private lemma deriv_slice {ι : Type} [Fintype ι] [DecidableEq ι]
    {u : P × (ι → Pt d q) → ℂ} (hu : Regular μ u) :
    ∀ᵐ p ∂μ, ∀ᵐ z ∂confMeas d q ι, ∀ j c, (shift μ q j c).deriv u (p,z) =
      (partFlow d q ι j (coord c)).deriv (fun x => u (p,x)) z := by
  filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 fun c => (hu.reg j c).slice μ] with p hp
  exact ae_all_iff.2 fun j => ae_all_iff.2 fun c => (hp j c).2

lemma integrand_slice (ħ : ℝ) (w : X d → ℝ≥0∞) (i : Fin n × Fin m)
    (α : (Fin n ⊕ Fin m → X d) → ℝ) {u : P × (Fin n ⊕ Fin m → Pt d q) → ℂ}
    (hu : Regular μ u) :
    ∀ᵐ p ∂μ, ∀ᵐ z ∂confMeas d q (Fin n ⊕ Fin m),
      potential w i α u (p,z) + ħ^2 * current μ α u (fun x => u (x.1, x.2 ∘ exchange i)) (p,z)
        = integrand ħ w i α (fun x => u (p,x)) z := by
  filter_upwards [deriv_slice hu, deriv_slice (hu.perm (exchange i))] with p hp hp'
  filter_upwards [hp,hp'] with z hz hz'
  unfold current integrand
  simp only [hz, hz']
  rfl

end Swap

open Swap

/-- Theorem C.1 as a convergent double series. For spectral data use the
eigenvectors as the wave functions and the eigenvalues as singleton masses.
The identity holds for any discrete ensemble, without orthogonality. -/
theorem GC.IsMinimizer.exc_swaps_series [NeZero d] [NeZero q]
    [Countable (Γ n).Ω] [Countable (Γ m).Ω]
    [MeasurableSingletonClass (Γ n).Ω] [MeasurableSingletonClass (Γ m).Ω]
    (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w Γ.dens Γ.dens ≠ ∞)
    (i : Fin n × Fin m) {α : (Fin n ⊕ Fin m → X d) → ℝ} (hα : BL α)
    (hs : ∀ (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)),
      π i.1 = i.1 → τ i.2 = i.2 → ∀ x, α (x ∘ Equiv.Perm.sumCongr π τ) = α x)
    (ho : ∀ x, α (x ∘ exchange i) = -α x) :
    HasSum (fun p : (Γ n).Ω × (Γ m).Ω =>
      ((Γ n).μ {p.1}).toReal * ((Γ m).μ {p.2}).toReal *
        ∫ z, Swap.integrand ħ w i α (fun x => (Γ n).ψ (p.1, x ∘ Sum.inl) *
          (Γ m).ψ (p.2, x ∘ Sum.inr)) z ∂confMeas d q (Fin n ⊕ Fin m)) 0 := by
  obtain ⟨hf,hz⟩ := h.exc_swaps hħ hw hwe hD i hα hs ho
  have hu : Regular ((Γ n).μ.prod (Γ m).μ) (tens (Γ n).ψ (Γ m).ψ) :=
    ⟨measurable_tens (Γ n).meas (Γ m).meas, tens_mass_ne_top (Γ n) (Γ m),
      tens_kin_ne_top h hħ n m⟩
  exact series_zero (G := fun p => Swap.integrand ħ w i α
    (fun x => tens (Γ n).ψ (Γ m).ψ (p,x))) hf hz (integrand_slice ħ w i α hu)

end GCOT
end
