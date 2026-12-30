import GCOT.CanSwapLoc

/-!
# The two-way exchange inequality at fixed particle number

Each of the two copies stays in the N-particle sector in every branch.
The two localizations for fermions have independent centers and each
contributes the Dirichlet constant of the ball.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option maxHeartbeats 800000

namespace GCOT

open CanSwap

variable {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {r : ℝ}

lemma CanSwap.fermion {C : Comp d q .fermion N} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (h : C.IsCanonical ħ w) (hr : 0 < r)
    {u : Fin N × Fin N → (Fin N ⊕ Fin N → X d) → ℝ} (hu : ∀ i, BL (u i))
    (he : SwapEquivar u) (hv : SwapSep r u) :
    Bound C.swapLaw ħ w u (2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r +
      2 * (4 * lam1 d) * ENNReal.ofReal (ħ ^ 2 / r ^ 2)) := by
  have key : ∀ χ : {χ : X d → ℝ // DirBall χ}, _ := fun χ =>
    fermion_family hw hwe h hu he hv (locFam_const χ.2 hr)
  set J := C.swapLaw with hJ
  set A := 2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r with hA
  set Y := ∑ i, ∫⁻ x, ENNReal.ofReal (u i x ^ 2) ∂J with hY
  have hYfin : Y ≠ ∞ := by
    refine ENNReal.sum_ne_top.2 fun i _ => ?_
    obtain ⟨M, hM⟩ := (hu i).2
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => ENNReal.ofReal (M ^ 2))
      fun x => ENNReal.ofReal_le_ofReal ?_)
    · rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  let D := 2 * 4 * ENNReal.ofReal (ħ ^ 2 / r ^ 2) * Y
  have hD : D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (by norm_num)) ENNReal.ofReal_ne_top) hYfin
  have hsplit : ∀ b : ℝ≥0∞, ∑ i, ∫⁻ x, ENNReal.ofReal (u i x ^ 2) *
      (A + 2 * (4 * b) * ENNReal.ofReal (ħ ^ 2 / r ^ 2)) ∂J =
      Y * A + D * b := by
    intro b
    have hum : ∀ i, Measurable fun x => ENNReal.ofReal (u i x ^ 2) :=
      fun i => ((hu i).continuous.measurable.pow_const 2).ennreal_ofReal
    simp_rw [lintegral_mul_const _ (hum _)]
    rw [← Finset.sum_mul, ← hY]
    unfold D; ring
  unfold Bound at key ⊢
  simp only [hsplit] at key ⊢
  have e1 : D * lam1 d = ⨅ χ : {χ : X d → ℝ // DirBall χ}, D * (∫⁻ v, gradSq χ.1 v) := by
    unfold lam1
    rcases eq_or_ne D 0 with h0 | h0
    · simp [h0]
    · rw [ENNReal.mul_iInf_of_ne h0 hD]
  rw [e1, ENNReal.add_iInf, ENNReal.iInf_add]
  exact le_iInf key

/-- **Canonical exchange bound for both statistics.** The outgoing marked particles
replace each other. Only their interactions with the remaining particles change. -/
theorem canonical_exchange (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {C : Comp d q s N} (h : C.IsCanonical ħ w) (hr : 0 < r)
    {u : Fin N × Fin N → (Fin N ⊕ Fin N → X d) → ℝ} (hu : ∀ i, BL (u i))
    (he : SwapEquivar u) (hv : SwapSep r u) :
    ∑ i, ∫⁻ z, ENNReal.ofReal (u i z ^ 2) * selfP w i.1 (z ∘ Sum.inl) ∂C.swapLaw ≤
      ∑ i, ∫⁻ z, ENNReal.ofReal (u i z ^ 2) *
        (2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r + 2 * s.bC d * ENNReal.ofReal (ħ ^ 2 / r ^ 2)) +
        ENNReal.ofReal (ħ ^ 2) * gradSqP (u i) z ∂C.swapLaw := by
  set B := 2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r + 2 * s.bC d * ENNReal.ofReal (ħ ^ 2 / r ^ 2)
    with hB
  have key : Bound C.swapLaw ħ w u B := by
    cases s with
    | boson =>
      simp only [hB, Stat.bC, mul_zero, zero_mul, add_zero]
      exact CanSwap.boson hw hwe h hu hv
    | fermion => exact CanSwap.fermion hw hwe h hr hu he hv
  refine key.trans (le_of_eq ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hum : Measurable fun x => ENNReal.ofReal (u i x ^ 2) * B :=
    (((hu i).continuous.measurable.pow_const 2).ennreal_ofReal).mul_const _
  rw [lintegral_add_left hum, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end GCOT
