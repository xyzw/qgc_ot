import GCOT.LinearExcess

/-!
# Projection estimates in Steps 3 and 4 of `thm:exc_linear`

The Hilbert space can include all particle labels and remaining coordinates.
For complex wave functions we use the real inner product. A sesquilinear
form is bilinear over the reals, even when we retain its complex value.
-/

namespace GCOT.Linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sq_split {u v : E} (h : inner ℝ (u - v) v = 0) :
    ‖v‖ ^ 2 + ‖u - v‖ ^ 2 = ‖u‖ ^ 2 := by
  have he := norm_add_sq_real (u - v) v
  rw [sub_add_cancel, h] at he
  linarith

/-- The coordinate means `Px` and `Pz` are commuting orthogonal projections.
Their product splits the pair mass and its defect is bounded by the sum
of the two coordinate defects in `eq:exc_lin_F`. -/
theorem projection_bounds (Px Pz : E →L[ℝ] E)
    (hx : ∀ u v, inner ℝ (u - Px u) (Px v) = 0)
    (hz : ∀ u v, inner ℝ (u - Pz u) (Pz v) = 0)
    (hcomm : Function.Commute Px Pz) (F : E) :
    ‖Px (Pz F)‖ ^ 2 + ‖F - Px (Pz F)‖ ^ 2 = ‖F‖ ^ 2 ∧
    ‖F - Px (Pz F)‖ ^ 2 ≤ ‖F - Px F‖ ^ 2 + ‖F - Pz F‖ ^ 2 := by
  have hsplit : F - Px (Pz F) = F - Px F + Px (F - Pz F) := by
    rw [map_sub]
    abel
  constructor
  · apply norm_sq_split
    rw [hsplit, inner_add_left, hx, map_sub, hcomm F, hz, add_zero]
  · rw [hsplit, norm_add_sq_real, hx, mul_zero, add_zero]
    exact add_le_add_right (le_of_add_le_of_nonneg_left
      (norm_sq_split (hx (F - Pz F) (F - Pz F))).le (sq_nonneg _)) _

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma bilinear_difference_bound (B : E →ₗ[ℝ] E →ₗ[ℝ] V) {p : ℝ} (hp : 0 ≤ p)
    (hB : ∀ u v, ‖B u v‖ ≤ p * ‖u‖ * ‖v‖) {f f₀ : E}
    (hf : ‖f₀‖ ^ 2 + ‖f - f₀‖ ^ 2 = ‖f‖ ^ 2) (g g₀ : E) :
    ‖B f g - B f₀ g₀‖ ≤ p * (‖f - f₀‖ * ‖g‖ + ‖f‖ * ‖g - g₀‖) := by
  have hnorm : ‖f₀‖ ≤ ‖f‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (le_of_add_le_of_nonneg_left hf.le (sq_nonneg _))
  have he : B f g - B f₀ g₀ = B (f - f₀) g + B f₀ (g - g₀) := by
    rw [map_sub, LinearMap.sub_apply, map_sub]
    abel
  rw [he, mul_add, ← mul_assoc, ← mul_assoc]
  refine (norm_add_le _ _).trans ((add_le_add (hB _ _) (hB _ _)).trans ?_)
  gcongr

/-- The mean-zero estimate `eq:exc_lin_psi`. The form is integration
against ψ, which vanishes on two coordinate means by centering. -/
theorem bilinear_centered_bound (Px : E →L[ℝ] E)
    (hx : ∀ u v, inner ℝ (u - Px u) (Px v) = 0)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] V) {p : ℝ} (hp : 0 ≤ p)
    (hB : ∀ u v, ‖B u v‖ ≤ p * ‖u‖ * ‖v‖)
    (hzero : ∀ u v, B (Px u) (Px v) = 0) (f g : E) :
    ‖B f g‖ ≤ p * (‖f - Px f‖ * ‖g‖ + ‖f‖ * ‖g - Px g‖) := by
  simpa only [hzero, sub_zero] using
    bilinear_difference_bound B hp hB (norm_sq_split (hx f f)) g (Px g)

/-- Error of replacing both entries of the interaction form by their
orthogonal projections. In the application `K = 4 p² ω_ρ √ρ(B)`. -/
theorem bilinear_projection_bound (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ u v, |B u v| ≤ K * ‖u‖ * ‖v‖) {F F₀ : E}
    (hF : ‖F₀‖ ^ 2 + ‖F - F₀‖ ^ 2 = ‖F‖ ^ 2) :
    |B F F - B F₀ F₀| ≤ 2 * K * √(‖F‖ ^ 2 * ‖F - F₀‖ ^ 2) := by
  rw [← Real.norm_eq_abs, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  refine (bilinear_difference_bound B hK ?_ hF F F₀).trans_eq ?_
  · simpa only [Real.norm_eq_abs] using hB
  · ring

end GCOT.Linear
