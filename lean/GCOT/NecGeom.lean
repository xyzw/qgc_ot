import GCOT.NecTube
import GCOT.NecInt

/-!
# Rotated and scaled tubes
-/

open MeasureTheory Filter Topology Set Laplacian InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d : ℕ}

/-- The similarity `x ↦ ℓ⁻¹ R x`. -/
noncomputable def sim (R : X d ≃ₗᵢ[ℝ] X d) (ℓ : ℝ) : X d →L[ℝ] X d := ℓ⁻¹ • (R.toContinuousLinearEquiv : X d →L[ℝ] X d)

lemma sim_apply (R : X d ≃ₗᵢ[ℝ] X d) (ℓ : ℝ) (x : X d) : sim R ℓ x = ℓ⁻¹ • R x := rfl

lemma norm_sim (R : X d ≃ₗᵢ[ℝ] X d) {ℓ : ℝ} (hℓ : 0 < ℓ) (x : X d) : ‖x‖ = ℓ * ‖sim R ℓ x‖ := by
  rw [sim_apply, norm_smul, R.norm_map, Real.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ hℓ.ne']

/-- The Laplacian after a similarity. -/
lemma laplacian_sim (R : X d ≃ₗᵢ[ℝ] X d) (ℓ : ℝ) {f : X d → ℝ} (hf : ContDiff ℝ 2 f) (x : X d) :
    Δ (fun y => f (sim R ℓ y)) x = (ℓ⁻¹) ^ 2 * Δ f (sim R ℓ x) := by
  set e : OrthonormalBasis (Fin d) ℝ (X d) := EuclideanSpace.basisFun (Fin d) ℝ with he
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e, laplacian_eq_iteratedFDeriv_orthonormalBasis _ (e.map R)]
  simp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := (sim R ℓ).iteratedFDeriv_comp_right hf x (i := 2) le_rfl
  have h2 : (fun y => f (sim R ℓ y)) = f ∘ sim R ℓ := rfl
  rw [h2, h1, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h3 : (fun j : Fin 2 => sim R ℓ (![e i, e i] j)) = fun j => (fun _ : Fin 2 => ℓ⁻¹) j • (![(e.map R) i, (e.map R) i] j) := by
    ext1 j
    fin_cases j <;> simp [sim_apply]
  rw [h3, ContinuousMultilinearMap.map_smul_univ]
  simp [sq]

/-- The change of variables. -/
lemma lintegral_sim (R : X d ≃ₗᵢ[ℝ] X d) {ℓ : ℝ} (hℓ : 0 < ℓ) {F : X d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (sim R ℓ x) * ENNReal.ofReal ((ℓ ^ d)⁻¹) = ∫⁻ u, F u := by
  have h1 : ∫⁻ x, F (sim R ℓ x) = ∫⁻ x, F (ℓ⁻¹ • x) := by
    have := (R.measurePreserving).lintegral_comp (f := fun x => F (ℓ⁻¹ • x)) (hF.comp (measurable_const_smul _))
    exact this
  have h2 : ∫⁻ x, F (ℓ⁻¹ • x) = ENNReal.ofReal (ℓ ^ d) * ∫⁻ u, F u := by
    rw [← lintegral_map (f := F) (g := fun x : X d => ℓ⁻¹ • x) hF (measurable_const_smul _), Measure.map_addHaar_smul _ (inv_ne_zero hℓ.ne'),
      lintegral_smul_measure, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, inv_pow, inv_inv, abs_of_pos (by positivity)]
  have hc : ENNReal.ofReal ((ℓ ^ d)⁻¹) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [lintegral_mul_const' _ _ hc, h1, h2, mul_right_comm, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-! ### Directions -/

section dirs

variable [NeZero d] (i1 : Fin d) (h01 : i1 ≠ 0)

/-- The unit vectors in a plane. -/
noncomputable def dirE (θ : ℝ) : X d := Real.cos θ • coord 0 + Real.sin θ • coord i1

include h01 in
lemma dirE_inner (θ θ' : ℝ) : ⟪dirE i1 θ, dirE i1 θ'⟫_ℝ = Real.cos (θ - θ') := by
  unfold dirE
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, Real.cos_sub]
  simp [h01, h01.symm]
  ring

include h01 in
lemma dirE_norm (θ : ℝ) : ‖dirE i1 θ‖ = 1 := by
  have h := dirE_inner i1 h01 θ θ
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (dirE i1 θ)]

include h01 in
/-- A rotation which maps a direction to the first axis. -/
lemma exists_rot (θ : ℝ) : ∃ R : X d ≃ₗᵢ[ℝ] X d, R (dirE i1 θ) = coord 0 := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := X d) (ι := Fin d) (by simp)
    (v := fun _ => dirE i1 θ) (s := {0}) ⟨fun _ => dirE_norm i1 h01 θ, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  refine ⟨b.equiv (EuclideanSpace.basisFun (Fin d) ℝ) (Equiv.refl _), ?_⟩
  rw [← hb 0 rfl]
  simp

include h01 in
/-- The distance between the points of two rays. -/
lemma ray_dist {θ θ' r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hθ : |θ - θ'| ≤ 1) :
    |r - s| * √(r * s) * |θ - θ'| ≤ ‖r • dirE i1 θ - s • dirE i1 θ'‖ ^ 2 ∧
    r * s * (θ - θ') ^ 2 / 4 ≤ ‖r • dirE i1 θ - s • dirE i1 θ'‖ ^ 2 := by
  have h1 : ‖r • dirE i1 θ - s • dirE i1 θ'‖ ^ 2 = (r - s) ^ 2 + 2 * (r * s) * (1 - Real.cos (θ - θ')) := by
    rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, dirE_inner i1 h01, norm_smul, norm_smul, dirE_norm i1 h01, dirE_norm i1 h01,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le]
    simp; ring
  have h2 : (θ - θ') ^ 2 / 8 ≤ 1 - Real.cos (θ - θ') := by
    have h3 := Real.cos_le_one_sub_mul_cos_sq (x := θ - θ') (hθ.trans (by linarith [Real.pi_gt_three]))
    have h4 : (1 : ℝ) / 8 ≤ 2 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [Real.pi_le_four, Real.pi_pos]
    nlinarith [sq_nonneg (θ - θ')]
  have hrs : 0 < r * s := mul_pos hr hs
  have h5 : r * s * (θ - θ') ^ 2 / 4 ≤ 2 * (r * s) * (1 - Real.cos (θ - θ')) := by nlinarith
  rw [h1]
  refine ⟨?_, by nlinarith [sq_nonneg (r - s)]⟩
  have h6 : √(r * s) ^ 2 = r * s := Real.sq_sqrt hrs.le
  have h7 : |r - s| ^ 2 = (r - s) ^ 2 := sq_abs _
  have h8 : |θ - θ'| ^ 2 = (θ - θ') ^ 2 := sq_abs _
  nlinarith [sq_nonneg (|r - s| - √(r * s) * |θ - θ'| / 2)]

end dirs

end GCOT
