import GCOT.LocFam

/-!
# Localization functions

We construct the localization functions used in `thm:transfer_fermions`:
* for a constant length `ℓ = r`, with the localization error `4 λ₁(B₁) / r²`, where `λ₁(B₁)` is the
  first Dirichlet eigenvalue of `-Δ` on the unit ball (defined by its variational principle);
* for a Lipschitz function `ℓ` with a Lipschitz constant at most `1/16`, with the localization error
  `C_d / ℓ²`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d : ℕ}

/-- Change of variables `v = s⁻¹ (x - z)`. -/
lemma lintegral_rescale_sub {s : ℝ} (hs : 0 < s) (x : X d) {F : X d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (s⁻¹ • (x - z)) = ENNReal.ofReal (s ^ d) * ∫⁻ v, F v := by
  have h1 : ∫⁻ z, F (s⁻¹ • (x - z)) = ∫⁻ z, F (s⁻¹ • z) :=
    lintegral_sub_left_eq_self (fun z => F (s⁻¹ • z)) x
  have hs' : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  have h2 := Measure.map_addHaar_smul (volume : Measure (X d)) hs'
  have h3 : ∫⁻ z, F (s⁻¹ • z) = ∫⁻ v, F v ∂(Measure.map (s⁻¹ • ·) (volume : Measure (X d))) := by
    rw [lintegral_map hF (measurable_const_smul _)]
  rw [h1, h3, h2, lintegral_smul_measure, finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
    abs_of_pos (by positivity), smul_eq_mul]

/-- Admissible functions for the first Dirichlet eigenvalue of the unit ball: Lipschitz functions
vanishing outside of the unit ball, normalized in `L²`. -/
structure DirBall (χ : X d → ℝ) : Prop where
  lip : ∃ L : ℝ≥0, LipschitzWith L χ
  supp : ∀ v, 1 ≤ ‖v‖ → χ v = 0
  norm : ∫⁻ v, ENNReal.ofReal (χ v ^ 2) = 1

lemma DirBall.bl {χ : X d → ℝ} (h : DirBall χ) : BL χ := by
  obtain ⟨L, hL⟩ := h.lip
  refine ⟨⟨L, hL⟩, L * 2 + |χ 0|, fun v => ?_⟩
  by_cases hv : 1 ≤ ‖v‖
  · rw [h.supp v hv]; simp; positivity
  · have h1 := hL.norm_sub_le v 0
    rw [sub_zero] at h1
    have h2 : |χ v| ≤ |χ v - χ 0| + |χ 0| := by
      have := abs_add_le (χ v - χ 0) (χ 0); simpa using this
    have h3 : (L : ℝ) * ‖v‖ ≤ L * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [not_le.1 hv]) L.coe_nonneg
    rw [Real.norm_eq_abs] at h1
    linarith

/-- The first Dirichlet eigenvalue `λ₁(B₁)` of `-Δ` on the unit ball, given by its variational
principle `inf ∫ |∇χ|²`. -/
noncomputable def lam1 (d : ℕ) : ℝ≥0∞ := ⨅ χ : {χ : X d → ℝ // DirBall χ}, ∫⁻ v, gradSq χ.1 v

/-- The localization functions at a constant scale `s = r/2`. -/
noncomputable def locC (χ : X d → ℝ) (s : ℝ) (x z : X d) : ℝ := (√(s ^ d))⁻¹ * χ (s⁻¹ • (x - z))

theorem locFam_const {χ : X d → ℝ} (h : DirBall χ) {r : ℝ} (hr : 0 < r) :
    LocFam (fun _ => r) (4 * ∫⁻ v, gradSq χ v) (locC χ (r / 2)) := by
  have hs : 0 < r / 2 := by positivity
  set s := r / 2 with hsd
  have hsn : 0 < s ^ d := by positivity
  have hne : ∀ x z, locC χ s x z ≠ 0 → dist x z < s := by
    intro x z hx
    by_contra hcon
    refine hx ?_
    unfold locC
    rw [h.supp _ ?_, mul_zero]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, ← dist_eq_norm, le_inv_mul_iff₀ hs, mul_one]
    exact not_lt.1 hcon
  have ha : ((√(s ^ d))⁻¹) ^ 2 * s ^ d = 1 := by
    rw [inv_pow, Real.sq_sqrt hsn.le, inv_mul_cancel₀ hsn.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hl : LipschitzWith (⟨s⁻¹, (inv_pos.2 hs).le⟩ * (1 + 1))
        (fun p : X d × X d => s⁻¹ • (p.1 - p.2)) := by
      have h1 : LipschitzWith (1 + 1) (fun p : X d × X d => p.1 - p.2) :=
        LipschitzWith.prod_fst.sub LipschitzWith.prod_snd
      have h2 : LipschitzWith ⟨s⁻¹, (inv_pos.2 hs).le⟩ (fun v : X d => s⁻¹ • v) := by
        refine LipschitzWith.of_dist_le_mul fun v v' => ?_
        rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.2 hs).le]; rfl
      exact h2.comp h1
    exact (h.bl.comp hl).const_mul _
  · intro x₀
    refine ⟨s + 1, fun x z hx hxz => ?_⟩
    have := hne x z hxz
    calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle _ _ _
      _ ≤ s + 1 := by rw [dist_comm z x]; linarith
  · intro x
    have hm : Measurable fun v => ENNReal.ofReal (χ v ^ 2) :=
      (h.bl.continuous.measurable.pow_const 2).ennreal_ofReal
    have e : ∀ z, ENNReal.ofReal (locC χ s x z ^ 2)
        = ENNReal.ofReal (((√(s ^ d))⁻¹) ^ 2) * ENNReal.ofReal (χ (s⁻¹ • (x - z)) ^ 2) := by
      intro z; unfold locC; rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_rescale_sub hs x hm, h.norm, mul_one,
      ← ENNReal.ofReal_mul (sq_nonneg _), ha, ENNReal.ofReal_one]
  · intro x y z hx hy
    calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
      _ < s + s := add_lt_add (hne x z hx) (by rw [dist_comm]; exact hne y z hy)
      _ = r := by rw [hsd]; ring
  · refine Eventually.of_forall fun x => le_of_eq ?_
    have e1 : ∀ (c : Fin d) z, lineDeriv ℝ (fun x => locC χ s x z) x (coord c)
        = ((√(s ^ d))⁻¹ * s⁻¹) * lineDeriv ℝ χ (s⁻¹ • (x - z)) (coord c) := by
      intro c z
      unfold lineDeriv locC
      have e2 : ∀ t : ℝ, s⁻¹ • (x + t • coord c - z) = s⁻¹ • (x - z) + (s⁻¹ * t) • coord c := by
        intro t; rw [add_sub_right_comm, smul_add, smul_smul]
      simp_rw [e2]
      rw [deriv_const_mul_field]
      have := deriv_comp_mul_left (s⁻¹) (fun t => χ (s⁻¹ • (x - z) + t • coord c)) 0
      rw [this]
      simp [mul_assoc]
    have hmc : ∀ c : Fin d, Measurable fun v => ‖lineDeriv ℝ χ v (coord c)‖ₑ ^ 2 := fun c =>
      (measurable_lineDeriv h.bl.continuous).eNorm.pow_const 2
    simp_rw [e1, eNorm_mul, mul_pow]
    have e3 : ∀ c : Fin d, ∫⁻ z, ‖(√(s ^ d))⁻¹‖ₑ ^ 2 * ‖s⁻¹‖ₑ ^ 2
        * ‖lineDeriv ℝ χ (s⁻¹ • (x - z)) (coord c)‖ₑ ^ 2
        = ENNReal.ofReal (4 / r ^ 2) * ∫⁻ v, ‖lineDeriv ℝ χ v (coord c)‖ₑ ^ 2 := by
      intro c
      rw [enorm_real_sq, enorm_real_sq, lintegral_const_mul' _ _ (by finiteness),
        lintegral_rescale_sub hs x (hmc c), ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [mul_right_comm, ha, one_mul, hsd]; field_simp; norm_num
    simp_rw [e3]
    rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun c _ => hmc c, mul_assoc,
      mul_comm (lintegral _ _) (ENNReal.ofReal _), ← mul_assoc]
    congr 1
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [h4, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring

end GCOT
