import Mathlib

/-!
# The profile along the tubes

The profile `h` is `r^{-1/8}` with smooth cut-offs at `r = a` and `r = 1`. The second function `g = h φ` has `1 ≤ φ ≤ 2` and satisfies
`g''/g ≤ h''/h + K - (a^{1/4}/8)/r`.
-/

open MeasureTheory Filter Topology Set

namespace GCOT

/-- The smooth step. -/
noncomputable def stp : ℝ → ℝ := Real.smoothTransition

lemma stp_contDiff {n : ℕ∞} : ContDiff ℝ n stp := Real.smoothTransition.contDiff
lemma stp_zero {x : ℝ} (h : x ≤ 0) : stp x = 0 := Real.smoothTransition.zero_of_nonpos h
lemma stp_one {x : ℝ} (h : 1 ≤ x) : stp x = 1 := Real.smoothTransition.one_of_one_le h
lemma stp_nonneg (x : ℝ) : 0 ≤ stp x := Real.smoothTransition.nonneg x
lemma stp_le_one (x : ℝ) : stp x ≤ 1 := Real.smoothTransition.le_one x
lemma stp_pos {x : ℝ} (h : 0 < x) : 0 < stp x := Real.smoothTransition.pos_of_pos h
lemma stp_mono : Monotone stp := Real.smoothTransition.monotone

attribute [irreducible] stp

lemma stp_hasDerivAt (x : ℝ) : HasDerivAt stp (deriv stp x) x :=
  ((stp_contDiff (n := 1)).differentiable (by norm_num) x).hasDerivAt

lemma stp_deriv_nonneg (x : ℝ) : 0 ≤ deriv stp x := stp_mono.deriv_nonneg

lemma stp_deriv_of_one_lt {x : ℝ} (hx : 1 < x) : deriv stp x = 0 := by
  have : stp =ᶠ[𝓝 x] fun _ => 1 := by filter_upwards [lt_mem_nhds hx] with y hy using stp_one hy.le
  rw [this.deriv_eq]; simp

lemma stp_deriv_of_neg {x : ℝ} (hx : x < 0) : deriv stp x = 0 := by
  have : stp =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [gt_mem_nhds hx] with y hy using stp_zero (le_of_lt hy)
  rw [this.deriv_eq]; simp

lemma exists_stp_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, deriv stp x ≤ K := by
  have hc : Continuous (deriv stp) := (stp_contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun x => ?_⟩
  by_cases h0 : x < 0
  · rw [stp_deriv_of_neg h0]; exact le_max_right _ _
  by_cases h1 : 1 < x
  · rw [stp_deriv_of_one_lt h1]; exact le_max_right _ _
  · exact ((le_abs_self _).trans (hK x ⟨not_lt.1 h0, not_lt.1 h1⟩)).trans (le_max_left _ _)

lemma contDiffAt_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 1 (deriv f) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

/-- The second derivative of a product. -/
lemma deriv2_mul {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv fun y => f y * g y) x = deriv (deriv f) x * g x + 2 * (deriv f x * deriv g x) + f x * deriv (deriv g) x := by
  have hf1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hg1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y := (hg.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have h1 : (deriv fun y => f y * g y) =ᶠ[𝓝 x] fun y => deriv f y * g y + f y * deriv g y := by
    filter_upwards [hf1, hg1] with y h1 h2 using deriv_fun_mul h1 h2
  have hf2 : DifferentiableAt ℝ (deriv f) x := (contDiffAt_deriv hf).differentiableAt (by norm_num)
  have hg2 : DifferentiableAt ℝ (deriv g) x := (contDiffAt_deriv hg).differentiableAt (by norm_num)
  rw [h1.deriv_eq, deriv_fun_add (hf2.fun_mul hg1.self_of_nhds) (hf1.self_of_nhds.fun_mul hg2), deriv_fun_mul hf2 hg1.self_of_nhds,
    deriv_fun_mul hf1.self_of_nhds hg2]
  ring

lemma mul_le_one_of_le_of_le' {x y : ℝ} (h1 : x ≤ 1) (h2 : 0 ≤ y) (h3 : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_mul_of_nonneg_right h1 h2).trans (by linarith)

/-! ### The profile -/

section profile

variable (a : ℝ)

/-- The profile. -/
noncomputable def prH (r : ℝ) : ℝ := r ^ (-1 / 8 : ℝ) * (stp ((r - a) / a) * stp (4 * (1 - r)))

/-- The derivative of the correction. -/
noncomputable def prP (r : ℝ) : ℝ := (r ^ (1 / 4 : ℝ) - a ^ (1 / 4 : ℝ)) * stp (3 - 4 * r)

/-- The correction. -/
noncomputable def prF (r : ℝ) : ℝ := 2 - ∫ u in a..r, prP a u

variable {a} (ha : 0 < a) (ha2 : a ≤ 1 / 16)

lemma continuous_prP : Continuous (prP a) := by
  unfold prP
  have h1 : Continuous fun r : ℝ => r ^ (1 / 4 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have h2 : Continuous stp := (stp_contDiff (n := 0)).continuous
  fun_prop

lemma hasDerivAt_prF (r : ℝ) : HasDerivAt (prF a) (-prP a r) r := by
  have := (intervalIntegral.integral_hasDerivAt_right (continuous_prP.intervalIntegrable a r)
    (continuous_prP.stronglyMeasurableAtFilter _ _) (continuous_prP (a := a)).continuousAt).const_sub 2
  exact this

lemma deriv_prF : deriv (prF a) = fun r => -prP a r := funext fun r => (hasDerivAt_prF r).deriv

lemma hasDerivAt_prP {r : ℝ} (hr : 0 < r) :
    HasDerivAt (prP a) ((1 / 4 : ℝ) * r ^ (-3 / 4 : ℝ) * stp (3 - 4 * r) + (r ^ (1 / 4 : ℝ) - a ^ (1 / 4 : ℝ)) * (deriv stp (3 - 4 * r) * (-4))) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ (1 / 4 : ℝ) - a ^ (1 / 4 : ℝ)) ((1 / 4 : ℝ) * r ^ (-3 / 4 : ℝ)) r := by
    have h0 := (Real.hasDerivAt_rpow_const (p := (1 / 4 : ℝ)) (Or.inl hr.ne')).sub_const (a ^ (1 / 4 : ℝ))
    rw [show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num] at h0
    exact h0
  have h2 : HasDerivAt (fun r : ℝ => 3 - 4 * r) (-4) r := by
    have := ((hasDerivAt_id r).const_mul (4 : ℝ)).const_sub 3
    simpa using this
  have h3 : HasDerivAt (fun r : ℝ => stp (3 - 4 * r)) (deriv stp (3 - 4 * r) * (-4)) r :=
    HasDerivAt.comp (h₂ := stp) r (stp_hasDerivAt (3 - 4 * r)) h2
  have h4 := h1.fun_mul h3
  unfold prP
  exact h4

lemma contDiffAt_prF {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ 2 (prF a) r := by
  have h1 : ContDiffAt ℝ 1 (prP a) r := by
    unfold prP
    refine ((contDiffAt_id.rpow_const_of_ne hr.ne').sub contDiffAt_const).mul ((stp_contDiff (n := 1)).contDiffAt.comp r ?_)
    fun_prop
  have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := by norm_num
  rw [h2, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun r => ContinuousLinearMap.toSpanSingleton ℝ (-prP a r), ⟨univ, univ_mem, fun x _ => (hasDerivAt_prF x).hasFDerivAt⟩, ?_⟩
  exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).contDiff.contDiffAt.comp r h1.neg

lemma contDiffAt_prH {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ 2 (prH a) r := by
  unfold prH
  refine (contDiffAt_id.rpow_const_of_ne hr.ne').mul (((stp_contDiff (n := 2)).contDiffAt.comp r ?_).mul ((stp_contDiff (n := 2)).contDiffAt.comp r ?_))
  · fun_prop
  · fun_prop

include ha in
lemma prH_zero {r : ℝ} (h : r ≤ a ∨ 1 ≤ r) : prH a r = 0 := by
  unfold prH
  rcases h with h | h
  · rw [show stp ((r - a) / a) = 0 from stp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)]; ring
  · rw [show stp (4 * (1 - r)) = 0 from stp_zero (by linarith)]; ring

include ha in
lemma prH_pos {r : ℝ} (h1 : a < r) (h2 : r < 1) : 0 < prH a r := by
  unfold prH
  have hr : 0 < r := ha.trans h1
  exact mul_pos (Real.rpow_pos_of_pos hr _) (mul_pos (stp_pos (div_pos (by linarith) ha))
    (stp_pos (by linarith)))

include ha in
lemma prH_nonneg (r : ℝ) : 0 ≤ prH a r := by
  by_cases h : r ≤ a ∨ 1 ≤ r
  · rw [prH_zero ha h]
  · push Not at h; exact (prH_pos ha h.1 h.2).le

include ha in
lemma prH_ne {r : ℝ} : prH a r ≠ 0 ↔ a < r ∧ r < 1 := by
  constructor
  · intro h; by_contra h2
    refine h (prH_zero ha ?_)
    by_contra h3; push Not at h3; exact h2 h3
  · rintro ⟨h1, h2⟩; exact (prH_pos ha h1 h2).ne'

lemma prH_sq_le (a : ℝ) {r : ℝ} (hr : 0 < r) : prH a r ^ 2 ≤ r ^ (-1 / 4 : ℝ) := by
  have h1 : 0 ≤ stp ((r - a) / a) * stp (4 * (1 - r)) := mul_nonneg (stp_nonneg _) (stp_nonneg _)
  have h2 : stp ((r - a) / a) * stp (4 * (1 - r)) ≤ 1 := mul_le_one_of_le_of_le' (stp_le_one _) (stp_nonneg _) (stp_le_one _)
  unfold prH
  rw [mul_pow, ← Real.rpow_natCast (r ^ (-1 / 8 : ℝ)), ← Real.rpow_mul hr.le]
  have h3 : (-1 / 8 : ℝ) * ((2 : ℕ) : ℝ) = -1 / 4 := by norm_num
  rw [h3]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) (pow_le_one₀ h1 h2)

include ha in
lemma prH_sq_eq {r : ℝ} (h1 : 2 * a ≤ r) (h2 : r ≤ 3 / 4) : prH a r ^ 2 = r ^ (-1 / 4 : ℝ) := by
  have hr : 0 < r := by linarith
  unfold prH
  rw [show stp ((r - a) / a) = 1 from stp_one (by rw [le_div_iff₀ ha]; linarith),
    show stp (4 * (1 - r)) = 1 from stp_one (by linarith), mul_one, mul_one,
    ← Real.rpow_natCast (r ^ (-1 / 8 : ℝ)), ← Real.rpow_mul hr.le]
  norm_num

/-- The second function. -/
noncomputable def prG (a r : ℝ) : ℝ := prH a r * prF a r

include ha in
lemma prP_nonneg {r : ℝ} (hr : a ≤ r) : 0 ≤ prP a r :=
  mul_nonneg (sub_nonneg.2 (Real.rpow_le_rpow ha.le hr (by norm_num))) (stp_nonneg _)

include ha in
lemma prP_le {r : ℝ} (hr : a ≤ r) (hr1 : r ≤ 1) : prP a r ≤ 1 := by
  have h0 : 0 ≤ r := ha.le.trans hr
  have h1 : r ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one h0 hr1 (by norm_num)
  have h2 : 0 ≤ a ^ (1 / 4 : ℝ) := Real.rpow_nonneg ha.le _
  exact mul_le_one_of_le_of_le' (by linarith) (stp_nonneg _) (stp_le_one _)

include ha in
lemma prF_mem {r : ℝ} (h1 : a ≤ r) (h2 : r ≤ 1) : 1 ≤ prF a r ∧ prF a r ≤ 2 := by
  have h3 : 0 ≤ ∫ u in a..r, prP a u := intervalIntegral.integral_nonneg h1 fun u hu => prP_nonneg ha hu.1
  have h4 : ∫ u in a..r, prP a u ≤ ∫ _ in a..r, (1 : ℝ) := intervalIntegral.integral_mono_on h1 (continuous_prP.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) fun u hu => prP_le ha hu.1 (hu.2.trans h2)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h4
  unfold prF
  constructor <;> linarith

include ha in
lemma contDiff_of_at {f : ℝ → ℝ} (h1 : ∀ r, 0 < r → ContDiffAt ℝ 2 f r) (h2 : ∀ r, r ≤ a → f r = 0) : ContDiff ℝ 2 f := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases lt_or_ge 0 r with h | h
  · exact h1 r h
  · have : f =ᶠ[𝓝 r] fun _ => 0 := by filter_upwards [gt_mem_nhds (h.trans_lt ha)] with y hy using h2 y (le_of_lt hy)
    exact contDiffAt_const.congr_of_eventuallyEq this

include ha in
lemma contDiff_prH : ContDiff ℝ 2 (prH a) := contDiff_of_at ha (fun _ => contDiffAt_prH) fun _ h => prH_zero ha (Or.inl h)

include ha in
lemma contDiff_prG : ContDiff ℝ 2 (prG a) := contDiff_of_at ha (fun _ h => (contDiffAt_prH h).mul (contDiffAt_prF h)) fun r h => by
  unfold prG; rw [prH_zero ha (Or.inl h), zero_mul]

/-- The derivative of the profile. -/
lemma hasDerivAt_prH {r : ℝ} (hr : 0 < r) :
    HasDerivAt (prH a) ((-1 / 8 : ℝ) * r ^ (-9 / 8 : ℝ) * (stp ((r - a) / a) * stp (4 * (1 - r))) + r ^ (-1 / 8 : ℝ) *
      (deriv stp ((r - a) / a) * (1 / a) * stp (4 * (1 - r)) + stp ((r - a) / a) * (deriv stp (4 * (1 - r)) * (-4)))) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ (-1 / 8 : ℝ)) ((-1 / 8 : ℝ) * r ^ (-9 / 8 : ℝ)) r := by
    have h0 := Real.hasDerivAt_rpow_const (p := (-1 / 8 : ℝ)) (Or.inl hr.ne')
    rw [show (-1 / 8 : ℝ) - 1 = -9 / 8 by norm_num] at h0
    exact h0
  have h2 : HasDerivAt (fun r : ℝ => (r - a) / a) (1 / a) r := ((hasDerivAt_id r).sub_const a).div_const a
  have h3 : HasDerivAt (fun r : ℝ => 4 * (1 - r)) (-4) r := by
    have := ((hasDerivAt_id r).const_sub (1 : ℝ)).const_mul 4
    simpa using this
  have h4 : HasDerivAt (fun r : ℝ => stp ((r - a) / a)) (deriv stp ((r - a) / a) * (1 / a)) r :=
    HasDerivAt.comp (h₂ := stp) r (stp_hasDerivAt ((r - a) / a)) h2
  have h5 : HasDerivAt (fun r : ℝ => stp (4 * (1 - r))) (deriv stp (4 * (1 - r)) * (-4)) r :=
    HasDerivAt.comp (h₂ := stp) r (stp_hasDerivAt (4 * (1 - r))) h3
  have h6 := h1.fun_mul (h4.fun_mul h5)
  unfold prH
  exact h6

include ha in
lemma prP_mul_deriv {r : ℝ} (h1 : a < r) : -(prP a r * prH a r / (8 * r)) ≤ prP a r * deriv (prH a) r := by
  have hr : 0 < r := ha.trans h1
  rw [(hasDerivAt_prH hr).deriv]
  have e1 : r ^ (-9 / 8 : ℝ) = r ^ (-1 / 8 : ℝ) / r := by
    rw [show (-9 / 8 : ℝ) = -1 / 8 - 1 by norm_num, Real.rpow_sub_one hr.ne']
  have e2 : prP a r * deriv stp (4 * (1 - r)) = 0 := by
    by_cases h : r < 3 / 4
    · rw [stp_deriv_of_one_lt (by linarith), mul_zero]
    · unfold prP; rw [stp_zero (x := 3 - 4 * r) (by linarith)]; ring
  have e3 : 0 ≤ prP a r * (r ^ (-1 / 8 : ℝ) * (deriv stp ((r - a) / a) * (1 / a) * stp (4 * (1 - r)))) :=
    mul_nonneg (prP_nonneg ha h1.le) (mul_nonneg (Real.rpow_nonneg hr.le _)
      (mul_nonneg (mul_nonneg (stp_deriv_nonneg _) (by positivity)) (stp_nonneg _)))
  have e4 : prP a r * ((-1 / 8 : ℝ) * r ^ (-9 / 8 : ℝ) * (stp ((r - a) / a) * stp (4 * (1 - r))) + r ^ (-1 / 8 : ℝ) *
      (deriv stp ((r - a) / a) * (1 / a) * stp (4 * (1 - r)) + stp ((r - a) / a) * (deriv stp (4 * (1 - r)) * (-4))))
      = -(prP a r * prH a r / (8 * r)) + prP a r * (r ^ (-1 / 8 : ℝ) * (deriv stp ((r - a) / a) * (1 / a) * stp (4 * (1 - r))))
        + (prP a r * deriv stp (4 * (1 - r))) * (r ^ (-1 / 8 : ℝ) * stp ((r - a) / a) * (-4)) := by
    unfold prH; rw [e1]; field_simp; ring
  rw [e4, e2]; linarith

include ha in
/-- **The differential inequality** for the two functions. -/
theorem prG_ineq (ha1 : a ≤ 1) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, deriv stp x ≤ K) {r : ℝ} (h1 : a < r) (h2 : r < 1) :
    deriv (deriv (prG a)) r / prG a r ≤ deriv (deriv (prH a)) r / prH a r + (4 * K + 1) - a ^ (1 / 4 : ℝ) / 8 / r := by
  have hr : 0 < r := ha.trans h1
  have hH := prH_pos ha h1 h2
  obtain ⟨hF1, hF2⟩ := prF_mem ha h1.le h2.le
  have hF0 : 0 < prF a r := by linarith
  have e1 : deriv (deriv (prG a)) r = deriv (deriv (prH a)) r * prF a r + 2 * (deriv (prH a) r * -prP a r) + prH a r * -deriv (prP a) r := by
    have := deriv2_mul (contDiffAt_prH (a := a) hr) (contDiffAt_prF (a := a) hr)
    rw [deriv_prF] at this
    rw [deriv.fun_neg'] at this
    exact this
  set q : ℝ := a ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg ha.le _
  have hq1 : q ≤ 1 := Real.rpow_le_one ha.le ha1 (by norm_num)
  have e2 : r ^ (-3 / 4 : ℝ) = r ^ (1 / 4 : ℝ) / r := by
    rw [show (-3 / 4 : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub_one hr.ne']
  have hP := (hasDerivAt_prP (a := a) hr).deriv
  set X : ℝ := -2 * (prP a r * deriv (prH a) r) / prH a r - deriv (prP a) r with hX
  have e3 : X ≤ -(q * stp (3 - 4 * r) / (4 * r)) + 4 * K := by
    have h3 := prP_mul_deriv ha h1
    have h4 : -2 * (prP a r * deriv (prH a) r) / prH a r ≤ prP a r / (4 * r) := by
      rw [div_le_iff₀ hH]
      have : prP a r / (4 * r) * prH a r = 2 * (prP a r * prH a r / (8 * r)) := by field_simp; ring
      rw [this]; linarith
    have h5 : (r ^ (1 / 4 : ℝ) - q) * deriv stp (3 - 4 * r) ≤ K := by
      have b1 : r ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hr.le h2.le (by norm_num)
      have b2 : 0 ≤ r ^ (1 / 4 : ℝ) - q := sub_nonneg.2 (Real.rpow_le_rpow ha.le h1.le (by norm_num))
      calc _ ≤ 1 * K := mul_le_mul (by linarith) (hK _) (stp_deriv_nonneg _) zero_le_one
        _ = K := one_mul K
    have h6 : prP a r / (4 * r) - (1 / 4 : ℝ) * (r ^ (1 / 4 : ℝ) / r) * stp (3 - 4 * r) = -(q * stp (3 - 4 * r) / (4 * r)) := by
      unfold prP; field_simp; ring
    rw [hX, hP, e2]
    linarith
  have e4 : deriv (deriv (prG a)) r / prG a r = deriv (deriv (prH a)) r / prH a r + X / prF a r := by
    rw [e1, hX]; unfold prG; field_simp; ring
  rw [e4]
  have e5 : X / prF a r ≤ 4 * K + 1 - q / 8 / r := by
    rw [div_le_iff₀ hF0]
    by_cases h : r ≤ 1 / 2
    · rw [stp_one (x := 3 - 4 * r) (by linarith), mul_one] at e3
      have h7 : 0 ≤ q / 8 / r := by positivity
      have h8 : q / (4 * r) = 2 * (q / 8 / r) := by field_simp; ring
      rw [h8] at e3
      nlinarith
    · have h7 : q / 8 / r ≤ 1 / 4 := by
        rw [div_le_iff₀ hr]; linarith
      have h8 : 0 ≤ q * stp (3 - 4 * r) / (4 * r) := div_nonneg (mul_nonneg hq0 (stp_nonneg _)) (by linarith)
      nlinarith
  linarith

end profile

end GCOT
