import GCOT.PaperLocalization
import GCOT.DoublingSupport
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Variable scale localization in three dimensions

Use the radial profile `f r = sin (π r) / r` of the first Dirichlet eigenfunction on a ball of
radius `s = ℓ / (2 + L)`, where `L` is a Lipschitz constant of `ℓ`. The localization error is
`4 π² (1 + L)² / ℓ²`. The derivative in `x` contains the additional term
`(3/2 f + r f') D s`. Its `L²` norm is at most the one of `f'` by an integration by parts.
-/

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

noncomputable section

namespace GCOT

namespace BallProfile

/-- The radial factor of `D s`. -/
def t (r : ℝ) : ℝ := 3/2 * f r + r * deriv f r

/-- The bound on the differential at the scale one. -/
def hb (σ : ℝ) (r : ℝ) : ℝ := |deriv f r| + σ * |t r|

lemma cont_deriv : Continuous (deriv f) := smooth.continuous_deriv le_rfl

lemma cont_hb (σ : ℝ) : Continuous (hb σ) := by
  have hc := smooth.continuous
  have hd := cont_deriv
  unfold hb t
  fun_prop

lemma hb_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (r : ℝ) : 0 ≤ hb σ r := by unfold hb; positivity

lemma hb_integral {σ : ℝ} (hσ : 0 ≤ σ) :
    (∫ r in (0:ℝ)..1, r^2 * (hb σ r)^2) ≤ (1+σ)^2 * ∫ r in (0:ℝ)..1, r^2 * (deriv f r)^2 := by
  have hc := smooth.continuous
  have hd := cont_deriv
  have hh := cont_hb σ
  let G' := fun r => 9/2 * r^2 * (f r)^2 + 3 * r^3 * f r * deriv f r
  have hG (r : ℝ) : HasDerivAt (fun r => 3/2 * (r^3 * (f r)^2)) (G' r) r := by
    have hp := (hasDerivAt_pow 3 r).mul
      ((smooth.differentiable one_ne_zero r).hasDerivAt.pow 2)
    convert hp.const_mul (3/2) using 1
    simp only [G', Pi.pow_apply]
    norm_num
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun r _ => hG r) (Continuous.intervalIntegrable (by unfold G'; fun_prop) _ _)
  rw [f_one] at hi
  norm_num at hi
  have hm : (∫ r in (0:ℝ)..1, r^2 * (hb σ r)^2) ≤
      ∫ r in (0:ℝ)..1, ((1+σ)^2 * (r^2 * (deriv f r)^2) + (1+σ)*σ * G' r) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold G'; fun_prop) _ _) fun r hr => ?_
    have h1 : (hb σ r)^2 ≤ (1+σ) * ((deriv f r)^2 + σ * (t r)^2) := by
      have h0 := mul_nonneg hσ (sq_nonneg (|deriv f r| - |t r|))
      rw [hb, ← sq_abs (deriv f r), ← sq_abs (t r)]
      linear_combination h0
    have h2 : r^2 * (t r)^2 ≤ r^2 * (deriv f r)^2 + G' r := by
      have h3 : 0 ≤ r^2 * (deriv f r)^2 * (1-r^2) :=
        mul_nonneg (by positivity) (by nlinarith [hr.1,hr.2])
      have h4 : 0 ≤ r^2 * (f r)^2 := by positivity
      simp only [G', t]
      nlinarith
    calc r^2 * (hb σ r)^2 ≤ r^2 * ((1+σ) * ((deriv f r)^2 + σ * (t r)^2)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (1+σ) * (r^2 * (deriv f r)^2) + (1+σ)*σ * (r^2 * (t r)^2) := by ring
      _ ≤ (1+σ) * (r^2 * (deriv f r)^2) + (1+σ)*σ * (r^2 * (deriv f r)^2 + G' r) := by
          have : 0 ≤ (1+σ)*σ := by positivity
          gcongr
      _ = _ := by ring
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold G'; fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hi] at hm
  simpa using hm

lemma hb_quotient {σ : ℝ} (hσ : 0 ≤ σ) :
    A^2 * (∫ x, radial (hb σ) x) ≤ (1+σ)^2 * π^2 := by
  have h : (∫ x, radial (hb σ) x) ≤ (1+σ)^2 * ∫ x, radial (deriv f) x := by
    rw [radial_integral, radial_integral, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb_integral hσ) (by positivity)
  calc _ ≤ A^2 * ((1+σ)^2 * ∫ x, radial (deriv f) x) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = (1+σ)^2 * π^2 * (A^2 * ∫ x, radial f x) := by rw [quotient]; ring
    _ = _ := by rw [normalized, mul_one]

lemma measurable_radial {g : ℝ → ℝ} (hg : Continuous g) : Measurable (radial g) := by
  have he : radial g = (Metric.closedBall (0 : X 3) 1).indicator (fun x => (g ‖x‖)^2) := by
    ext x; simp [radial,indicator,Metric.mem_closedBall]
  rw [he]
  exact (show Continuous (fun x : X 3 => (g ‖x‖)^2) by fun_prop).measurable.indicator
    measurableSet_closedBall

lemma A_nonneg : 0 ≤ A := by unfold A; positivity

/-- The localization functions at the variable scale `s`. -/
def locBall (s : X 3 → ℝ) (x z : X 3) : ℝ := gS s x ^ 3 * χ ((s x)⁻¹ • (x - z))

variable {s : X 3 → ℝ} {x z : X 3}

lemma norm_scaled (hs : 0 < s x) : ‖(s x)⁻¹ • (x - z)‖ = ‖x-z‖ / s x := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, div_eq_inv_mul]

lemma locBall_eq (hs : 0 < s x) :
    locBall s x z = A * (gS s x ^ 3 * f (1 - tentR ‖x-z‖ (s x))) := by
  have h : min (‖x-z‖ / s x) 1 = 1 - tentR ‖x-z‖ (s x) := by
    unfold tentR
    rcases le_total (‖x-z‖ / s x) 1 with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  rw [locBall, χ, wave, norm_scaled hs, h]
  ring

lemma locBall_ne_zero (hs : 0 < s x) (h : locBall s x z ≠ 0) : dist x z < s x := by
  by_contra hcon
  refine h ?_
  rw [locBall, χ_ball.supp _ ?_, mul_zero]
  rw [norm_scaled hs, le_div_iff₀ hs, one_mul, ← dist_eq_norm]
  exact not_lt.1 hcon

lemma bl_locBall {m : ℝ} {K : ℝ≥0} (hm : 0 < m) (hms : ∀ x, m ≤ s x) (hL : LipschitzWith K s) :
    BL fun p : X 3 × X 3 => locBall s p.1 p.2 := by
  have hs : ∀ x, 0 < s x := fun x => hm.trans_le (hms x)
  obtain ⟨Kf,hKf⟩ := smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0:ℝ) 1) isCompact_Icc
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (smooth.continuous.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨KT,hKT⟩ := (bl_tentR hm hms hL).1
  have hI (p : X 3 × X 3) : 1 - tentR ‖p.1-p.2‖ (s p.1) ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [tentR_le_one (norm_nonneg (p.1-p.2)) (hs p.1)],
      by linarith [tentR_nonneg ‖p.1-p.2‖ (s p.1)]⟩
  have hF : BL fun p : X 3 × X 3 => f (1 - tentR ‖p.1-p.2‖ (s p.1)) := by
    refine ⟨⟨Kf * KT, LipschitzWith.of_dist_le_mul fun p q => ?_⟩, M, fun p => hM _ (hI p)⟩
    refine (hKf.dist_le_mul _ (hI p) _ (hI q)).trans ?_
    rw [dist_sub_left, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hKT.dist_le_mul p q) Kf.coe_nonneg
  have h := ((((bl_gS hm hms hL).comp LipschitzWith.prod_fst).pow 3).mul hF).const_mul A
  have he : (fun p : X 3 × X 3 => locBall s p.1 p.2) =
      fun p => A * (gS s p.1 ^ 3 * f (1 - tentR ‖p.1-p.2‖ (s p.1))) := by
    ext p; exact locBall_eq (hs p.1)
  rw [he]
  exact h

lemma norm_locBall (hs : ∀ x, 0 < s x) (x : X 3) : ∫⁻ z, ENNReal.ofReal (locBall s x z ^ 2) = 1 := by
  have hm : Measurable fun v => ENNReal.ofReal (χ v ^ 2) :=
    (χ_ball.bl.continuous.measurable.pow_const 2).ennreal_ofReal
  have e : ∀ z, ENNReal.ofReal (locBall s x z ^ 2) =
      ENNReal.ofReal ((gS s x ^ 3)^2) * ENNReal.ofReal (χ ((s x)⁻¹ • (x-z)) ^ 2) := by
    intro z; rw [locBall, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_rescale_sub (hs x) x hm,
    χ_ball.norm, mul_one, ← ENNReal.ofReal_mul (sq_nonneg _), gS_pow_sq hs, ENNReal.ofReal_one]

private lemma deriv_scale {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => (√y)⁻¹ ^ 3) (-(3/2) * ((√t)⁻¹ ^ 3) * t⁻¹) t := by
  have h := ((Real.hasDerivAt_sqrt ht.ne').inv (sqrt_pos.mpr ht).ne').pow 3
  convert h using 1
  simp only [Pi.inv_apply]
  have h₀ := (sqrt_pos.mpr ht).ne'
  norm_num
  field_simp
  nlinarith [sq_sqrt ht.le]

/-- The common factor of the differential. -/
def fac (s : X 3 → ℝ) (x : X 3) : ℝ := A * gS s x ^ 3 * (s x)⁻¹

private lemma deriv_bound {σ : ℝ≥0} (hs : 0 < s x) (hL : LipschitzWith σ s)
    (hd : DifferentiableAt ℝ s x) (hx : x ≠ z) (hz : ‖x-z‖ < s x) :
    DifferentiableAt ℝ (fun y => locBall s y z) x ∧
    ‖fderiv ℝ (fun y => locBall s y z) x‖ ≤ fac s x * hb σ (‖x-z‖ / s x) := by
  let r := fun y : X 3 => ‖y-z‖
  have hr : DifferentiableAt ℝ r x :=
    ((differentiableAt_id (𝕜 := ℝ)).sub_const z).norm ℝ (sub_ne_zero.mpr hx)
  have hq := hr.hasFDerivAt.fun_mul ((hasDerivAt_inv hs.ne').comp_hasFDerivAt x hd.hasFDerivAt)
  have hf := ((smooth.differentiable one_ne_zero (r x * (s x)⁻¹)).hasDerivAt).comp_hasFDerivAt x hq
  have h := (((deriv_scale hs).comp_hasFDerivAt x hd.hasFDerivAt).fun_mul hf).const_mul A
  have he : (fun y => locBall s y z) =ᶠ[𝓝 x]
      (fun y => A * ((√(s y))⁻¹ ^ 3 * f (r y * (s y)⁻¹))) := by
    filter_upwards [hr.continuousAt.eventually_lt hd.continuousAt hz,
      hd.continuousAt.eventually (lt_mem_nhds hs)] with y hy hp
    rw [locBall, χ, wave, norm_scaled hp, min_eq_left ((div_le_one hp).mpr hy.le), div_eq_mul_inv, gS]
    ring
  have hk := h.congr_of_eventuallyEq he
  refine ⟨hk.differentiableAt,?_⟩
  rw [hk.fderiv]
  have hA := A_nonneg
  have hD : 0 ≤ fac s x := by unfold fac gS; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD (hb_nonneg σ.coe_nonneg _))
  intro v
  have hdv : ‖fderiv ℝ s x v‖ ≤ σ * ‖v‖ :=
    ((fderiv ℝ s x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hL) (norm_nonneg _))
  have hrv : ‖fderiv ℝ r x v‖ ≤ ‖v‖ := by
    have hl : LipschitzWith 1 r := by
      refine LipschitzWith.of_dist_le_mul fun y w => ?_
      rw [NNReal.coe_one,one_mul,dist_eq_norm y w,Real.dist_eq]
      simpa [r] using abs_norm_sub_norm_le (y-z) (w-z)
    have := ((fderiv ℝ r x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hl) (norm_nonneg _))
    simpa using this
  set ρ := r x * (s x)⁻¹ with hρ
  have hρ' : ‖x-z‖ / s x = ρ := div_eq_mul_inv _ _
  rw [hρ']
  have key : ‖deriv f ρ * fderiv ℝ r x v - t ρ * fderiv ℝ s x v‖ ≤ hb σ ρ * ‖v‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs (deriv f ρ), Real.norm_eq_abs (t ρ), hb, add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left hrv (abs_nonneg _)) ?_
    calc _ ≤ |t ρ| * (σ * ‖v‖) := mul_le_mul_of_nonneg_left hdv (abs_nonneg _)
      _ = _ := by ring
  convert (show ‖fac s x * (deriv f ρ * fderiv ℝ r x v - t ρ * fderiv ℝ s x v)‖ ≤
      fac s x * hb σ ρ * ‖v‖ from by
    rw [norm_mul, Real.norm_eq_abs (fac s x), abs_of_nonneg hD, mul_assoc]
    exact mul_le_mul_of_nonneg_left key hD) using 1
  congr 1
  simp only [smul_apply,smul_eq_mul,Function.comp_apply,add_apply]
  unfold fac gS t
  rw [hρ]
  have h0 := hs.ne'
  field_simp
  ring

private lemma grad_eq {d : ℕ} {θ : X d → ℝ} {x : X d} (hx : DifferentiableAt ℝ θ x) :
    gradSq θ x = ‖fderiv ℝ θ x‖ₑ ^ 2 := by
  unfold gradSq
  set v := (InnerProductSpace.toDual ℝ (X d)).symm (fderiv ℝ θ x) with hv
  have h1 : ∀ c : Fin d, lineDeriv ℝ θ x (coord c) = inner ℝ (coord c) v := by
    intro c
    rw [hx.lineDeriv_eq_fderiv, real_inner_comm, hv, InnerProductSpace.toDual_symm_apply]
  have h2 := (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_norm_inner_right v
  have h3 : ‖v‖ = ‖fderiv ℝ θ x‖ := by rw [hv]; exact LinearIsometryEquiv.norm_map _ _
  simp_rw [h1, Flow.enorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← h3, ← h2]
  simp

private lemma grad_bound {σ : ℝ≥0} (hs : 0 < s x) (hL : LipschitzWith σ s)
    (hd : DifferentiableAt ℝ s x) :
    ∀ᵐ z, gradSq (fun y => locBall s y z) x ≤
      ENNReal.ofReal (fac s x ^ 2) * ENNReal.ofReal (radial (hb σ) ((s x)⁻¹ • (x-z))) := by
  have hb' : ∀ᵐ z, ‖x-z‖ ≠ s x := by
    rw [ae_iff]
    simpa [Metric.sphere,dist_comm x,← dist_eq_norm] using
      (volume : Measure (X 3)).addHaar_sphere x (s x)
  have ho : ∀ᵐ z, x ≠ z := by simp [ae_iff]
  filter_upwards [hb',ho] with z hb' ho
  rcases lt_or_gt_of_ne hb' with h|h
  · obtain ⟨h1,h2⟩ := deriv_bound hs hL hd ho h
    have hr : radial (hb σ) ((s x)⁻¹ • (x-z)) = (hb σ (‖x-z‖ / s x))^2 := by
      rw [radial, norm_scaled hs, indicator_of_mem (mem_Iic.mpr ((div_le_one hs).mpr h.le))]
    rw [grad_eq h1,Flow.enorm_sq_eq_ofReal, hr, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  · have he : (fun y => locBall s y z) =ᶠ[𝓝 x] (fun _ => 0) := by
      have hr : ContinuousAt (fun y => ‖y-z‖) x := by fun_prop
      filter_upwards [hd.continuousAt.eventually_lt hr h,
        hd.continuousAt.eventually (lt_mem_nhds hs)] with y hy hp
      by_contra hcon
      have := locBall_ne_zero hp hcon
      rw [dist_eq_norm] at this
      exact absurd hy (not_lt.2 this.le)
    have h₀ : DifferentiableAt ℝ (fun y => locBall s y z) x :=
      (differentiableAt_const (0:ℝ)).congr_of_eventuallyEq he
    rw [grad_eq h₀,he.fderiv_eq]
    simp [Flow.enorm_sq_eq_ofReal]

private lemma integral_bound {σ : ℝ≥0} (hs : ∀ x, 0 < s x) (x : X 3) :
    (∫⁻ z, ENNReal.ofReal (fac s x ^ 2) *
      ENNReal.ofReal (radial (hb σ) ((s x)⁻¹ • (x-z)))) ≤
      ENNReal.ofReal ((1+σ)^2 * π^2 * (1 / s x ^ 2)) := by
  have hm : Measurable fun v => ENNReal.ofReal (radial (hb σ) v) :=
    (measurable_radial (cont_hb σ)).ennreal_ofReal
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_rescale_sub (hs x) x hm,
    ← ofReal_integral_eq_lintegral_ofReal (radial_int (cont_hb σ))
      (Eventually.of_forall (radial_nonneg _)),
    ← ENNReal.ofReal_mul (pow_nonneg (hs x).le _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = (gS s x ^ 3)^2 * s x ^ 3 * (A^2 * ∫ v, radial (hb σ) v) * (1 / s x ^ 2) := by
        unfold fac; rw [one_div, ← inv_pow]; ring
    _ ≤ _ := by
        rw [gS_pow_sq hs, one_mul]
        exact mul_le_mul_of_nonneg_right (hb_quotient σ.coe_nonneg) (by positivity)

end BallProfile

open BallProfile in
/-- Localization functions at the scale `ℓ / (2 + L)`, for any Lipschitz constant `L` of `ℓ`. -/
theorem locFam_var_three {ℓ : X 3 → ℝ} {m : ℝ} {L : ℝ≥0} (hℓ : LipschitzWith L ℓ)
    (hm : 0 < m) (hmℓ : ∀ x, m ≤ ℓ x) :
    LocFam ℓ (ENNReal.ofReal (4*π^2*(1+L)^2)) (locBall fun x => ℓ x / (2+L)) := by
  have h2 : (0:ℝ) < 2+L := by positivity
  let s : X 3 → ℝ := fun x => ℓ x / (2+L)
  have hms : ∀ x, m / (2+L) ≤ s x := fun x => div_le_div_of_nonneg_right (hmℓ x) h2.le
  have hm2 : 0 < m / (2+L) := by positivity
  have hs : ∀ x, 0 < s x := fun x => hm2.trans_le (hms x)
  have hℓs (x) : ℓ x = (2+L) * s x := by unfold s; field_simp
  have hL : LipschitzWith (L / (2+L)) s := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := hℓ.dist_le_mul x y
    rw [Real.dist_eq] at h ⊢
    simp only [s,← sub_div,abs_div,abs_of_pos h2]
    rw [div_le_iff₀ h2]
    push_cast
    calc _ ≤ _ := h
      _ = _ := by field_simp
  have hd (x y : X 3) : |ℓ x - ℓ y| ≤ L * dist x y := by
    rw [← Real.dist_eq]; exact hℓ.dist_le_mul x y
  refine ⟨bl_locBall hm2 hms hL,fun x₀ => ⟨ℓ x₀ + L + 1,fun x z hx hxz => ?_⟩,norm_locBall hs,
    fun x y z hx hy => ?_,?_⟩
  · have h1 := locBall_ne_zero (hs x) hxz
    have h3 := (abs_le.1 (hd x x₀)).2
    have h4 : s x ≤ ℓ x := by rw [hℓs x]; nlinarith [hs x, L.coe_nonneg]
    have h5 : (L:ℝ) * dist x x₀ ≤ L := mul_le_of_le_one_right L.coe_nonneg hx
    calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle _ _ _
      _ ≤ ℓ x₀ + L + 1 := by rw [dist_comm z x]; change dist x z < s x at h1; linarith
  · have h1 : dist x z < s x := locBall_ne_zero (hs x) hx
    have h3 : dist y z < s y := locBall_ne_zero (hs y) hy
    have h4 := (abs_le.1 (hd x y)).1
    have h5 : dist x y ≤ dist x z + dist y z := dist_triangle_right _ _ _
    have h6 : (2+L) * dist x y < (2+L) * (s x + s y) :=
      mul_lt_mul_of_pos_left (by linarith) h2
    rw [mul_add, ← hℓs, ← hℓs] at h6
    nlinarith
  · filter_upwards [hL.ae_differentiableAt (μ := volume)] with x hx
    have hmz (c : Fin 3) : Measurable fun z =>
        ‖lineDeriv ℝ (fun x => locBall s x z) x (coord c)‖ₑ ^ 2 := by
      have h4 := (measurable_lineDeriv (𝕜 := ℝ) (v := ((coord c, 0) : X 3 × X 3))
        (bl_locBall hm2 hms hL).continuous).comp
        (measurable_const.prodMk measurable_id : Measurable fun z : X 3 => (x, z))
      simpa [lineDeriv,Function.comp_def] using (h4.eNorm.pow_const 2)
    rw [← lintegral_finsetSum _ (fun c _ => hmz c)]
    refine (lintegral_mono_ae (grad_bound (hs x) hL hx)).trans ((integral_bound hs x).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h0 := (hs x).ne'
    rw [hℓs x]
    push_cast
    field_simp
    ring

/-- Variable scale in `thm:transfer_fermions`, with the constant `4 π² (1 + L)²` for an arbitrary
Lipschitz constant `L` of `ℓ`. -/
theorem transferBound_fermion_three {q : ℕ} {ħ : ℝ} {w : X 3 → ℝ≥0∞}
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {Γ : GC 3 q .fermion} (h : Γ.IsMinimizer ħ w)
    {ℓ : X 3 → ℝ} {m : ℝ} {L : ℝ≥0} (hℓ : LipschitzWith L ℓ)
    (hm : 0 < m) (hmℓ : ∀ x, m ≤ ℓ x) :
    Γ.TransferBound ħ w ℓ (ENNReal.ofReal (4*π^2*(1+L)^2)) :=
  (locFam_var_three hℓ hm hmℓ).transferBound hw hwe h

/-- The support estimate of `thm:support_asymp_doubling` (ii). The length has the Lipschitz constant
`1/16`, for which `C_loc = 4π² (17/16)² ≤ 5π²`. -/
theorem support_asymp_doubling_fermion_three {q : ℕ} {ħ : ℝ} {w : X 3 → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC 3 q .fermion} (hΓ : Γ.IsMinimizer ħ w) {C R r R₀ Λ κ : ℝ}
    (h : LongRange w C R r R₀ Λ) (hκ1 : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ)
    (hfar : Γ.dens (Metric.ball 0 (R₀ / 2))ᶜ ≤ 2⁻¹) {n : ℕ} (hn : n ∈ Γ.supp) :
    (n : ℝ≥0∞) ≤ 1 + 2 * Γ.supB ħ w C r R₀ Λ (max κ (1 / 2)) (ENNReal.ofReal (5*π^2)) := by
  have h1 : max κ (1 / 2) < 1 := max_lt hκ1 (by norm_num)
  have hS := h.scale (Γ := Γ) hΓ.tot_eq (le_max_right κ (1 / 2)) h1
    (fun x => (hρ x).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) hfar
  have hC : ENNReal.ofReal (4*π^2*(1+((1/16 : ℝ≥0) : ℝ))^2) ≤ ENNReal.ofReal (5*π^2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    nlinarith [sq_nonneg π]
  refine (h.support_le hw hwe (le_max_right _ _) hS
    (transferBound_fermion_three hw hwe hΓ (LongRange.lip_ellV r R₀) h.r_pos
      (LongRange.le_ellV r R₀)) hn).trans ?_
  unfold GC.supB
  gcongr

end GCOT
