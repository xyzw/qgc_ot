import GCOT.DiagBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The three-dimensional localization constant

For the Dirichlet test in the unit ball use the radial profile
`sin (π r) / r`, continued at zero. Integrating the derivative of
`sin (π r) * (π cos (π r) - f r)` evaluates the Rayleigh quotient.
-/

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace GCOT

namespace BallProfile

def f (r : ℝ) : ℝ := π * sinc (π*r)

lemma smooth : ContDiff ℝ 1 f := by
  have hs : ContDiff ℝ 1 sinc := by
    rw [sinc_eq_dslope]
    exact contDiff_iff_contDiffAt.mpr fun x => (analyticAt_sin.dslope 0).contDiffAt
  exact contDiff_const.mul (hs.comp (contDiff_const.mul contDiff_id))

lemma f_one : f 1 = 0 := by simp [f,sinc_of_ne_zero pi_ne_zero]

lemma sin_eq (r : ℝ) : sin (π*r) = r * f r := by
  by_cases h : r = 0
  · simp [h]
  rw [f, sinc_of_ne_zero (mul_ne_zero pi_ne_zero h)]
  field_simp

lemma cos_eq (r : ℝ) : π * cos (π*r) = f r + r * deriv f r := by
  have hd := (smooth.differentiable one_ne_zero r).hasDerivAt
  have h := (((hasDerivAt_id' r).const_mul π).sin).unique
    (show HasDerivAt (fun x => sin (π*x)) _ r from
      ((hasDerivAt_id' r).mul hd).congr_of_eventuallyEq (Eventually.of_forall sin_eq))
  simpa [mul_comm, add_comm] using h

lemma radial_eq :
    (∫ r in (0:ℝ)..1, r^2 * (deriv f r)^2) = π^2 * ∫ r in (0:ℝ)..1, r^2 * (f r)^2 := by
  have hc := smooth.continuous
  have hd := smooth.continuous_deriv le_rfl
  let F := fun r => sin (π*r) * (π * cos (π*r) - f r)
  have hder (r : ℝ) : HasDerivAt F (r^2 * (deriv f r)^2 - π^2 * (r^2 * (f r)^2)) r := by
    have hp := (hasDerivAt_id' r).const_mul π
    have h := hp.sin.mul ((hp.cos.const_mul π).sub
      ((smooth.differentiable one_ne_zero r).hasDerivAt))
    convert h using 1
    simp only [Pi.sub_apply, mul_one, sin_eq, ← mul_assoc, mul_comm (cos _), cos_eq]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (show Continuous F from by unfold F; fun_prop).continuousOn
    (f' := fun r => r^2 * (deriv f r)^2 - π^2 * (r^2 * (f r)^2))
    (fun r _ => hder r) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at h
  apply sub_eq_zero.mp
  simpa [F] using h

def radial (g : ℝ → ℝ) (x : X 3) := (Iic (1:ℝ)).indicator (fun r => (g r)^2) ‖x‖

lemma radial_nonneg (g : ℝ → ℝ) (x : X 3) : 0 ≤ radial g x :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _

lemma radial_int {g : ℝ → ℝ} (hg : Continuous g) : Integrable (radial g) := by
  have he : radial g = (Metric.closedBall (0 : X 3) 1).indicator (fun x => (g ‖x‖)^2) := by
    ext x; simp [radial,indicator,Metric.mem_closedBall]
  rw [he,integrable_indicator_iff measurableSet_closedBall]
  exact (show Continuous (fun x : X 3 => (g ‖x‖)^2) by fun_prop).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)

lemma radial_integral (g : ℝ → ℝ) :
    ∫ x, radial g x = (3:ℝ) * (volume : Measure (X 3)).real (Metric.ball 0 1) *
      ∫ r in (0:ℝ)..1, r^2 * (g r)^2 := by
  rw [show radial g = (fun x : X 3 => (Iic (1:ℝ)).indicator (fun r => (g r)^2) ‖x‖) by rfl,
    integral_fun_norm_addHaar,finrank_euclideanSpace,Fintype.card_fin,
    nsmul_eq_mul,smul_eq_mul,← mul_assoc,intervalIntegral.integral_of_le zero_le_one]
  have e : (fun r : ℝ => r^(3-1) • (Iic (1:ℝ)).indicator (fun r => (g r)^2) r) =
      (Iic (1:ℝ)).indicator (fun r => r^2 * (g r)^2) := by
    ext r
    rw [indicator_mul_right,smul_eq_mul]
  rw [e,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic]
  norm_num

lemma quotient :
    (∫ x, radial (deriv f) x) = π^2 * ∫ x, radial f x := by
  rw [radial_integral,radial_integral,radial_eq]
  ring

def wave (x : X 3) := f (min ‖x‖ 1)

lemma lip : ∃ L, LipschitzWith L wave := by
  obtain ⟨L,hL⟩ := smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0:ℝ) 1) isCompact_Icc
  have h (x : X 3) : min ‖x‖ 1 ∈ Icc (0:ℝ) 1 := ⟨le_min (norm_nonneg _) zero_le_one,min_le_right _ _⟩
  refine ⟨L,fun x y => le_trans (hL (h x) (h y)) ?_⟩
  exact mul_le_mul_right (by simpa using (lipschitzWith_one_norm.min_const 1) x y) _

lemma outside {x : X 3} (hx : 1 ≤ ‖x‖) : wave x = 0 := by rw [wave,min_eq_right hx,f_one]

lemma wave_sq (x : X 3) : (wave x)^2 = radial f x := by
  by_cases h : ‖x‖ ≤ 1
  · simp [wave,radial,h]
  · simp [outside (not_le.mp h).le,radial,h]

lemma mass_pos : 0 < ∫ x, radial f x := by
  simp_rw [← wave_sq]
  apply (lip.choose_spec.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := (0 : X 3))
  · refine HasCompactSupport.intro (isCompact_closedBall (0:X 3) 1) fun x hx => ?_
    simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hx
    simp [outside hx.le]
  · exact fun x => sq_nonneg _
  · simp [wave,f,pi_ne_zero]

def A := (√(∫ x, radial f x))⁻¹

def χ (x : X 3) := A * wave x

lemma normalized : A^2 * (∫ x, radial f x) = 1 := by
  rw [A,inv_pow,sq_sqrt mass_pos.le,inv_mul_cancel₀ mass_pos.ne']

lemma χ_ball : DirBall χ where
  lip := by
    obtain ⟨L,hL⟩ := lip
    refine ⟨‖A‖₊ * L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [χ,χ,dist_eq_norm,← mul_sub,norm_mul,NNReal.coe_mul,coe_nnNorm,mul_assoc,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hL.dist_le_mul _ _) (norm_nonneg _)
  supp := fun x hx => by rw [χ, outside hx,mul_zero]
  norm := by
    simp only [χ,mul_pow,wave_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((radial_int smooth.continuous).const_mul (A^2))
      (Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _) (radial_nonneg f x))),
      integral_const_mul,normalized,ENNReal.ofReal_one]

lemma χ_grad : ∀ᵐ x : X 3, gradSq χ x = ENNReal.ofReal (A^2 * radial (deriv f) x) := by
  have hb : ∀ᵐ x : X 3, ‖x‖ ≠ 1 := by
    rw [ae_iff]
    simpa [Metric.sphere] using (volume : Measure (X 3)).addHaar_sphere (0:X 3) 1
  have ho : ∀ᵐ x : X 3, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hb,ho,gradSq_ae_eq χ_ball.lip.choose_spec] with x hx hx0 hgrad
  rw [hgrad,Flow.enorm_sq_eq_ofReal]
  rcases lt_or_gt_of_ne hx with h|h
  · have hn : DifferentiableAt ℝ (fun y : X 3 => ‖y‖) x :=
      (differentiableAt_id (𝕜 := ℝ)).norm ℝ hx0
    have hd := (((smooth.differentiable one_ne_zero ‖x‖).hasDerivAt).comp_hasFDerivAt
      x hn.hasFDerivAt).const_mul A
    have hc : χ =ᶠ[𝓝 x] (fun y => A * f ‖y‖) := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
      rw [χ,wave,min_eq_left (le_of_lt hy)]
    rw [(hd.congr_of_eventuallyEq hc).fderiv,norm_smul,norm_smul,norm_fderiv_norm hn]
    simp [radial,h.le,mul_pow]
  · have hc : χ =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact χ_ball.supp y (le_of_lt hy)
    rw [hc.fderiv_eq]
    simp [radial,not_le.mpr h]

lemma χ_energy : (∫⁻ x, gradSq χ x) = ENNReal.ofReal (π^2) := by
  rw [lintegral_congr_ae χ_grad,← ofReal_integral_eq_lintegral_ofReal
    ((radial_int (smooth.continuous_deriv le_rfl)).const_mul (A^2))
    (Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _) (radial_nonneg (deriv f) x))),
    integral_const_mul,quotient,mul_left_comm,normalized,mul_one]

end BallProfile

/-- The upper bound suffices for every use of the eigenvalue in a localization error. -/
theorem lam1_three_le : lam1 3 ≤ ENNReal.ofReal (π^2) := by
  rw [← BallProfile.χ_energy]
  exact iInf_le (fun χ : {χ : X 3 → ℝ // DirBall χ} => ∫⁻ x, gradSq χ.1 x)
    ⟨_,BallProfile.χ_ball⟩

theorem bC_three_le : Stat.bC .fermion 3 ≤ 4 * ENNReal.ofReal (π^2) :=
  mul_le_mul_right lam1_three_le _

/-- Constant scale in `thm:transfer_fermions`, with the explicit 3D constant. -/
theorem transferBound_fermion_const_three {q : ℕ} {ħ : ℝ} {w : X 3 → ℝ≥0∞}
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {Γ : GC 3 q .fermion} (h : Γ.IsMinimizer ħ w) {r : ℝ} (hr : 0 < r) :
    Γ.TransferBound ħ w (fun _ => r) (4 * ENNReal.ofReal (π^2)) := by
  rw [← BallProfile.χ_energy]
  exact (locFam_const BallProfile.χ_ball hr).transferBound hw hwe h

end GCOT
