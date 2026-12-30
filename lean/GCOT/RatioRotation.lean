import GCOT.Nodes

/-!
# Rotations by a function of the signed ratio

The phase of a complex pair of real waves can be changed by any Lipschitz
function of their ratio which vanishes for large ratios. We take differences
of ramps to test two intervals directly, avoiding smooth approximations.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace GCOT.Ratio

def ramp (a b x : ℝ) : ℝ := min (max ((x-a)/(b-a)) 0) 1

def tent (a b x : ℝ) : ℝ := ramp a b x - ramp 0 1 x

def slope (a b x : ℝ) : ℝ := if a < x ∧ x < b then (b-a)⁻¹ else 0

lemma ramp_bounds (a b x : ℝ) : ramp a b x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

lemma ramp_left {a b x : ℝ} (hab : a < b) (h : x ≤ a) : ramp a b x = 0 := by
  rw [ramp, max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (sub_nonneg.mpr hab.le)), min_eq_left zero_le_one]

lemma ramp_right {a b x : ℝ} (hab : a < b) (h : b ≤ x) : ramp a b x = 1 := by
  exact min_eq_right (le_max_of_le_left ((one_le_div (sub_pos.mpr hab)).mpr (by linarith)))

lemma ramp_lip (a b : ℝ) : LipschitzWith ‖(b-a)⁻¹‖₊ (ramp a b) := by
  have hl : LipschitzWith ‖(b-a)⁻¹‖₊ (fun x => (x-a)/(b-a)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right,
      div_eq_mul_inv, abs_mul, coe_nnNorm, Real.norm_eq_abs, mul_comm]
  exact (hl.max_const 0).min_const 1

lemma ramp_deriv {a b x : ℝ} (hab : a < b) (ha : x ≠ a) (hb : x ≠ b) :
    HasDerivAt (ramp a b) (slope a b x) x := by
  rcases lt_or_gt_of_ne ha with h|h
  · rw [slope, ite_eq_right (by simp [not_lt.mpr h.le])]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy using ramp_left hab hy.le
  rcases lt_or_gt_of_ne hb with h'|h'
  · rw [slope, ite_eq_left ⟨h,h'⟩]
    have hd : HasDerivAt (fun y => (y-a)/(b-a)) ((b-a)⁻¹) x := by
      simpa [one_div] using ((hasDerivAt_id' x).sub_const a).div_const (b-a)
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h, gt_mem_nhds h'] with y hy hy'
    rw [ramp, max_eq_left (div_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hab.le)),
      min_eq_left ((div_le_one (sub_pos.mpr hab)).mpr (by linarith))]
  · rw [slope, ite_eq_right (by simp [not_lt.mpr h'.le])]
    apply (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h'] with y hy using ramp_right hab hy.le

lemma tent_support {a b : ℝ} (hab : a < b) {r : ℝ} (h : tent a b r ≠ 0) :
    |r| ≤ |a| + |b| + 1 := by
  rw [abs_le]; constructor
  · by_contra! h'
    exact h (by rw [tent, ramp_left hab (by linarith [neg_abs_le a,abs_nonneg b]),
      ramp_left zero_lt_one (by linarith [abs_nonneg a,abs_nonneg b]), sub_self])
  · by_contra! h'
    exact h (by rw [tent, ramp_right hab (by linarith [le_abs_self b,abs_nonneg a]),
      ramp_right zero_lt_one (by linarith [abs_nonneg a,abs_nonneg b]), sub_self])

def angle (a b : ℝ) (z : ℂ) : ℝ :=
  if z.re = 0 then 0 else tent a b (z.im / z.re)

def phase (r : ℝ) := Complex.exp (Complex.I * r)

def turn (a b t : ℝ) (z : ℂ) : ℂ := phase (t * angle a b z) * z

lemma phase_norm (r : ℝ) : ‖phase r‖ = 1 := Complex.norm_exp_I_mul_ofReal r

lemma phase_dist (r s : ℝ) : ‖phase r - phase s‖ ≤ |r - s| := by
  have he : phase r - phase s = (phase (r - s) - 1) * phase s := by
    rw [sub_mul, one_mul, phase, phase, phase, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
      sub_add_cancel]
  rw [he, norm_mul, phase_norm, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma turn_norm (a b t : ℝ) (z : ℂ) : ‖turn a b t z‖ = ‖z‖ := by
  rw [turn, norm_mul, phase_norm, one_mul]

lemma turn_neg (a b t : ℝ) (z : ℂ) : turn a b t (-z) = -turn a b t z := by
  simp [turn,angle]

lemma angle_bound (a b : ℝ) (z : ℂ) : |angle a b z| ≤ 1 := by
  unfold angle
  split
  · simp
  · unfold tent
    obtain ⟨h,h'⟩ := ramp_bounds a b (z.im/z.re)
    obtain ⟨g,g'⟩ := ramp_bounds 0 1 (z.im/z.re)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma angle_diff {a b : ℝ} (hab : a < b) {L : ℝ≥0}
    (hL : LipschitzWith L (tent a b)) {M : ℝ} (hM : M = |a| + |b| + 1)
    (x y : ℂ) (hx : angle a b x ≠ 0) :
    |angle a b x - angle a b y| * ‖x‖ ≤
      (1+M) * (L*(1+M) + 2) * ‖x-y‖ := by
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hx' : x.re ≠ 0 := fun h => hx (by simp [angle, h])
  rw [angle, ite_eq_right hx'] at hx
  have hr : |x.im/x.re| ≤ M := hM ▸ tent_support hab hx
  have hre := Complex.abs_re_le_norm (x-y)
  have him := Complex.abs_im_le_norm (x-y)
  rw [Complex.sub_re] at hre
  rw [Complex.sub_im] at him
  have hn : ‖x‖ ≤ (1+M) * (|y.re| + ‖x-y‖) := by
    have h1 := (div_le_iff₀ (abs_pos.mpr hx')).mp (by rwa [← abs_div] : |x.im|/|x.re| ≤ M)
    have h2 : |x.re| ≤ |y.re| + ‖x-y‖ := by linarith [abs_sub_abs_le_abs_sub x.re y.re]
    calc ‖x‖ ≤ (1 + M) * |x.re| := by nlinarith [Complex.norm_le_abs_re_add_abs_im x]
      _ ≤ _ := by gcongr
  have hbound : |angle a b x - angle a b y| ≤ 2 := by
    linarith [abs_sub x.re y.re, abs_sub (angle a b x) (angle a b y), angle_bound a b x, angle_bound a b y]
  have hy : |angle a b x - angle a b y| * |y.re| ≤ L * (1+M) * ‖x-y‖ := by
    by_cases hy' : y.re = 0
    · rw [hy',abs_zero,mul_zero]; positivity
    have he : (x.im/x.re - y.im/y.re) * y.re =
        (x.im-y.im) - (x.im/x.re)*(x.re-y.re) := by field_simp; ring
    have h1 := hL.dist_le_mul (x.im/x.re) (y.im/y.re)
    rw [Real.dist_eq, Real.dist_eq] at h1
    rw [angle, angle, ite_eq_right hx', ite_eq_right hy']
    refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans ?_
    rw [mul_assoc, ← abs_mul, he, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg L)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, add_mul, one_mul]
    exact add_le_add him (mul_le_mul hr hre (abs_nonneg _) hM0)
  calc
    _ ≤ |angle a b x - angle a b y| * ((1+M) * (|y.re| + ‖x-y‖)) :=
        mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    _ ≤ _ := by
      rw [mul_left_comm, mul_add, mul_assoc (1+M), add_mul (L*(1+M))]
      gcongr

lemma turn_lip {a b : ℝ} (hab : a < b) (t : ℝ) : ∃ K, LipschitzWith K (turn a b t) := by
  let M := |a| + |b| + 1
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨L,hL⟩ : ∃ L, LipschitzWith L (tent a b) := ⟨_, (ramp_lip a b).sub (ramp_lip 0 1)⟩
  let C := (1+M) * (L*(1+M)+2)
  have hC : 0 ≤ C := by unfold C; positivity
  have aux (x y : ℂ) (hx : angle a b x ≠ 0) :
      ‖turn a b t x - turn a b t y‖ ≤ (|t| * C + 1) * ‖x-y‖ := by
    rw [turn,turn, show ∀ a b x y : ℂ, a*x-b*y=(a-b)*x+b*(x-y) from by intros;ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, phase_norm, one_mul, add_mul, one_mul]
    apply add_le_add_left
    refine (mul_le_mul_of_nonneg_right (phase_dist _ _) (norm_nonneg _)).trans ?_
    rw [← mul_sub, abs_mul, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (angle_diff hab hL rfl x y hx) (abs_nonneg _)
  refine ⟨⟨|t| * C + 1, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]; change _ ≤ (|t| * C + 1) * _
  by_cases hx : angle a b x = 0
  · by_cases hy : angle a b y = 0
    · simp only [turn,hx,hy,mul_zero,phase,Complex.ofReal_zero,Complex.exp_zero,one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (by simpa using mul_nonneg (abs_nonneg t) hC)
    · rw [norm_sub_rev,norm_sub_rev x]; exact aux y x hy
  · exact aux x y hx

def tangent (z d : ℂ) := d.im - (z.im / z.re) * d.re

def interval (a b : ℝ) (z d : ℂ) : ℝ :=
  if z.re ≠ 0 ∧ a < z.im / z.re ∧ z.im / z.re < b then (tangent z d)^2 else 0

def quadratic (a b : ℝ) (z d : ℂ) : ℝ :=
  if z.re = 0 then 0 else
    (1 + (z.im/z.re)^2) *
      ((slope a b (z.im/z.re) - slope 0 1 (z.im/z.re)) * tangent z d)^2

private lemma norm_expansion (z d : ℂ) (hr : z.re ≠ 0) (t L θ : ℝ) :
    ‖phase θ * (d + Complex.I * ↑(t * (L * tangent z d) / z.re) * z)‖^2 =
    ‖d‖^2 + 2 * t * (L * (tangent z d)^2) +
      t^2 * ((1 + (z.im/z.re)^2) * (L * tangent z d)^2) := by
  rw [norm_mul, phase_norm, one_mul]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub, tangent]
  field_simp
  ring

private lemma turn_deriv {a b : ℝ} (hab : a < b) (t : ℝ) (z : ℂ) (hr : z.re ≠ 0)
    (ha : z.im / z.re ≠ a) (hb : z.im / z.re ≠ b)
    (h0 : z.im / z.re ≠ 0) (h1 : z.im / z.re ≠ 1) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (turn a b t) D z ∧ ∀ d : ℂ,
      D d = phase (t * tent a b (z.im / z.re)) *
        (d + Complex.I * ↑(t * ((slope a b (z.im/z.re) - slope 0 1 (z.im/z.re)) *
          tangent z d) / z.re) * z) := by
  have hdiv := Complex.imCLM.hasFDerivAt (x := z) |>.fun_mul
    ((hasDerivAt_inv hr).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt)
  simp only [Function.comp_def, Complex.imCLM_apply, ← div_eq_mul_inv] at hdiv
  have htent := ((ramp_deriv hab ha hb).sub (ramp_deriv zero_lt_one h0 h1)).comp_hasFDerivAt z hdiv
  have h := (((Complex.ofRealCLM.hasFDerivAt.comp z (htent.const_mul t)).const_mul
    Complex.I).cexp).fun_mul (hasFDerivAt_id z)
  refine ⟨_, h.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [Complex.continuous_re.continuousAt.eventually_ne hr] with w hw
    rw [turn, angle, ite_eq_right hw]
    rfl
  · intro d
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      smul_eq_mul, Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      ContinuousLinearMap.id_apply, Function.comp_apply, id_eq, Pi.sub_apply, phase, tent]
    have hsimple : z.im * (-(z.re^2)⁻¹ * d.re) + z.re⁻¹ * d.im = tangent z d / z.re := by
      unfold tangent; field_simp; ring
    rw [hsimple]
    push_cast
    ring

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν}
  {f g : Z → ℂ} {a b : ℝ}

lemma turn_reg (hf : τ.Reg f) (hab : a < b) (t : ℝ) : τ.Reg (turn a b t ∘ f) := by
  obtain ⟨K,hK⟩ := turn_lip hab t
  exact hf.comp hK.continuous.measurable (S := univ) (fun _ => mem_univ _)
    (mem_univ _) (by simp [turn]) hK.lipschitzOnWith

private lemma on_phase (hf : τ.Reg f) (hg : τ.Reg g) (θ : ℝ) :
    ∀ᵐ x ∂ν, g x = phase θ * f x → ‖τ.deriv g x‖ = ‖τ.deriv f x‖ := by
  let L := -(phase θ • ContinuousLinearMap.id ℝ ℂ)
  have hl : τ.Reg (L ∘ f) := hf.comp L.continuous.measurable (S := univ)
    (fun _ => mem_univ _) (mem_univ _) (map_zero _) L.lipschitzWith.lipschitzOnWith
  filter_upwards [(hg.add hl).deriv_eq_zero, hg.deriv_add hl,
    Flow.deriv_comp hf (S := univ) (fun _ => mem_univ _) hl] with x h0 hadd hcomp hx
  have h := h0 (by simp [L,hx])
  rw [hadd,hcomp _ L.hasFDerivAt.hasFDerivWithinAt] at h
  change τ.deriv g x + -(phase θ * τ.deriv f x) = 0 at h
  rw [← sub_eq_add_neg, sub_eq_zero] at h
  rw [h,norm_mul,phase_norm,one_mul]

private lemma on_ratio (hf : τ.Reg f) (r : ℝ) :
    ∀ᵐ x ∂ν, (f x).re ≠ 0 → (f x).im / (f x).re = r → tangent (f x) (τ.deriv f x) = 0 := by
  let L := Complex.imCLM - r • Complex.reCLM
  have hl : τ.Reg (L ∘ f) := hf.comp L.continuous.measurable (S := univ)
    (fun _ => mem_univ _) (mem_univ _) (map_zero _) L.lipschitzWith.lipschitzOnWith
  filter_upwards [hl.deriv_eq_zero,
    Flow.deriv_comp hf (S := univ) (fun _ => mem_univ _) hl] with x h0 hcomp hr hx
  have h := h0 (sub_eq_zero.mpr ((div_eq_iff hr).mp hx))
  rw [hcomp _ L.hasFDerivAt.hasFDerivWithinAt] at h
  rw [tangent,hx]
  exact h

private lemma on_corner (hf : τ.Reg f) (hab : a < b) (t r : ℝ) :
    ∀ᵐ x ∂ν, (f x).re ≠ 0 → (f x).im / (f x).re = r →
      tangent (f x) (τ.deriv f x) = 0 ∧
      ‖τ.deriv (turn a b t ∘ f) x‖ = ‖τ.deriv f x‖ := by
  filter_upwards [on_ratio hf r,
    on_phase hf (turn_reg hf hab t) (t * tent a b r)] with x hz he hr hx
  exact ⟨hz hr hx, he (by simp [turn, angle, hr, hx])⟩

private lemma slope_interval (a b : ℝ) (z d : ℂ) (hr : z.re ≠ 0) :
    slope a b (z.im/z.re) * (tangent z d)^2 = (b-a)⁻¹ * interval a b z d := by
  simp only [interval, hr, ne_eq, not_false_eq_true, true_and, slope]
  split <;> simp

/-- The energy density is quadratic in the angle parameter. On the finitely
many corner rays the velocity is tangent to the ray by locality. -/
lemma expansion (hf : τ.Reg f) (hab : a < b) (t : ℝ) :
    ∀ᵐ x ∂ν, ‖τ.deriv (turn a b t ∘ f) x‖^2 = ‖τ.deriv f x‖^2 +
      2*t * ((b-a)⁻¹ * interval a b (f x) (τ.deriv f x) -
        interval 0 1 (f x) (τ.deriv f x)) + t^2 * quadratic a b (f x) (τ.deriv f x) := by
  have hg := turn_reg hf hab t
  filter_upwards [Flow.deriv_comp hf (S := univ) (fun _ => mem_univ _) hg,
    on_phase hf hg 0, on_corner hf hab t a, on_corner hf hab t b, on_corner hf hab t 0,
    on_corner hf hab t 1] with x hc hphase hca hcb hc0 hc1
  by_cases hr : (f x).re = 0
  · rw [hphase (by simp [turn, angle, hr])]
    simp [interval, quadratic, hr]
  by_cases h : (f x).im/(f x).re = a ∨ (f x).im/(f x).re = b ∨
                (f x).im/(f x).re = 0 ∨ (f x).im/(f x).re = 1
  · obtain ⟨hz,he⟩ := h.elim (hca hr)
      (fun h => h.elim (hcb hr) (fun h => h.elim (hc0 hr) (hc1 hr)))
    simp [he, interval, quadratic, hr, hz]
  push Not at h
  obtain ⟨D, hd, hD⟩ := turn_deriv hab t _ hr h.1 h.2.1 h.2.2.1 h.2.2.2
  rw [hc D hd.hasFDerivWithinAt, hD, norm_expansion _ _ hr, sub_mul,
    slope_interval _ _ _ _ hr, slope_interval _ _ _ _ hr, sub_zero, inv_one, one_mul,
    quadratic, ite_eq_right hr]

end GCOT.Ratio
