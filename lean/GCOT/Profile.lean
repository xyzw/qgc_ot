import GCOT.Random

/-!
# The transition profile

The functions `θ(x) = arctan (exp (-(x·ν - t)/s))` used for the Coulomb cost, and the integral of
the exchange inequality over `t ∈ ℝ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- `g(u) = 1 / (1 + e^{-2u}) = cos² (arctan (e^{-u}))`. -/
noncomputable def prof (u : ℝ) : ℝ := (1 + Real.exp (-2 * u))⁻¹

lemma prof_pos (u : ℝ) : 0 < prof u := by unfold prof; positivity

lemma prof_lt_one (u : ℝ) : prof u < 1 := by
  unfold prof
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-2 * u)])

lemma prof_neg (u : ℝ) : prof (-u) = 1 - prof u := by
  unfold prof
  have h1 : Real.exp (-2 * -u) = (Real.exp (-2 * u))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  have h2 := Real.exp_pos (-2 * u)
  rw [h1]; field_simp; ring

/-- The derivative of the profile. -/
noncomputable def profD (u : ℝ) : ℝ := 2 * (prof u * (1 - prof u))

lemma profD_nonneg (u : ℝ) : 0 ≤ profD u := by
  unfold profD
  have := prof_pos u; have := prof_lt_one u
  have : 0 ≤ 1 - prof u := by linarith
  positivity

lemma hasDerivAt_prof (u : ℝ) : HasDerivAt prof (profD u) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + Real.exp (-2 * u)) (Real.exp (-2 * u) * -2) u := by
    have : HasDerivAt (fun u : ℝ => -2 * u) (-2) u := by
      simpa using (hasDerivAt_id u).const_mul (-2 : ℝ)
    exact this.exp.const_add 1
  have h2 := h1.fun_inv (by positivity)
  have e : profD u = -(Real.exp (-2 * u) * -2) / (1 + Real.exp (-2 * u)) ^ 2 := by
    unfold profD prof
    field_simp
    ring
  rw [e]
  exact h2

lemma continuous_prof : Continuous prof :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_prof u).continuousAt

lemma continuous_profD : Continuous profD := by
  unfold profD
  exact continuous_const.mul (continuous_prof.mul (continuous_const.sub continuous_prof))

lemma profD_neg (u : ℝ) : profD (-u) = profD u := by unfold profD; rw [prof_neg]; ring

lemma tendsto_prof : Tendsto prof atTop (𝓝 1) := by
  have h1 : Tendsto (fun u : ℝ => Real.exp (-2 * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h2 := (h1.const_add 1).inv₀ (by norm_num)
  rw [add_zero, inv_one] at h2
  exact h2

/-- `∫ 2 g (1-g) = 1`. -/
lemma lintegral_profD : ∫⁻ u, ENNReal.ofReal (profD u) = 1 := by
  have hm : Measurable fun u => ENNReal.ofReal (profD u) :=
    continuous_profD.measurable.ennreal_ofReal
  have h1 : ∫⁻ u in Ioi 0, ENNReal.ofReal (profD u) = ENNReal.ofReal (1 / 2) := by
    have hi : IntegrableOn profD (Ioi 0) := integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ => hasDerivAt_prof x) (fun x _ => profD_nonneg x) tendsto_prof
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall profD_nonneg),
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hasDerivAt_prof x) hi tendsto_prof]
    congr 1
    norm_num [prof]
  have h2 : ∫⁻ u in Iic 0, ENNReal.ofReal (profD u) = ENNReal.ofReal (1 / 2) := by
    rw [← h1, ← setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ)) (μ := volume)).symm]
    have h3 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (s := Iic 0) measurableSet_Iic hm
    have h4 : (Neg.neg : ℝ → ℝ) ⁻¹' Iic 0 = Ici 0 := by ext x; simp
    rw [h4] at h3
    rw [← h3]
    simp_rw [profD_neg]
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi, h1, h2,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- `∫ |g(u+δ) - g(u)| du = |δ|`. -/
lemma lintegral_prof_sub (δ : ℝ) :
    ∫⁻ u, ENNReal.ofReal |prof (u + δ) - prof u| = ENNReal.ofReal |δ| := by
  have main : ∀ δ : ℝ, 0 ≤ δ →
      ∫⁻ u, ENNReal.ofReal |prof (u + δ) - prof u| = ENNReal.ofReal δ := by
    intro δ hδ
    have h1 : ∀ u, ENNReal.ofReal |prof (u + δ) - prof u|
        = ∫⁻ r in Ioc 0 δ, ENNReal.ofReal (profD (u + r)) := by
      intro u
      have hc : Continuous fun r => profD (u + r) := continuous_profD.comp (by fun_prop)
      have hi : IntervalIntegrable (fun r => profD (u + r)) volume 0 δ := hc.intervalIntegrable _ _
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r => prof (u + r)) (f' := fun r => profD (u + r)) (a := 0) (b := δ)
        (fun r _ => by simpa using (hasDerivAt_prof (u + r)).comp_const_add u r) hi
      rw [intervalIntegral.integral_of_le hδ] at h2
      have h3 := ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ).1 hi)
        (Eventually.of_forall fun r => profD_nonneg (u + r))
      rw [← h3, h2, add_zero]
      congr 1
      refine abs_of_nonneg ?_
      rw [← add_zero u, add_assoc, zero_add, ← h2]
      exact integral_nonneg fun r => profD_nonneg _
    simp_rw [h1]
    rw [lintegral_lintegral_swap]
    · have h4 : ∀ r : ℝ, ∫⁻ u, ENNReal.ofReal (profD (u + r)) = 1 := fun r => by
        rw [lintegral_add_right_eq_self (fun u => ENNReal.ofReal (profD u)) r, lintegral_profD]
      simp_rw [h4]
      simp
    · exact (continuous_profD.measurable.ennreal_ofReal.comp
        (measurable_fst.add measurable_snd)).aemeasurable
  rcases le_total 0 δ with h | h
  · rw [main δ h, abs_of_nonneg h]
  · rw [abs_of_nonpos h, ← main (-δ) (by linarith),
      ← lintegral_add_right_eq_self (fun u => ENNReal.ofReal |prof (u + δ) - prof u|) (-δ)]
    refine lintegral_congr fun u => ?_
    rw [abs_sub_comm]; congr 3; ring_nf

/-- `m(a,b) = g(a)(1-g(b)) + (1-g(a)) g(b)`. -/
noncomputable def profM (a b : ℝ) : ℝ := prof a * (1 - prof b) + (1 - prof a) * prof b

lemma abs_le_profM (a b : ℝ) : |prof a - prof b| ≤ profM a b := by
  have h1 := prof_pos a; have h2 := prof_lt_one a
  have h3 := prof_pos b; have h4 := prof_lt_one b
  unfold profM
  rw [abs_le]
  constructor <;> nlinarith [mul_pos h1 h3, mul_pos (sub_pos.2 h2) (sub_pos.2 h4),
    mul_pos h1 (sub_pos.2 h4), mul_pos (sub_pos.2 h2) h3]

lemma profM_le (a b : ℝ) : profM a b ≤ |prof a - prof b| + profD b := by
  have h1 := prof_pos a; have h2 := prof_lt_one a
  have h3 := prof_pos b; have h4 := prof_lt_one b
  unfold profM profD
  rcases le_total (prof a) (prof b) with h | h
  · rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_pos.2 h4).le]
  · rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 h) h3.le]

lemma le_lintegral_profM (δ : ℝ) :
    ENNReal.ofReal |δ| ≤ ∫⁻ u, ENNReal.ofReal (profM (u + δ) u) := by
  rw [← lintegral_prof_sub]
  exact lintegral_mono fun u => ENNReal.ofReal_le_ofReal (abs_le_profM _ _)

lemma lintegral_profM_le (δ : ℝ) :
    ∫⁻ u, ENNReal.ofReal (profM (u + δ) u) ≤ ENNReal.ofReal |δ| + 1 := by
  rw [← lintegral_prof_sub, ← lintegral_profD,
    ← lintegral_add_right _ continuous_profD.measurable.ennreal_ofReal]
  refine lintegral_mono fun u => ?_
  rw [← ENNReal.ofReal_add (abs_nonneg _) (profD_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (profM_le _ _)

/-! ### The functions on `ℝ^d` -/

section space

variable {d : ℕ} (ν : X d) (s : ℝ)

/-- The angle `θ(x) = arctan (exp (-(x·ν - t)/s))`. -/
noncomputable def thetaC (t : ℝ) (x : X d) : ℝ := Real.arctan (Real.exp (-((inner ℝ ν x - t) / s)))

lemma cos_sq_thetaC (t : ℝ) (x : X d) :
    Real.cos (thetaC ν s t x) ^ 2 = prof ((inner ℝ ν x - t) / s) := by
  unfold thetaC prof
  rw [Real.cos_sq_arctan, one_div, ← Real.exp_natCast_mul]
  congr 3; push_cast; ring

lemma sin_sq_thetaC (t : ℝ) (x : X d) :
    Real.sin (thetaC ν s t x) ^ 2 = 1 - prof ((inner ℝ ν x - t) / s) := by
  rw [← cos_sq_thetaC, ← Real.sin_sq_add_cos_sq (thetaC ν s t x)]; ring

lemma mTh_thetaC (t : ℝ) (x y : X d) : mTh (thetaC ν s t) x y
    = ENNReal.ofReal (profM ((inner ℝ ν x - t) / s) ((inner ℝ ν y - t) / s)) := by
  unfold mTh profM
  rw [cos_sq_thetaC, cos_sq_thetaC, sin_sq_thetaC, sin_sq_thetaC]

lemma hasFDerivAt_thetaC (t : ℝ) (x : X d) : HasFDerivAt (thetaC ν s t)
    ((-(s⁻¹ * (Real.exp (-((inner ℝ ν x - t) / s)) * prof ((inner ℝ ν x - t) / s)))) •
      innerSL ℝ ν) x := by
  have h1 : HasFDerivAt (fun x : X d => inner ℝ ν x) (innerSL ℝ ν) x := (innerSL ℝ ν).hasFDerivAt
  have h2 : HasDerivAt (fun a : ℝ => Real.arctan (Real.exp (-((a - t) / s))))
      (-(s⁻¹ * (Real.exp (-((inner ℝ ν x - t) / s)) * prof ((inner ℝ ν x - t) / s))))
      (inner ℝ ν x) := by
    have h3 : HasDerivAt (fun a : ℝ => -((a - t) / s)) (-(1 / s)) (inner ℝ ν x) :=
      (((hasDerivAt_id _).sub_const t).div_const s).neg
    have h4 := h3.exp.arctan
    convert h4 using 1
    unfold prof
    rw [← Real.exp_natCast_mul]
    have : (↑(2 : ℕ) : ℝ) * -((inner ℝ ν x - t) / s) = -2 * ((inner ℝ ν x - t) / s) := by
      push_cast; ring
    rw [this]
    ring
  exact h2.comp_hasFDerivAt x h1

lemma exp_mul_prof_sq (u : ℝ) : (Real.exp (-u) * prof u) ^ 2 = profD u / 2 := by
  unfold profD prof
  have h1 : Real.exp (-u) ^ 2 = Real.exp (-2 * u) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [mul_pow, h1]
  field_simp
  ring

lemma enorm_fderiv_thetaC (t : ℝ) (x : X d) : ‖fderiv ℝ (thetaC ν s t) x‖ₑ ^ 2
    = ENNReal.ofReal (‖ν‖ ^ 2 * (s⁻¹ ^ 2 * (profD ((inner ℝ ν x - t) / s) / 2))) := by
  rw [(hasFDerivAt_thetaC ν s t x).fderiv, Flow.enorm_sq_eq_ofReal, norm_smul, mul_pow]
  congr 1
  rw [norm_neg, Real.norm_eq_abs, sq_abs, mul_pow, exp_mul_prof_sq, innerSL_apply_norm]
  ring

lemma profD_le (u : ℝ) : profD u ≤ 1 / 2 := by
  unfold profD; nlinarith [sq_nonneg (prof u - 1 / 2)]

lemma lipschitz_thetaC (t : ℝ) : ∃ L : ℝ≥0, LipschitzWith L (thetaC ν s t) := by
  refine ⟨Real.toNNReal (‖ν‖ * |s⁻¹|), lipschitzWith_of_nnNorm_fderiv_le
    (fun x => (hasFDerivAt_thetaC ν s t x).differentiableAt) fun x => ?_⟩
  have h1 := enorm_fderiv_thetaC ν s t x
  rw [Flow.enorm_sq_eq_ofReal, ENNReal.ofReal_eq_ofReal_iff (by positivity)
    (by have := profD_nonneg ((inner ℝ ν x - t) / s); positivity)] at h1
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [h1, mul_pow, sq_abs]
  have h2 := profD_le ((inner ℝ ν x - t) / s)
  have h3 : s⁻¹ ^ 2 * (profD ((inner ℝ ν x - t) / s) / 2) ≤ s⁻¹ ^ 2 := by nlinarith [sq_nonneg s⁻¹]
  gcongr

variable {s}

lemma lintegral_rescale (hs : 0 < s) (c : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F ((c - t) / s) = ENNReal.ofReal s * ∫⁻ u, F u := by
  have h1 : ∫⁻ t, F ((c - t) / s) = ∫⁻ t, F (t / s) :=
    lintegral_sub_left_eq_self (fun t => F (t / s)) c
  have hs' : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  have h2 := Real.map_volume_mul_left hs'
  have h3 : ∫⁻ t, F (t / s) = ∫⁻ u, F u ∂(Measure.map (s⁻¹ * ·) volume) := by
    rw [lintegral_map hF (measurable_const_mul _)]
    refine lintegral_congr fun t => ?_
    rw [div_eq_inv_mul]
  rw [h1, h3, h2, lintegral_smul_measure, inv_inv, abs_of_pos hs, smul_eq_mul]

lemma continuous_profM : Continuous fun q : ℝ × ℝ => profM q.1 q.2 := by
  unfold profM
  have h1 : Continuous fun q : ℝ × ℝ => prof q.1 := continuous_prof.comp continuous_fst
  have h2 : Continuous fun q : ℝ × ℝ => prof q.2 := continuous_prof.comp continuous_snd
  exact (h1.mul (continuous_const.sub h2)).add ((continuous_const.sub h1).mul h2)

lemma measurable_mTh_joint : Measurable fun q : ℝ × (X d × X d) =>
    mTh (thetaC ν s q.1) q.2.1 q.2.2 := by
  have e : (fun q : ℝ × (X d × X d) => mTh (thetaC ν s q.1) q.2.1 q.2.2) = fun q =>
      ENNReal.ofReal (profM ((inner ℝ ν q.2.1 - q.1) / s) ((inner ℝ ν q.2.2 - q.1) / s)) :=
    funext fun q => mTh_thetaC ν s q.1 q.2.1 q.2.2
  rw [e]
  have h1 : Measurable fun q : ℝ × (X d × X d) =>
      (((inner ℝ ν q.2.1 - q.1) / s, (inner ℝ ν q.2.2 - q.1) / s) : ℝ × ℝ) := by fun_prop
  exact (continuous_profM.measurable.comp h1).ennreal_ofReal

lemma le_lintegral_mTh (hs : 0 < s) (x y : X d) :
    ENNReal.ofReal |inner ℝ ν (x - y)| ≤ ∫⁻ t, mTh (thetaC ν s t) x y := by
  simp_rw [mTh_thetaC]
  set δ := inner ℝ ν (x - y) / s with hδ
  have e : ∀ t, ENNReal.ofReal (profM ((inner ℝ ν x - t) / s) ((inner ℝ ν y - t) / s))
      = (fun u => ENNReal.ofReal (profM (u + δ) u)) ((inner ℝ ν y - t) / s) := by
    intro t
    have : (inner ℝ ν x - t) / s = (inner ℝ ν y - t) / s + δ := by
      rw [hδ, inner_sub_right]; ring
    rw [this]
  have hm : Measurable fun u => ENNReal.ofReal (profM (u + δ) u) :=
    (continuous_profM.comp (by fun_prop : Continuous fun u : ℝ => (u + δ, u))).measurable
      |>.ennreal_ofReal
  simp_rw [e]
  rw [lintegral_rescale hs _ hm]
  calc ENNReal.ofReal |inner ℝ ν (x - y)| = ENNReal.ofReal s * ENNReal.ofReal |δ| := by
        rw [← ENNReal.ofReal_mul hs.le, hδ, abs_div, abs_of_pos hs]; congr 1; field_simp
    _ ≤ _ := by gcongr; exact le_lintegral_profM δ

lemma lintegral_mTh_le (hs : 0 < s) (x y : X d) :
    ∫⁻ t, mTh (thetaC ν s t) x y ≤ ENNReal.ofReal |inner ℝ ν (x - y)| + ENNReal.ofReal s := by
  simp_rw [mTh_thetaC]
  set δ := inner ℝ ν (x - y) / s with hδ
  have e : ∀ t, ENNReal.ofReal (profM ((inner ℝ ν x - t) / s) ((inner ℝ ν y - t) / s))
      = (fun u => ENNReal.ofReal (profM (u + δ) u)) ((inner ℝ ν y - t) / s) := by
    intro t
    have : (inner ℝ ν x - t) / s = (inner ℝ ν y - t) / s + δ := by
      rw [hδ, inner_sub_right]; ring
    rw [this]
  have hm : Measurable fun u => ENNReal.ofReal (profM (u + δ) u) :=
    (continuous_profM.comp (by fun_prop : Continuous fun u : ℝ => (u + δ, u))).measurable
      |>.ennreal_ofReal
  simp_rw [e]
  rw [lintegral_rescale hs _ hm]
  calc _ ≤ ENNReal.ofReal s * (ENNReal.ofReal |δ| + 1) := by
        gcongr; exact lintegral_profM_le δ
    _ = _ := by
        rw [mul_add, mul_one, ← ENNReal.ofReal_mul hs.le, hδ, abs_div, abs_of_pos hs]
        congr 2; field_simp

lemma lintegral_fderiv_thetaC (hs : 0 < s) (x : X d) :
    ∫⁻ t, ‖fderiv ℝ (thetaC ν s t) x‖ₑ ^ 2 = ENNReal.ofReal (‖ν‖ ^ 2 / (2 * s)) := by
  simp_rw [enorm_fderiv_thetaC]
  have e : ∀ t, ENNReal.ofReal (‖ν‖ ^ 2 * (s⁻¹ ^ 2 * (profD ((inner ℝ ν x - t) / s) / 2)))
      = ENNReal.ofReal (‖ν‖ ^ 2 * s⁻¹ ^ 2 / 2) *
        (fun u => ENNReal.ofReal (profD u)) ((inner ℝ ν x - t) / s) := by
    intro t
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hm : Measurable fun u => ENNReal.ofReal (profD u) :=
    continuous_profD.measurable.ennreal_ofReal
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_rescale hs _ hm, lintegral_profD,
    mul_one, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

end space

lemma lintegral_param_swap {T E : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    [MeasurableSpace E] {A : Measure E} [SFinite A]
    {c : ℝ≥0∞} (hc : c ≠ ∞) {W : E → ℝ≥0∞} (hW : Measurable W) {F : T → E → ℝ≥0∞}
    (hF : Measurable fun q : T × E => F q.1 q.2) :
    ∫⁻ t, c * ∫⁻ p, W p * F t p ∂A ∂τ = c * ∫⁻ p, W p * (∫⁻ t, F t p ∂τ) ∂A := by
  have hF1 : Measurable fun q : T × E => W q.2 * F q.1 q.2 := (hW.comp measurable_snd).mul hF
  rw [lintegral_const_mul' _ _ hc, lintegral_lintegral_swap hF1.aemeasurable]
  congr 1
  refine lintegral_congr fun p => ?_
  have hm' : Measurable fun t => F t p := hF.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_const_mul _ hm']

lemma lintegral_param_swap₂ {T E : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    [MeasurableSpace E] {A B : Measure E} [SFinite A]
    [SFinite B] {c : ℝ≥0∞} (hc : c ≠ ∞) {W : E → E → ℝ≥0∞}
    (hW : Measurable fun p : E × E => W p.1 p.2) {F : T → E → E → ℝ≥0∞}
    (hF : Measurable fun q : T × (E × E) => F q.1 q.2.1 q.2.2) :
    ∫⁻ t, c * ∫⁻ x, ∫⁻ y, W x y * F t x y ∂B ∂A ∂τ
      = c * ∫⁻ x, ∫⁻ y, W x y * (∫⁻ t, F t x y ∂τ) ∂B ∂A := by
  have h1 := lintegral_param_swap (τ := τ) (A := A.prod B) hc hW (F := fun t p => F t p.1 p.2) hF
  have h2 : ∀ t, ∫⁻ x, ∫⁻ y, W x y * F t x y ∂B ∂A
      = ∫⁻ p, W p.1 p.2 * F t p.1 p.2 ∂(A.prod B) := by
    intro t
    have hm : Measurable fun p : E × E => F t p.1 p.2 :=
      hF.comp (measurable_const.prodMk measurable_id)
    exact (lintegral_prod _ (hW.mul hm).aemeasurable).symm
  have h3 : ∫⁻ x, ∫⁻ y, W x y * (∫⁻ t, F t x y ∂τ) ∂B ∂A
      = ∫⁻ p, W p.1 p.2 * (∫⁻ t, F t p.1 p.2 ∂τ) ∂(A.prod B) := by
    have hm : Measurable fun p : E × E => ∫⁻ t, F t p.1 p.2 ∂τ :=
      Measurable.lintegral_prod_left' (f := fun q : T × (E × E) => F q.1 q.2.1 q.2.2) hF
    exact (lintegral_prod _ (hW.mul hm).aemeasurable).symm
  simp_rw [h2, h3]
  exact h1

lemma measurable_fderiv_thetaC {d : ℕ} (ν : X d) (s : ℝ) :
    Measurable fun q : ℝ × X d => ‖fderiv ℝ (thetaC ν s q.1) q.2‖ₑ ^ 2 := by
  have e : (fun q : ℝ × X d => ‖fderiv ℝ (thetaC ν s q.1) q.2‖ₑ ^ 2) = fun q =>
      ENNReal.ofReal (‖ν‖ ^ 2 * (s⁻¹ ^ 2 * (profD ((inner ℝ ν q.2 - q.1) / s) / 2))) :=
    funext fun q => enorm_fderiv_thetaC ν s q.1 q.2
  rw [e]
  have h0 : Measurable fun q : ℝ × X d => (inner ℝ ν q.2 - q.1) / s := by fun_prop
  have h1 : Measurable fun q : ℝ × X d => profD ((inner ℝ ν q.2 - q.1) / s) :=
    continuous_profD.measurable.comp h0
  exact (((h1.div_const 2).const_mul _).const_mul _).ennreal_ofReal

lemma lintegral_param_fderiv {d : ℕ} (ν : X d) {s : ℝ} (hs : 0 < s) {B : Measure (X d)}
    [SFinite B] {c : ℝ} :
    ∫⁻ t, ENNReal.ofReal c * ∫⁻ x, ‖fderiv ℝ (thetaC ν s t) x‖ₑ ^ 2 ∂B
      = ENNReal.ofReal c * (ENNReal.ofReal (‖ν‖ ^ 2 / (2 * s)) * B univ) := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (measurable_fderiv_thetaC ν s).aemeasurable]
  simp_rw [lintegral_fderiv_thetaC ν hs]
  rw [lintegral_const]

/-- The exchange inequality integrated over all the half spaces orthogonal to `ν`. -/
theorem GC.ExchangeBound.halfspaces {d q : ℕ} {σ : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {a : ℝ≥0∞}
    (hw : Measurable w) (ha : a ≠ ∞) {Γ : GC d q σ} (hex : Γ.ExchangeBound ħ w a) {N K : ℕ}
    (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) (ν : X d) {s : ℝ} (hs : 0 < s) :
    2⁻¹ * ∫⁻ p, w (p.1 - p.2) * ENNReal.ofReal |inner ℝ ν (p.1 - p.2)|
        ∂(Γ.npair N + Γ.npair K)
      ≤ a * ∫⁻ x, ∫⁻ y, w (x - y) * (ENNReal.ofReal |inner ℝ ν (x - y)| + ENNReal.ofReal s)
          ∂(Γ.ndens K) ∂(Γ.ndens N)
        + ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal (‖ν‖ ^ 2 / (2 * s)) * (N + K)) := by
  have hfN : IsFiniteMeasure (Γ.ndens N) := ⟨by rw [GC.ndens_univ hN]; exact ENNReal.natCast_lt_top _⟩
  have hfK : IsFiniteMeasure (Γ.ndens K) := ⟨by rw [GC.ndens_univ hK]; exact ENNReal.natCast_lt_top _⟩
  have hpN : IsFiniteMeasure (Γ.npair N) := ⟨by
    rw [GC.npair_univ hN]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)⟩
  have hpK : IsFiniteMeasure (Γ.npair K) := ⟨by
    rw [GC.npair_univ hK]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)⟩
  have hmm := measurable_mTh_joint (s := s) ν
  have hwp : Measurable fun p : X d × X d => w (p.1 - p.2) :=
    hw.comp (measurable_fst.sub measurable_snd)
  have key : ∀ t : ℝ, 2⁻¹ * ∫⁻ p, w (p.1 - p.2) * mTh (thetaC ν s t) p.1 p.2
        ∂(Γ.npair N + Γ.npair K)
      ≤ a * ∫⁻ x, ∫⁻ y, w (x - y) * mTh (thetaC ν s t) x y ∂(Γ.ndens K) ∂(Γ.ndens N)
        + ENNReal.ofReal (ħ ^ 2) * ∫⁻ x, ‖fderiv ℝ (thetaC ν s t) x‖ₑ ^ 2
          ∂(Γ.ndens N + Γ.ndens K) := by
    intro t
    obtain ⟨L, hL⟩ := lipschitz_thetaC ν s t
    exact hex N hN K hK _ L hL
  have hI := lintegral_mono (μ := (volume : Measure ℝ)) key
  have hm3 : Measurable fun t => ENNReal.ofReal (ħ ^ 2)
      * ∫⁻ x, ‖fderiv ℝ (thetaC ν s t) x‖ₑ ^ 2 ∂(Γ.ndens N + Γ.ndens K) :=
    ((measurable_fderiv_thetaC ν s).lintegral_prod_right').const_mul _
  rw [lintegral_add_right _ hm3,
    lintegral_param_swap (c := 2⁻¹) (by simp) hwp hmm,
    lintegral_param_swap₂ ha hwp hmm,
    lintegral_param_fderiv ν hs] at hI
  rw [add_apply, GC.ndens_univ hN, GC.ndens_univ hK] at hI
  refine le_trans ?_ (hI.trans ?_)
  · gcongr with p
    exact le_lintegral_mTh ν hs _ _
  · gcongr with x y
    exact lintegral_mTh_le ν hs _ _

end GCOT
