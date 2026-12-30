import GCOT.Deriv

/-!
# The energy of `√(u² + v²)`

For two real functions `u, v` of finite energy with `u v ≥ 0`, the function
`Φ = sgn(u+v) √(u²+v²)` satisfies
`|∂Φ|² = |∂u|² + |∂v|² - (u ∂v - v ∂u)² / (u² + v²)` (`Flow.energy_polar`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- The set `{(a, b) : a b ≥ 0}`. -/
def quad : Set ℂ := {w | 0 ≤ w.re * w.im}

/-- The function `sgn(a+b) √(a²+b²)`. -/
noncomputable def polF (w : ℂ) : ℝ := SignType.sign (w.re + w.im) * ‖w‖

lemma measurable_polF : Measurable polF := by
  have h : polF = fun w : ℂ => if 0 < w.re + w.im then ‖w‖ else if w.re + w.im < 0 then -‖w‖ else 0 := by
    ext w
    unfold polF
    split_ifs with h1 h2
    · rw [sign_pos h1]; simp
    · rw [sign_neg h2]; simp
    · rw [le_antisymm (not_lt.1 h1) (not_lt.1 h2), sign_zero]; simp
  rw [h]
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) ?_
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

lemma polF_zero : polF 0 = 0 := by simp [polF]

lemma add_ne_zero_of_quad {w : ℂ} (h : w ∈ quad) (hw : w ≠ 0) : w.re + w.im ≠ 0 := by
  intro h0
  apply hw
  have h1 : 0 ≤ w.re * w.im := h
  have h2 : w.im = -w.re := by linarith
  rw [h2] at h1
  have h3 : w.re = 0 := by nlinarith [sq_nonneg w.re]
  exact Complex.ext h3 (by rw [h2, h3]; simp)

lemma polF_sq {w : ℂ} (h : w ∈ quad) : polF w ^ 2 = ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · rw [hw, polF_zero]; simp
  unfold polF
  rw [mul_pow]
  rcases lt_or_gt_of_ne (add_ne_zero_of_quad h hw) with h1 | h1
  · rw [sign_neg h1]; simp
  · rw [sign_pos h1]; simp

lemma nonneg_of_quad {w : ℂ} (h : w ∈ quad) (h1 : 0 < w.re + w.im) : 0 ≤ w.re ∧ 0 ≤ w.im := by
  have h2 : 0 ≤ w.re * w.im := h
  constructor <;> by_contra h3 <;> rw [not_le] at h3 <;> nlinarith

lemma nonpos_of_quad {w : ℂ} (h : w ∈ quad) (h1 : w.re + w.im < 0) : w.re ≤ 0 ∧ w.im ≤ 0 := by
  have h2 : 0 ≤ w.re * w.im := h
  constructor <;> by_contra h3 <;> rw [not_le] at h3 <;> nlinarith

lemma lipschitz_polF : LipschitzOnWith 2 polF quad := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, dist_eq_norm]
  have hxy := norm_sub_norm_le x y
  have hyx := norm_sub_norm_le y x
  rw [norm_sub_rev] at hyx
  have hn := norm_nonneg (x - y)
  have hmix : ∀ {a b : ℂ}, 0 ≤ a.re ∧ 0 ≤ a.im → b.re ≤ 0 ∧ b.im ≤ 0 →
      ‖a‖ + ‖b‖ ≤ 2 * ‖a - b‖ := by
    intro a b ha hb
    have h1 : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      nlinarith [mul_nonneg ha.1 (neg_nonneg.2 hb.1), mul_nonneg ha.2 (neg_nonneg.2 hb.2)]
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a - b), sq_nonneg (‖a‖ - ‖b‖)]
  have hz : ∀ {a : ℂ}, a ∈ quad → a.re + a.im = 0 → a = 0 := fun h h0 => by
    by_contra h1; exact add_ne_zero_of_quad h h1 h0
  unfold polF
  push_cast
  rcases lt_trichotomy (x.re + x.im) 0 with h1 | h1 | h1 <;>
    rcases lt_trichotomy (y.re + y.im) 0 with h2 | h2 | h2
  · rw [sign_neg h1, sign_neg h2, abs_le]; simp; constructor <;> linarith
  · rw [hz hy h2, sign_neg h1]; simp; linarith [norm_nonneg x]
  · rw [sign_neg h1, sign_pos h2]
    have := hmix (nonneg_of_quad hy h2) (nonpos_of_quad hx h1)
    rw [norm_sub_rev] at this
    rw [abs_le]; simp; constructor <;> linarith [norm_nonneg x, norm_nonneg y]
  · rw [hz hx h1, sign_neg h2]; simp; linarith [norm_nonneg y]
  · rw [hz hx h1, hz hy h2]; simp
  · rw [hz hx h1, sign_pos h2]; simp; linarith [norm_nonneg y]
  · rw [sign_pos h1, sign_neg h2]
    have := hmix (nonneg_of_quad hx h1) (nonpos_of_quad hy h2)
    rw [abs_le]; simp; constructor <;> linarith [norm_nonneg x, norm_nonneg y]
  · rw [hz hy h2, sign_pos h1]; simp; linarith [norm_nonneg x]
  · rw [sign_pos h1, sign_pos h2, abs_le]; simp; constructor <;> linarith

lemma hasFDerivAt_norm_complex {w : ℂ} (hw : w ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖) ((‖w‖⁻¹ : ℝ) • innerSL ℝ w) w := by
  have h1 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
    have := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    rw [two_smul]
    simpa [two_smul] using this
  have hn : ‖w‖ ^ 2 ≠ 0 := by positivity
  have h2 := h1.sqrt hn
  have e : (fun w : ℂ => √(‖w‖ ^ 2)) = fun w : ℂ => ‖w‖ := by
    ext w; exact Real.sqrt_sq (norm_nonneg _)
  rw [e, Real.sqrt_sq (norm_nonneg _)] at h2
  refine h2.congr_fderiv ?_
  rw [smul_smul]
  congr 1
  field_simp

lemma hasFDerivWithinAt_polF {w : ℂ} (h : w ∈ quad) (hw : w ≠ 0) :
    HasFDerivWithinAt polF ((SignType.sign (w.re + w.im) : ℝ) • ((‖w‖⁻¹ : ℝ) • innerSL ℝ w)) quad w := by
  have h0 := add_ne_zero_of_quad h hw
  have h1 := (hasFDerivAt_norm_complex hw).const_mul (SignType.sign (w.re + w.im) : ℝ)
  refine (h1.congr_of_eventuallyEq ?_).hasFDerivWithinAt
  have hc : Continuous fun w : ℂ => w.re + w.im := by fun_prop
  rcases lt_or_gt_of_ne h0 with h2 | h2
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h2)] with x hx
    unfold polF
    rw [sign_neg h2, sign_neg hx]
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h2)] with x hx
    unfold polF
    rw [sign_pos h2, sign_pos hx]

namespace Flow

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν}

/-- The complex function with real part `u` and imaginary part `v`. -/
def cpl (u v : Z → ℝ) (z : Z) : ℂ := ⟨u z, v z⟩

lemma measurable_cpl {u v : Z → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (cpl u v) := by
  have : cpl u v = fun z => (u z : ℂ) + (v z : ℂ) * Complex.I := by
    ext z; exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  fun_prop

lemma enorm_cpl_sq (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ₑ ^ 2 = ‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 := by
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal,
    ← ENNReal.ofReal_add (by positivity) (by positivity), Complex.sq_norm, Complex.normSq_apply,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  congr 1; ring

lemma quot_cpl {u v : Z → ℝ} (hu : Measurable u) (k : ℕ) :
    τ.quot (cpl u v) k = τ.quot u k + τ.quot v k := by
  unfold quot incr
  have hm : Measurable fun z => ‖u (τ.act (step k) z) - u z‖ₑ ^ 2 :=
    ((hu.comp (τ.mp _).measurable).sub hu).eNorm.pow_const 2
  rw [← mul_add, ← lintegral_add_left hm]
  congr 1
  refine lintegral_congr fun z => ?_
  rw [← enorm_cpl_sq]
  rfl

lemma energy_cpl {u v : Z → ℝ} (hu : Measurable u) (hv : Measurable v) :
    τ.energy (cpl u v) = τ.energy u + τ.energy v :=
  tendsto_nhds_unique (τ.tendsto_quot (measurable_cpl hu hv))
    (((τ.tendsto_quot hu).add (τ.tendsto_quot hv)).congr fun k => (quot_cpl hu k).symm)

lemma Reg.cpl {u v : Z → ℝ} (hu : τ.Reg u) (hv : τ.Reg v) : τ.Reg (cpl u v) := by
  refine ⟨measurable_cpl hu.meas hv.meas, ?_, ?_⟩
  · have e : ∫⁻ z, ‖Flow.cpl u v z‖ₑ ^ 2 ∂ν = ∫⁻ z, ‖u z‖ₑ ^ 2 ∂ν + ∫⁻ z, ‖v z‖ₑ ^ 2 ∂ν := by
      rw [← lintegral_add_left (hu.meas.eNorm.pow_const 2)]
      exact lintegral_congr fun z => enorm_cpl_sq _ _
    rw [e]; exact ENNReal.add_ne_top.2 ⟨hu.sq, hv.sq⟩
  · rw [energy_cpl hu.meas hv.meas]; exact ENNReal.add_ne_top.2 ⟨hu.en, hv.en⟩

/-- The derivative of a pair of real functions. -/
lemma Reg.deriv_cpl {u v : Z → ℝ} (hu : τ.Reg u) (hv : τ.Reg v) :
    ∀ᵐ z ∂ν, τ.deriv (Flow.cpl u v) z = ⟨τ.deriv u z, τ.deriv v z⟩ := by
  have h := hu.cpl hv
  have h1 := deriv_comp (S := Set.univ) h (F := fun w : ℂ => w.re) (fun _ => Set.mem_univ _) hu
  have h2 := deriv_comp (S := Set.univ) h (F := fun w : ℂ => w.im) (fun _ => Set.mem_univ _) hv
  filter_upwards [h1, h2] with z a1 a2
  have b1 := a1 Complex.reCLM Complex.reCLM.hasFDerivAt.hasFDerivWithinAt
  have b2 := a2 Complex.imCLM Complex.imCLM.hasFDerivAt.hasFDerivWithinAt
  exact Complex.ext b1.symm b2.symm

/-- `Φ = sgn(u+v) √(u²+v²)`. -/
noncomputable def pol (u v : Z → ℝ) (z : Z) : ℝ := polF (cpl u v z)

lemma Reg.pol {u v : Z → ℝ} (hu : τ.Reg u) (hv : τ.Reg v) (huv : ∀ z, 0 ≤ u z * v z) :
    τ.Reg (pol u v) :=
  (hu.cpl hv).comp measurable_polF (S := quad) huv (by simp [quad]) polF_zero lipschitz_polF

lemma pol_sq {u v : Z → ℝ} (huv : ∀ z, 0 ≤ u z * v z) (z : Z) : pol u v z ^ 2 = u z ^ 2 + v z ^ 2 := by
  unfold pol
  rw [polF_sq (huv z), Complex.sq_norm, Complex.normSq_apply]
  simp only [cpl]; ring

/-- The defect of convexity. -/
noncomputable def defect (τ : Flow Z ν) (u v : Z → ℝ) (z : Z) : ℝ :=
  (u z * τ.deriv v z - v z * τ.deriv u z) ^ 2 / (u z ^ 2 + v z ^ 2)

lemma measurable_defect {u v : Z → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (defect τ u v) := by
  have := measurable_deriv (τ := τ) u
  have := measurable_deriv (τ := τ) v
  unfold defect
  fun_prop

/-- **Lagrange identity** for the derivative of `Φ`. -/
lemma Reg.deriv_pol_sq {u v : Z → ℝ} (hu : τ.Reg u) (hv : τ.Reg v) (huv : ∀ z, 0 ≤ u z * v z) :
    ∀ᵐ z ∂ν, τ.deriv (Flow.pol u v) z ^ 2 + defect τ u v z = τ.deriv u z ^ 2 + τ.deriv v z ^ 2 := by
  have hp := hu.pol hv huv
  have h1 := deriv_comp (S := quad) (hu.cpl hv) (F := polF) huv hp
  filter_upwards [h1, hu.deriv_cpl hv, hp.deriv_eq_zero, (hu.cpl hv).deriv_eq_zero]
    with z a1 a2 a3 a4
  by_cases hw : Flow.cpl u v z = 0
  · have hu0 : u z = 0 := congrArg Complex.re hw
    have hv0 : v z = 0 := congrArg Complex.im hw
    have h3 : τ.deriv (Flow.pol u v) z = 0 := a3 (by unfold Flow.pol; rw [hw, polF_zero])
    have h4 := a4 hw
    rw [a2] at h4
    have h5 : τ.deriv u z = 0 := congrArg Complex.re h4
    have h6 : τ.deriv v z = 0 := congrArg Complex.im h4
    unfold defect
    rw [h3, h5, h6, hu0, hv0]; simp
  · have h3 := a1 _ (hasFDerivWithinAt_polF (huv z) hw)
    have h4 : τ.deriv (Flow.pol u v) z ^ 2
        = (u z * τ.deriv u z + v z * τ.deriv v z) ^ 2 / (u z ^ 2 + v z ^ 2) := by
      have e : Flow.pol u v = polF ∘ Flow.cpl u v := rfl
      rw [e, h3, a2]
      have hn : ‖Flow.cpl u v z‖ ^ 2 = u z ^ 2 + v z ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Flow.cpl]; ring
      have hs : ((SignType.sign ((Flow.cpl u v z).re + (Flow.cpl u v z).im) : ℝ)) ^ 2 = 1 := by
        rcases lt_or_gt_of_ne (add_ne_zero_of_quad (huv z) hw) with h5 | h5
        · rw [sign_neg h5]; simp
        · rw [sign_pos h5]; simp
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [mul_pow, hs, one_mul, mul_pow, inv_pow, hn, Complex.inner]
      simp only [Flow.cpl, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [inv_mul_eq_div]
      congr 1; ring
    have h5 : 0 < u z ^ 2 + v z ^ 2 := by
      have : 0 < ‖Flow.cpl u v z‖ ^ 2 := by have := norm_pos_iff.2 hw; positivity
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      simp only [Flow.cpl] at this
      nlinarith
    rw [h4]
    unfold defect
    field_simp
    ring

lemma enorm_real_sq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]

/-- **The energy of `Φ = sgn(u+v) √(u²+v²)`.** -/
theorem Reg.energy_pol {u v : Z → ℝ} (hu : τ.Reg u) (hv : τ.Reg v) (huv : ∀ z, 0 ≤ u z * v z) :
    τ.energy (Flow.pol u v) + ∫⁻ z, ENNReal.ofReal (defect τ u v z) ∂ν = τ.energy u + τ.energy v := by
  have hd : ∀ z, 0 ≤ defect τ u v z := fun z => by unfold defect; positivity
  rw [← (hu.pol hv huv).lintegral_deriv, ← hu.lintegral_deriv, ← hv.lintegral_deriv,
    ← lintegral_add_left ((measurable_deriv _).eNorm.pow_const 2),
    ← lintegral_add_left ((measurable_deriv _).eNorm.pow_const 2)]
  refine lintegral_congr_ae ?_
  filter_upwards [hu.deriv_pol_sq hv huv] with z hz
  rw [enorm_real_sq, enorm_real_sq, enorm_real_sq, ← ENNReal.ofReal_add (by positivity) (hd z),
    ← ENNReal.ofReal_add (by positivity) (by positivity), hz]

/-! ### Congruence -/

lemma Reg.congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f g : Z → E} (h : τ.Reg f)
    (hg : Measurable g) (hfg : f =ᵐ[ν] g) : τ.Reg g := by
  refine ⟨hg, ?_, ?_⟩
  · have e : ∫⁻ z, ‖g z‖ₑ ^ 2 ∂ν = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν :=
      lintegral_congr_ae (by filter_upwards [hfg] with z hz using by rw [hz])
    rw [e]; exact h.sq
  · rw [← energy_congr_ae τ hfg]; exact h.en

lemma Reg.deriv_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f g : Z → E} (h : τ.Reg f)
    (hg : Measurable g) (hfg : f =ᵐ[ν] g) : τ.deriv f =ᵐ[ν] τ.deriv g := by
  obtain ⟨φ, hφ, h1⟩ := exists_subseq₂ h (h.congr hg hfg)
  have h2 : ∀ᵐ z ∂ν, ∀ k, f (τ.act (step k) z) = g (τ.act (step k) z) :=
    ae_all_iff.2 fun k => (τ.mp (step k)).quasiMeasurePreserving.ae hfg
  filter_upwards [h1, hfg, h2] with z a1 a2 a3
  refine tendsto_nhds_unique a1.1 (a1.2.congr fun n => ?_)
  unfold dq
  rw [a2, a3]

end Flow

end GCOT
