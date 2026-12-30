import GCOT.CubeIBP
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# The Poincaré inequality on a cube, by Fourier series on the torus of the double size

`∫_Q |f - f̄|² ≤ (ℓ/π)² ∫_Q |∇f|²` for a cube `Q` with the side `ℓ`; the gradient is given by the weak equation tested
against trigonometric products.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- The normalized Haar measure on the circle. -/
noncomputable local instance instCirc : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### The folding map -/

lemma haar_closedBall (ε : ℝ) : (volume : Measure UnitAddCircle) (Metric.closedBall 0 ε) = ENNReal.ofReal (min 1 (2 * ε)) := by
  have h := AddCircle.volume_closedBall (T := 1) (x := 0) ε
  rw [AddCircle.volume_eq_smul_haarAddCircle] at h
  simp only [ENNReal.ofReal_one, one_smul] at h
  exact h

lemma fold_mp (a : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    MeasurePreserving (fun u : UnitAddCircle => a + 2 * ℓ * ‖u‖) volume ((ENNReal.ofReal ℓ)⁻¹ • volume.restrict (Ioo a (a + ℓ))) := by
  have hm : Measurable fun u : UnitAddCircle => a + 2 * ℓ * ‖u‖ := by fun_prop
  refine ⟨hm, ?_⟩
  have : IsFiniteMeasure (Measure.map (fun u : UnitAddCircle => a + 2 * ℓ * ‖u‖) volume) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Iic _ _ fun b => ?_
  rw [Measure.map_apply hm measurableSet_Iic, smul_apply, Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  have e1 : (fun u : UnitAddCircle => a + 2 * ℓ * ‖u‖) ⁻¹' Iic b = Metric.closedBall 0 ((b - a) / (2 * ℓ)) := by
    ext u
    simp only [mem_preimage, mem_Iic, Metric.mem_closedBall, dist_zero_right]
    rw [le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [e1, haar_closedBall]
  have e2 : volume (Iic b ∩ Ioc a (a + ℓ)) = ENNReal.ofReal (min ℓ (b - a)) := by
    have h1 : (Iic b ∩ Ioc a (a + ℓ) : Set ℝ) = Ioc a (min b (a + ℓ)) := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
    rw [h1, Real.volume_Ioc]
    congr 1
    rcases le_total b (a + ℓ) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith)]
    · rw [min_eq_right h, min_eq_left (by linarith)]; ring
  rw [e2, ← ENNReal.ofReal_inv_of_pos hℓ, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_min_of_nonneg _ _ (inv_nonneg.2 hℓ.le), inv_mul_cancel₀ hℓ.ne']
  congr 1
  field_simp

variable {d : ℕ}

/-- The folding map of the torus onto the cube. -/
noncomputable def foldT (a : X d) (ℓ : ℝ) (θ : UnitAddTorus (Fin d)) : X d := WithLp.toLp 2 fun c => a c + 2 * ℓ * ‖θ c‖

lemma foldT_mp (a : X d) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    MeasurePreserving (foldT a ℓ) volume (((ENNReal.ofReal ℓ)⁻¹) ^ d • volume.restrict (cube a ℓ)) := by
  have hc : (ENNReal.ofReal ℓ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hℓ).ne'
  have hfin : ∀ c, IsFiniteMeasure ((ENNReal.ofReal ℓ)⁻¹ • (volume : Measure ℝ).restrict (Ioo (a c) (a c + ℓ))) := fun c => Measure.smul_finite _ hc
  have h1 := measurePreserving_pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) _ fun c => fold_mp (a c) hℓ
  have e1 : (Measure.pi fun c : Fin d => (ENNReal.ofReal ℓ)⁻¹ • (volume : Measure ℝ).restrict (Ioo (a c) (a c + ℓ)))
      = ((ENNReal.ofReal ℓ)⁻¹) ^ d • (volume : Measure (Fin d → ℝ)).restrict (univ.pi fun c => Ioo (a c) (a c + ℓ)) := by
    refine (Measure.pi_eq fun s hs => ?_)
    rw [smul_apply, volume_pi, Measure.restrict_pi_pi, Measure.pi_pi, smul_eq_mul]
    simp_rw [smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e1] at h1
  have h2 := (PiLp.volume_preserving_toLp (Fin d)).restrict_preimage (measurableSet_cube a ℓ)
  have e3 : (WithLp.toLp 2 : (Fin d → ℝ) → X d) ⁻¹' cube a ℓ = univ.pi fun c => Ioo (a c) (a c + ℓ) := by
    ext y; simp [cube]
  rw [e3] at h2
  exact (h2.smul_measure _).comp h1

/-! ### The characters and the reflections -/

/-- The sign of a point of the circle. -/
noncomputable def sgC (u : UnitAddCircle) : ℝ := Real.sign (AddCircle.fourier 1 u : ℂ).im

lemma measurable_sgC : Measurable sgC := by
  have : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
  exact this.comp (Complex.measurable_im.comp (ContinuousMap.continuous _).measurable)

lemma abs_sgC_le (u : UnitAddCircle) : |sgC u| ≤ 1 := by
  unfold sgC Real.sign; split_ifs <;> simp

lemma sgC_neg (u : UnitAddCircle) : sgC (-u) = - sgC u := by
  unfold sgC
  have : (AddCircle.fourier 1 (-u) : ℂ) = (starRingEnd ℂ) (AddCircle.fourier 1 u) := by
    rw [← AddCircle.fourier_neg, AddCircle.fourier_apply, AddCircle.fourier_apply]; simp
  rw [this, Complex.conj_im, Real.sign_neg]

lemma exists_rep (u : UnitAddCircle) : ∃ t : ℝ, (t : UnitAddCircle) = u ∧ -(1 / 2) < t ∧ t ≤ 1 / 2 ∧ ‖u‖ = |t| ∧
    ∀ k : ℤ, (AddCircle.fourier k u : ℂ) = Real.cos (2 * Real.pi * k * t) + Real.sin (2 * Real.pi * k * t) * Complex.I := by
  obtain ⟨⟨t, ht⟩, htu⟩ := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2))).symm.surjective u
  have hu : (t : UnitAddCircle) = u := htu
  have h2 : t ≤ 1 / 2 := by have := ht.2; linarith
  refine ⟨t, hu, ht.1, h2, ?_, fun k => ?_⟩
  · rw [← hu]
    refine (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 ?_
    rw [abs_one, abs_le]; exact ⟨by linarith [ht.1], h2⟩
  · rw [← hu, AddCircle.fourier_coe_apply]
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    congr 1; push_cast; ring

lemma sgC_cases (u : UnitAddCircle) (k : ℤ) : (AddCircle.fourier k u : ℂ) = Real.cos (2 * Real.pi * k * ‖u‖) + sgC u * Real.sin (2 * Real.pi * k * ‖u‖) * Complex.I
    ∧ sgC u * sgC u * Real.sin (2 * Real.pi * k * ‖u‖) = Real.sin (2 * Real.pi * k * ‖u‖) := by
  obtain ⟨t, -, h1, h2, h3, h4⟩ := exists_rep u
  have hs : sgC u = Real.sign (Real.sin (2 * Real.pi * t)) := by
    unfold sgC; rw [h4 1]; congr 1
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re]; simp
  have hpi := Real.pi_pos
  rw [h4 k, h3, hs]
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hneg : Real.sin (2 * Real.pi * t) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    rw [Real.sign_of_neg hneg, abs_of_neg ht]
    have e : 2 * Real.pi * k * -t = -(2 * Real.pi * k * t) := by ring
    rw [e, Real.cos_neg, Real.sin_neg]
    constructor
    · push_cast; ring
    · ring
  · subst ht; simp
  · rw [abs_of_pos ht]
    rcases h2.lt_or_eq with h | h
    · have hpos : 0 < Real.sin (2 * Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
      rw [Real.sign_of_pos hpos]
      constructor
      · push_cast; ring
      · ring
    · have e : 2 * Real.pi * k * t = k * Real.pi := by rw [h]; ring
      rw [e, Real.sin_int_mul_pi]; simp

lemma fourier_eq (k : ℤ) (u : UnitAddCircle) :
    (AddCircle.fourier k u : ℂ) = Real.cos (2 * Real.pi * k * ‖u‖) + sgC u * Real.sin (2 * Real.pi * k * ‖u‖) * Complex.I := (sgC_cases u k).1

lemma sgC_mul_sq (k : ℤ) (u : UnitAddCircle) : sgC u * sgC u * Real.sin (2 * Real.pi * k * ‖u‖) = Real.sin (2 * Real.pi * k * ‖u‖) := (sgC_cases u k).2

/-- The reflection of one circle. -/
def flip1 (b : Bool) (u : UnitAddCircle) : UnitAddCircle := if b then -u else u

/-- The reflections of the torus. -/
def flipT (σ : Fin d → Bool) (θ : UnitAddTorus (Fin d)) : UnitAddTorus (Fin d) := fun c => flip1 (σ c) (θ c)

lemma flip1_mp (b : Bool) : MeasurePreserving (flip1 b) (volume : Measure UnitAddCircle) volume := by
  unfold flip1
  cases b
  · simpa using! MeasurePreserving.id (volume : Measure UnitAddCircle)
  · simpa using Measure.measurePreserving_neg (volume : Measure UnitAddCircle)

lemma flipT_mp (σ : Fin d → Bool) : MeasurePreserving (flipT σ) (volume : Measure (UnitAddTorus (Fin d))) volume :=
  measurePreserving_pi _ _ fun c => flip1_mp (σ c)

lemma norm_flip1 (b : Bool) (u : UnitAddCircle) : ‖flip1 b u‖ = ‖u‖ := by unfold flip1; split_ifs <;> simp

lemma foldT_flip (a : X d) (ℓ : ℝ) (σ : Fin d → Bool) (θ : UnitAddTorus (Fin d)) : foldT a ℓ (flipT σ θ) = foldT a ℓ θ := by
  unfold foldT flipT; simp_rw [norm_flip1]

/-- Averaging over the reflections. -/
lemma integral_flip {H : Fin d → UnitAddCircle → ℂ} (hH : ∀ c, Continuous (H c)) {η : Fin d → Bool → ℂ} {G : UnitAddTorus (Fin d) → ℂ}
    (hGm : Measurable G) (hG : ∀ σ θ, G (flipT σ θ) = (∏ c, η c (σ c)) * G θ) (hGi : Integrable G) :
    ∫ θ, (∏ c, H c (θ c)) * G θ = ∫ θ, (∏ c, ((2 : ℂ)⁻¹ * ∑ b, η c b * H c (flip1 b (θ c)))) * G θ := by
  have hfm : ∀ b, Continuous (flip1 b) := fun b => by unfold flip1; cases b <;> simp <;> fun_prop
  have hcont : Continuous fun θ : UnitAddTorus (Fin d) => ∏ c, H c (θ c) := continuous_finsetProd _ fun c _ => (hH c).comp (continuous_apply c)
  have key : ∀ σ : Fin d → Bool, ∫ θ, (∏ c, H c (θ c)) * G θ = ∫ θ, (∏ c, η c (σ c) * H c (flip1 (σ c) (θ c))) * G θ := fun σ => by
    conv_lhs => rw [← (flipT_mp σ).map_eq]
    rw [integral_map (f := fun θ => (∏ c, H c (θ c)) * G θ) (flipT_mp σ).measurable.aemeasurable (hcont.measurable.fun_mul hGm).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    show (∏ c, H c (flipT σ θ c)) * G (flipT σ θ) = _
    rw [hG]; simp only [Finset.prod_mul_distrib]; unfold flipT; ring
  have hi : ∀ σ ∈ (Finset.univ : Finset (Fin d → Bool)), Integrable fun θ : UnitAddTorus (Fin d) => (∏ c, η c (σ c) * H c (flip1 (σ c) (θ c))) * G θ := fun σ _ => by
    have hc : Continuous fun θ : UnitAddTorus (Fin d) => ∏ c, η c (σ c) * H c (flip1 (σ c) (θ c)) :=
      continuous_finsetProd _ fun c _ => continuous_const.mul ((hH c).comp ((hfm _).comp (continuous_apply c)))
    obtain ⟨K, hK⟩ := (isCompact_range hc).isBounded.exists_norm_le
    exact hGi.bdd_mul (c := K) hc.measurable.aestronglyMeasurable (Eventually.of_forall fun θ => hK _ (mem_range_self θ))
  have h2 : (2 : ℂ) ^ d * ∫ θ, (∏ c, H c (θ c)) * G θ = ∫ θ, (∏ c, ∑ b, η c b * H c (flip1 b (θ c))) * G θ := by
    have : ∀ θ : UnitAddTorus (Fin d), (∏ c, ∑ b, η c b * H c (flip1 b (θ c))) * G θ = ∑ σ : Fin d → Bool, (∏ c, η c (σ c) * H c (flip1 (σ c) (θ c))) * G θ := fun θ => by
      rw [Fintype.prod_sum, Finset.sum_mul]
    simp_rw [this]
    rw [integral_finsetSum _ hi, ← Finset.sum_congr rfl fun σ _ => key σ, Finset.sum_const, Finset.card_univ]
    simp
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  rw [integral_const_mul, ← h2, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]

/-! ### The Fourier coefficients -/

/-- The frequencies of the cube. -/
noncomputable def kapT (ℓ : ℝ) (k : Fin d → ℤ) (c : Fin d) : ℝ := Real.pi * k c / ℓ

lemma kapT_fold (a : X d) {ℓ : ℝ} (hℓ : 0 < ℓ) (k : Fin d → ℤ) (θ : UnitAddTorus (Fin d)) (c : Fin d) :
    kapT ℓ k c * (foldT a ℓ θ c - a c) = 2 * Real.pi * k c * ‖θ c‖ := by
  unfold kapT foldT
  show Real.pi * k c / ℓ * (a c + 2 * ℓ * ‖θ c‖ - a c) = _
  rw [add_sub_cancel_left]; field_simp

lemma conj_fourier_even (k : ℤ) (u : UnitAddCircle) :
    (2 : ℂ)⁻¹ * ∑ b : Bool, 1 * (AddCircle.fourier (-k) (flip1 b u) : ℂ) = Real.cos (2 * Real.pi * k * ‖u‖) := by
  simp only [Fintype.sum_bool, flip1, ite_true, Bool.false_eq_true, ite_false, fourier_eq, norm_neg, sgC_neg]
  have e : 2 * Real.pi * ((-k : ℤ) : ℝ) * ‖u‖ = -(2 * Real.pi * k * ‖u‖) := by push_cast; ring
  rw [e, Real.cos_neg, Real.sin_neg]
  push_cast; ring

lemma conj_fourier_odd (k : ℤ) (u : UnitAddCircle) :
    (2 : ℂ)⁻¹ * ∑ b : Bool, (if b then -1 else 1) * (AddCircle.fourier (-k) (flip1 b u) : ℂ) = -Complex.I * (sgC u * Real.sin (2 * Real.pi * k * ‖u‖)) := by
  simp only [Fintype.sum_bool, flip1, ite_true, Bool.false_eq_true, ite_false, fourier_eq, norm_neg, sgC_neg]
  have e : 2 * Real.pi * ((-k : ℤ) : ℝ) * ‖u‖ = -(2 * Real.pi * k * ‖u‖) := by push_cast; ring
  rw [e, Real.cos_neg, Real.sin_neg]
  push_cast; ring

lemma coeff_even (a : X d) {ℓ : ℝ} (hℓ : 0 < ℓ) {f : X d → ℂ} (hf : Measurable f) (hfi : Integrable fun θ => f (foldT a ℓ θ)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun θ => f (foldT a ℓ θ)) k = ∫ θ, (cosP (kapT ℓ k) a (foldT a ℓ θ) : ℂ) * f (foldT a ℓ θ) := by
  have h := integral_flip (H := fun c u => (AddCircle.fourier (-k c) u : ℂ)) (fun c => ContinuousMap.continuous _) (η := fun _ _ => 1)
    (G := fun θ => f (foldT a ℓ θ)) (hf.comp (foldT_mp a hℓ).measurable) (fun σ θ => by simp [foldT_flip]) hfi
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    show (∏ c, _) * _ = _
    congr 1
    unfold cosP
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [kapT_fold a hℓ]; exact conj_fourier_even (k c) (θ c)

lemma coeff_odd (a : X d) {ℓ : ℝ} (hℓ : 0 < ℓ) {f : X d → ℂ} (hf : Measurable f) (c : Fin d) (hfi : Integrable fun θ => (sgC (θ c) : ℂ) * f (foldT a ℓ θ)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun θ => (sgC (θ c) : ℂ) * f (foldT a ℓ θ)) k = -Complex.I * ∫ θ, (sinP (kapT ℓ k) a c (foldT a ℓ θ) : ℂ) * f (foldT a ℓ θ) := by
  have hprod : ∀ σ : Fin d → Bool, ∏ c', (if c' = c then (if σ c' then (-1 : ℂ) else 1) else 1) = if σ c then -1 else 1 := fun σ => by
    rw [Finset.prod_ite_eq' Finset.univ c]; simp
  have h := integral_flip (H := fun c u => (AddCircle.fourier (-k c) u : ℂ)) (fun c => ContinuousMap.continuous _)
    (η := fun c' b => if c' = c then (if b then -1 else 1) else 1)
    (G := fun θ => (sgC (θ c) : ℂ) * f (foldT a ℓ θ))
    ((Complex.measurable_ofReal.comp (measurable_sgC.comp (measurable_pi_apply c))).mul (hf.comp (foldT_mp a hℓ).measurable)) (fun σ θ => by
      rw [hprod, foldT_flip]
      unfold flipT flip1
      by_cases hs : σ c <;> simp [hs, sgC_neg]) hfi
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    show (∏ c', _) * _ = _
    beta_reduce
    unfold sinP
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    have e1 : ∏ c' ∈ Finset.univ.erase c, ((2 : ℂ)⁻¹ * ∑ b : Bool, (if c' = c then (if b then (-1 : ℂ) else 1) else 1) * (AddCircle.fourier (-k c') (flip1 b (θ c')) : ℂ))
        = ∏ c' ∈ Finset.univ.erase c, ((Real.cos (kapT ℓ k c' * (foldT a ℓ θ c' - a c')) : ℝ) : ℂ) := by
      refine Finset.prod_congr rfl fun c' hc' => ?_
      rw [kapT_fold a hℓ, ← conj_fourier_even (k c') (θ c')]
      simp only [Finset.ne_of_mem_erase hc', ite_false]
    have e2 := conj_fourier_odd (k c) (θ c)
    have e3 : ((sgC (θ c) : ℝ) : ℂ) * sgC (θ c) * Real.sin (2 * Real.pi * k c * ‖θ c‖) = Real.sin (2 * Real.pi * k c * ‖θ c‖) := by
      exact_mod_cast sgC_mul_sq (k c) (θ c)
    simp only [ite_true] at e2 ⊢
    rw [e1, e2, kapT_fold a hℓ]
    calc _ = -Complex.I * (((sgC (θ c) : ℝ) : ℂ) * sgC (θ c) * Real.sin (2 * Real.pi * k c * ‖θ c‖)) * (∏ c' ∈ Finset.univ.erase c, ((Real.cos (kapT ℓ k c' * (foldT a ℓ θ c' - a c')) : ℝ) : ℂ)) * f (foldT a ℓ θ) := by ring
      _ = _ := by rw [e3]; ring

/-- Parseval's identity for the Lebesgue integral. -/
lemma parseval {g : UnitAddTorus (Fin d) → ℂ} (hg : MemLp g 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ∑' k, ‖UnitAddTorus.mFourierCoeff g k‖ₑ ^ 2 = ∫⁻ θ, ‖g θ‖ₑ ^ 2 := by
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (hg.toLp g)
  have h1 : ∀ k, UnitAddTorus.mFourierCoeff (hg.toLp g) k = UnitAddTorus.mFourierCoeff g k := fun k => by
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with θ hθ; rw [hθ]
  simp_rw [h1] at h
  have h2 : ∫ θ, ‖(hg.toLp g) θ‖ ^ 2 = ∫ θ, ‖g θ‖ ^ 2 := integral_congr_ae (by filter_upwards [hg.coeFn_toLp] with θ hθ; rw [hθ])
  rw [h2] at h
  have hi : Integrable fun θ => ‖g θ‖ ^ 2 := hg.integrable_norm_pow two_ne_zero
  have e : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable, h.tsum_eq, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity)]

/-- **The Poincaré inequality on the cube**, with the sharp constant. -/
theorem cube_poincare (a : X d) {ℓ : ℝ} (hℓ : 0 < ℓ) {f : X d → ℂ} {E : Fin d → X d → ℂ} (hf : Measurable f) (hE : ∀ c, Measurable (E c))
    (hf2 : ∫⁻ x in cube a ℓ, ‖f x‖ₑ ^ 2 ≠ ∞) (hE2 : ∀ c, ∫⁻ x in cube a ℓ, ‖E c x‖ₑ ^ 2 ≠ ∞) (hmean : ∫ x in cube a ℓ, f x = 0)
    (hweak : ∀ (k : Fin d → ℤ) (c : Fin d), ∫ x in cube a ℓ, (sinP (kapT ℓ k) a c x : ℂ) * E c x = - (kapT ℓ k c : ℂ) * ∫ x in cube a ℓ, (cosP (kapT ℓ k) a x : ℂ) * f x) :
    ENNReal.ofReal ((Real.pi / ℓ) ^ 2) * ∫⁻ x in cube a ℓ, ‖f x‖ₑ ^ 2 ≤ ∑ c, ∫⁻ x in cube a ℓ, ‖E c x‖ₑ ^ 2 := by
  have hmp := foldT_mp a hℓ
  set C : ℝ≥0∞ := ((ENNReal.ofReal ℓ)⁻¹) ^ d with hC
  have hC0 : C ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
  have hCt : C ≠ ∞ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hℓ).ne')
  -- transfer of integrals
  have T1 : ∀ {F : X d → ℝ≥0∞}, Measurable F → ∫⁻ θ, F (foldT a ℓ θ) = C * ∫⁻ x in cube a ℓ, F x := fun {F} hF => by
    rw [hmp.lintegral_comp hF, lintegral_smul_measure, smul_eq_mul]
  have T2 : ∀ {F : X d → ℂ}, Measurable F → ∫ θ, F (foldT a ℓ θ) = C.toReal * ∫ x in cube a ℓ, F x := fun {F} hF => by
    rw [← integral_map (φ := foldT a ℓ) (f := F) hmp.measurable.aemeasurable hF.aestronglyMeasurable, hmp.map_eq, integral_smul_measure, Complex.real_smul]
  have Lf : MemLp (fun θ => f (foldT a ℓ θ)) 2 (volume : Measure (UnitAddTorus (Fin d))) := Flow.memLp_two (hf.comp hmp.measurable) (by
    rw [T1 (F := fun x => ‖f x‖ₑ ^ 2) (by fun_prop)]; exact ENNReal.mul_ne_top hCt hf2)
  have hsm : ∀ c, Measurable fun θ : UnitAddTorus (Fin d) => (sgC (θ c) : ℂ) * E c (foldT a ℓ θ) := fun c =>
    (Complex.measurable_ofReal.comp (measurable_sgC.comp (measurable_pi_apply c))).mul ((hE c).comp hmp.measurable)
  have hsle : ∀ c, ∫⁻ θ : UnitAddTorus (Fin d), ‖(sgC (θ c) : ℂ) * E c (foldT a ℓ θ)‖ₑ ^ 2 ≤ C * ∫⁻ x in cube a ℓ, ‖E c x‖ₑ ^ 2 := fun c => by
    rw [← T1 (F := fun x => ‖E c x‖ₑ ^ 2) (by have := hE c; fun_prop)]
    refine lintegral_mono fun θ => ?_
    have h1 : ‖((sgC (θ c) : ℝ) : ℂ)‖ₑ ≤ 1 := by
      rw [enorm_ofReal', Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (abs_sgC_le _)
    show ‖(sgC (θ c) : ℂ) * E c (foldT a ℓ θ)‖ₑ ^ 2 ≤ ‖E c (foldT a ℓ θ)‖ₑ ^ 2
    rw [eNorm_mul]
    exact pow_le_pow_left₀ bot_le (mul_le_of_le_one_left bot_le h1) 2
  have LE : ∀ c, MemLp (fun θ => (sgC (θ c) : ℂ) * E c (foldT a ℓ θ)) 2 (volume : Measure (UnitAddTorus (Fin d))) := fun c =>
    Flow.memLp_two (hsm c) (ne_top_of_le_ne_top (ENNReal.mul_ne_top hCt (hE2 c)) (hsle c))
  have hcm : ∀ k, Measurable fun x : X d => (cosP (kapT ℓ k) a x : ℂ) := fun k => by unfold cosP; fun_prop
  have hsinm : ∀ k c, Measurable fun x : X d => (sinP (kapT ℓ k) a c x : ℂ) := fun k c => by unfold sinP; fun_prop
  -- the relation of the coefficients
  have hco : ∀ k c, UnitAddTorus.mFourierCoeff (fun θ => (sgC (θ c) : ℂ) * E c (foldT a ℓ θ)) k
      = Complex.I * (kapT ℓ k c : ℂ) * UnitAddTorus.mFourierCoeff (fun θ => f (foldT a ℓ θ)) k := fun k c => by
    rw [coeff_odd a hℓ (hE c) c ((LE c).integrable one_le_two) k, coeff_even a hℓ hf (Lf.integrable one_le_two) k,
      T2 (F := fun x => (sinP (kapT ℓ k) a c x : ℂ) * E c x) ((hsinm k c).mul (hE c)), T2 (F := fun x => (cosP (kapT ℓ k) a x : ℂ) * f x) ((hcm k).mul hf), hweak]
    ring
  have hzero : UnitAddTorus.mFourierCoeff (fun θ => f (foldT a ℓ θ)) (0 : Fin d → ℤ) = 0 := by
    rw [coeff_even a hℓ hf (Lf.integrable one_le_two), T2 (F := fun x => (cosP (kapT ℓ 0) a x : ℂ) * f x) ((hcm 0).mul hf)]
    have : ∀ x : X d, (cosP (kapT ℓ 0) a x : ℂ) * f x = f x := fun x => by simp [cosP, kapT]
    simp_rw [this]; rw [hmean, mul_zero]
  have hsq : ∀ k c, ‖UnitAddTorus.mFourierCoeff (fun θ => (sgC (θ c) : ℂ) * E c (foldT a ℓ θ)) k‖ₑ ^ 2
      = ENNReal.ofReal (kapT ℓ k c ^ 2) * ‖UnitAddTorus.mFourierCoeff (fun θ => f (foldT a ℓ θ)) k‖ₑ ^ 2 := fun k c => by
    rw [hco, eNorm_mul, eNorm_mul, mul_pow, mul_pow, enorm_ofReal', Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
    rw [this, one_pow, one_mul]
  have key : ∀ k : Fin d → ℤ, ENNReal.ofReal ((Real.pi / ℓ) ^ 2) * ‖UnitAddTorus.mFourierCoeff (fun θ => f (foldT a ℓ θ)) k‖ₑ ^ 2
      ≤ ∑ c, ‖UnitAddTorus.mFourierCoeff (fun θ => (sgC (θ c) : ℂ) * E c (foldT a ℓ θ)) k‖ₑ ^ 2 := fun k => by
    by_cases hk : k = 0
    · rw [hk, hzero]; simp
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hk
    refine le_trans ?_ (Finset.single_le_sum (f := fun c => ‖UnitAddTorus.mFourierCoeff (fun θ => (sgC (θ c) : ℂ) * E c (foldT a ℓ θ)) k‖ₑ ^ 2) (fun _ _ => bot_le) (Finset.mem_univ c))
    rw [hsq]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h1 : (1 : ℝ) ≤ (k c : ℝ) ^ 2 := by
      have hc' : k c ≠ 0 := hc
      have : (0 : ℤ) < k c ^ 2 := by positivity
      have : (1 : ℤ) ≤ k c ^ 2 := this
      exact_mod_cast this
    have h2 : kapT ℓ k c ^ 2 = (Real.pi / ℓ) ^ 2 * (k c : ℝ) ^ 2 := by unfold kapT; ring
    rw [h2]; exact le_mul_of_one_le_right (by positivity) h1
  have hfin : C * (ENNReal.ofReal ((Real.pi / ℓ) ^ 2) * ∫⁻ x in cube a ℓ, ‖f x‖ₑ ^ 2) ≤ C * ∑ c, ∫⁻ x in cube a ℓ, ‖E c x‖ₑ ^ 2 := by
    calc _ = ENNReal.ofReal ((Real.pi / ℓ) ^ 2) * ∫⁻ θ, ‖f (foldT a ℓ θ)‖ₑ ^ 2 := by
          rw [T1 (F := fun x => ‖f x‖ₑ ^ 2) (by fun_prop)]; ring
      _ = ∑' k, ENNReal.ofReal ((Real.pi / ℓ) ^ 2) * ‖UnitAddTorus.mFourierCoeff (fun θ => f (foldT a ℓ θ)) k‖ₑ ^ 2 := by
          rw [← parseval Lf, ENNReal.tsum_mul_left]
      _ ≤ ∑' k, ∑ c, ‖UnitAddTorus.mFourierCoeff (fun θ => (sgC (θ c) : ℂ) * E c (foldT a ℓ θ)) k‖ₑ ^ 2 := tsum_le_tsum key
      _ = ∑ c, ∑' k, ‖UnitAddTorus.mFourierCoeff (fun θ => (sgC (θ c) : ℂ) * E c (foldT a ℓ θ)) k‖ₑ ^ 2 := Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
      _ ≤ ∑ c, C * ∫⁻ x in cube a ℓ, ‖E c x‖ₑ ^ 2 := Finset.sum_le_sum fun c _ => by rw [parseval (LE c)]; exact hsle c
      _ = _ := by rw [Finset.mul_sum]
  exact (ENNReal.mul_le_mul_iff_right hC0 hCt).1 hfin

lemma volume_cube_ne_top (a : X d) {ℓ : ℝ} (hℓ : 0 < ℓ) : volume (cube a ℓ) ≠ ∞ := by
  have h := foldT_mp a hℓ
  have : (((ENNReal.ofReal ℓ)⁻¹) ^ d • volume.restrict (cube a ℓ)) univ ≠ ∞ := by
    rw [← h.map_eq, Measure.map_apply h.measurable MeasurableSet.univ]; exact measure_ne_top _ _
  rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at this
  intro h0
  rw [h0, ENNReal.mul_top (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top))] at this
  exact this rfl

end GCOT
