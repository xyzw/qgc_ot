import GCOT.RatioRotation

/-!
# Energy of signed-ratio rotations

Integrate the pointwise expansion along a single flow. Since the energy at
unit parameter is finite, this also controls the quadratic remainder.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace GCOT.Ratio

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν} {f : Z → ℂ}
  {a b : ℝ}

private lemma integrable_sq (hf : τ.Reg f) :
    Integrable (fun x => ‖τ.deriv f x‖^2) ν := by
  have h := (integrable_toReal_iff (f := fun x => ‖τ.deriv f x‖ₑ^2)
    (((Flow.measurable_deriv _).eNorm.pow_const _).aemeasurable)
    (Eventually.of_forall (fun x => by finiteness))).mpr (hf.lintegral_deriv ▸ hf.en)
  simpa only [Flow.enorm_sq_eq_ofReal, ENNReal.toReal_ofReal (sq_nonneg _)] using h

private lemma integral_sq (hf : τ.Reg f) :
    ∫ x, ‖τ.deriv f x‖^2 ∂ν = (τ.energy f).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => sq_nonneg _))
    (integrable_sq hf).aestronglyMeasurable, ← hf.lintegral_deriv]
  simp only [Flow.enorm_sq_eq_ofReal]

lemma interval_nonneg (a b : ℝ) (z d : ℂ) : 0 ≤ interval a b z d := by
  unfold interval; split <;> positivity

private lemma interval_bound (a b : ℝ) (z d : ℂ) :
    ‖interval a b z d‖ ≤ (1+|a|+|b|)^2 * ‖d‖^2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (interval_nonneg _ _ _ _)]
  unfold interval
  split
  · rename_i h
    have hs : |z.im/z.re| ≤ |a|+|b| := by
      refine abs_le.mpr ⟨?_,?_⟩
      · linarith [neg_abs_le a, abs_nonneg b, h.2.1]
      · linarith [le_abs_self b, abs_nonneg a, h.2.2]
    rw [← mul_pow, ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold tangent
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, add_assoc, add_mul, one_mul]
    exact add_le_add (Complex.abs_im_le_norm _) (mul_le_mul hs (Complex.abs_re_le_norm _)
      (abs_nonneg _) (by positivity))
  · positivity

lemma interval_integrable (hf : τ.Reg f) (a b : ℝ) :
    Integrable (fun x => interval a b (f x) (τ.deriv f x)) ν := by
  refine ((integrable_sq hf).const_mul ((1+|a|+|b|)^2)).mono' ?_
    (Eventually.of_forall (fun _ => interval_bound _ _ _ _))
  have hm := hf.meas
  have hd := Flow.measurable_deriv (τ := τ) f
  apply Measurable.aestronglyMeasurable
  unfold interval tangent
  have hr : Measurable (fun x => (f x).re) := Complex.continuous_re.measurable.comp hm
  have hs : Measurable (fun x => (f x).im / (f x).re) :=
    (Complex.continuous_im.measurable.comp hm).div hr
  exact Measurable.ite ((hr (measurableSet_singleton (0:ℝ))).compl.inter
    ((measurableSet_lt measurable_const hs).inter (measurableSet_lt hs measurable_const)))
    (by fun_prop) measurable_const

def mass (τ : Flow Z ν) (f : Z → ℂ) (a b : ℝ) :=
  ∫ x, interval a b (f x) (τ.deriv f x) ∂ν

def remainder (τ : Flow Z ν) (f : Z → ℂ) (a b : ℝ) :=
  ∫ x, quadratic a b (f x) (τ.deriv f x) ∂ν

private lemma quadratic_integrable (hf : τ.Reg f) (hab : a < b) :
    Integrable (fun x => quadratic a b (f x) (τ.deriv f x)) ν := by
  have hm := ((interval_integrable hf a b).const_mul ((b-a)⁻¹)).sub
    (interval_integrable hf 0 1)
  refine ((integrable_sq (turn_reg hf hab 1)).sub
    ((integrable_sq hf).add (hm.const_mul 2))).congr ?_
  filter_upwards [expansion hf hab 1] with x hx
  simp only [Pi.sub_apply, Pi.add_apply, hx]
  ring

lemma energy_turn (hf : τ.Reg f) (hab : a < b) (t : ℝ) :
    (τ.energy (turn a b t ∘ f)).toReal = (τ.energy f).toReal +
      2*t * ((b-a)⁻¹ * mass τ f a b - mass τ f 0 1) + t^2 * remainder τ f a b := by
  have hm := ((interval_integrable hf a b).const_mul ((b-a)⁻¹)).sub
    (interval_integrable hf 0 1)
  change Integrable (fun x => (b-a)⁻¹ * interval a b (f x) (τ.deriv f x) -
    interval 0 1 (f x) (τ.deriv f x)) ν at hm
  have hsum : Integrable (fun x => ‖τ.deriv f x‖^2 +
      2*t * ((b-a)⁻¹ * interval a b (f x) (τ.deriv f x) - interval 0 1 (f x) (τ.deriv f x))) ν :=
    (integrable_sq hf).add (hm.const_mul (2*t))
  rw [← integral_sq (turn_reg hf hab t), integral_congr_ae (expansion hf hab t),
    integral_add hsum
      ((quadratic_integrable hf hab).const_mul (t^2)),
    integral_add (integrable_sq hf) (hm.const_mul (2*t)),
    integral_sq hf, integral_const_mul,
    integral_sub ((interval_integrable hf a b).const_mul ((b-a)⁻¹)) (interval_integrable hf 0 1),
    integral_const_mul, integral_const_mul]
  rfl

end GCOT.Ratio
