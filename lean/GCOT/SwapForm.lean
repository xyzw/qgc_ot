import GCOT.Mult

/-!
# Weighted quadratic forms for the two-sector variation

Use the real inner product on complex wave functions. Nonnegative potentials
may take the value infinity, so finiteness is established before taking real parts.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

noncomputable section
namespace GCOT.Swap

section weighted

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {O : Z → ℝ≥0∞} {f g : Z → ℂ}

lemma weighted_square (hO : Measurable O) (hf : Measurable f)
    (h₁ : ∫⁻ z, O z * ‖f z‖ₑ ^ 2 ∂ν ≠ ∞) :
    Integrable (fun z => (O z).toReal * ‖f z‖ ^ 2) ν ∧
    (∫ z, (O z).toReal * ‖f z‖ ^ 2 ∂ν) = (∫⁻ z, O z * ‖f z‖ₑ ^ 2 ∂ν).toReal := by
  have hm := hO.fun_mul (hf.eNorm.pow_const 2)
  have ha := ae_lt_top hm h₁
  have hi := (integrable_toReal_iff hm.aemeasurable (ha.mono fun _ h => h.ne)).mpr h₁
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm] using
    And.intro hi (integral_toReal hm.aemeasurable ha)

lemma weighted_integrable (hO : Measurable O) (hf : Measurable f) (hg : Measurable g)
    (h₁ : ∫⁻ z, O z * ‖f z‖ₑ ^ 2 ∂ν ≠ ∞) (h₂ : ∫⁻ z, O z * ‖g z‖ₑ ^ 2 ∂ν ≠ ∞) :
    Integrable (fun z => (O z).toReal * inner ℝ (f z) (g z)) ν := by
  refine ((weighted_square hO hf h₁).1.add (weighted_square hO hg h₂).1).mono'
    (hO.ennreal_toReal.mul (hf.inner hg)).aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  rw [Pi.add_apply, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  exact (norm_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖f z‖ - ‖g z‖)])

lemma weighted_fin (hO : Measurable O) (hf : Measurable f)
    (h₁ : ∫⁻ z, O z * ‖f z‖ₑ ^ 2 ∂ν ≠ ∞) (h₂ : ∫⁻ z, O z * ‖g z‖ₑ ^ 2 ∂ν ≠ ∞) (t : ℝ) :
    (∫⁻ z, O z * ‖f z + t • g z‖ₑ ^ 2 ∂ν) ≠ ∞ := by
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (ENNReal.add_ne_top.mpr ⟨h₁, ENNReal.mul_ne_top (by finiteness : ‖t‖ₑ ^ 2 ≠ ∞) h₂⟩)) ?_
  rw [← lintegral_const_mul' _ _ (by finiteness : ‖t‖ₑ ^ 2 ≠ ∞),
    ← lintegral_add_left (hO.fun_mul (hf.eNorm.pow_const 2)), ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun z => ?_
  refine (mul_le_mul_right (Flow.enorm_add_sq_le _ _) _).trans_eq ?_
  rw [eNorm_smul, mul_pow]
  ring

lemma weighted_expansion (hO : Measurable O) (hf : Measurable f) (hg : Measurable g)
    (h₁ : ∫⁻ z, O z * ‖f z‖ₑ ^ 2 ∂ν ≠ ∞) (h₂ : ∫⁻ z, O z * ‖g z‖ₑ ^ 2 ∂ν ≠ ∞) (t : ℝ) :
    (∫⁻ z, O z * ‖f z + t • g z‖ₑ ^ 2 ∂ν) ≠ ∞ ∧
    (∫⁻ z, O z * ‖f z + t • g z‖ₑ ^ 2 ∂ν).toReal =
      (∫⁻ z, O z * ‖f z‖ₑ ^ 2 ∂ν).toReal +
        2*t*(∫ z, (O z).toReal * inner ℝ (f z) (g z) ∂ν) +
        t^2*(∫⁻ z, O z * ‖g z‖ₑ ^ 2 ∂ν).toReal := by
  have hfin := weighted_fin hO hf h₁ h₂ t
  refine ⟨hfin, ?_⟩
  obtain ⟨hi,hi'⟩ := weighted_square hO hf h₁
  obtain ⟨hj,hj'⟩ := weighted_square hO hg h₂
  have hk := (weighted_integrable hO hf hg h₁ h₂).const_mul (2*t)
  have hi'k : Integrable (fun z => (O z).toReal * ‖f z‖ ^ 2 +
      2*t*((O z).toReal * inner ℝ (f z) (g z))) ν := hi.add hk
  rw [← (weighted_square hO (show Measurable (fun z => f z + t • g z) by fun_prop) hfin).2, ← hi', ← hj',
    ← integral_const_mul (2*t), ← integral_const_mul (t^2), ← integral_add hi hk,
    ← integral_add hi'k (hj.const_mul (t^2))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

end weighted

end GCOT.Swap
end
