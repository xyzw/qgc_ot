import GCOT.ExcUpper
import GCOT.Stability

/-!
# Gradient cross term for the removal identity

Apply polarization to the real Weizsäcker energy and expand the derivative
of the product with a bounded Lipschitz multiplier.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace GCOT

variable {d : ℕ}

private lemma deriv_integral_sq {τ : Flow (X d) volume} {f : X d → ℝ} (hf : τ.Reg f) :
    (τ.energy f).toReal = ∫ x, (τ.deriv f x)^2 := by
  rw [← hf.lintegral_deriv,integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _)
    ((Flow.measurable_deriv _).pow_const 2).aestronglyMeasurable]
  simp only [Flow.enorm_real_sq]

private lemma energy_polarization {τ : Flow (X d) volume} {f g : X d → ℝ}
    (hf : τ.Reg f) (hg : τ.Reg g) :
    (τ.energy (fun x => f x + g x)).toReal = (τ.energy f).toReal + (τ.energy g).toReal +
      2 * ∫ x, τ.deriv f x * τ.deriv g x := by
  have f₂ : MemLp (τ.deriv f) 2 volume :=
    Flow.memLp_two (Flow.measurable_deriv _) (by rw [hf.lintegral_deriv]; exact hf.en)
  have g₂ : MemLp (τ.deriv g) 2 volume :=
    Flow.memLp_two (Flow.measurable_deriv _) (by rw [hg.lintegral_deriv]; exact hg.en)
  have fi : Integrable (fun x => (τ.deriv f x)^2) := by
    simp_rw [sq]
    exact f₂.integrable_mul f₂
  have gi : Integrable (fun x => (τ.deriv g x)^2) := by
    simp_rw [sq]
    exact g₂.integrable_mul g₂
  have fg : Integrable (fun x => τ.deriv f x * τ.deriv g x) := f₂.integrable_mul g₂
  have fsi : Integrable (fun x => (τ.deriv f x)^2 + (τ.deriv g x)^2) := fi.add gi
  rw [deriv_integral_sq (hf.add hg),deriv_integral_sq hf,deriv_integral_sq hg,
    ← integral_add fi gi,← integral_const_mul,← integral_add fsi (fg.const_mul 2)]
  refine integral_congr_ae ?_
  filter_upwards [hf.deriv_add hg] with x hx
  rw [hx]
  ring

lemma weiz_polarization {f η : X d → ℝ} (hr : ∀ i, (trFlow d (coord i)).Reg f) (hη : BL η) :
    (weiz (fun x => f x + η x * f x)).toReal =
      (weiz f).toReal + (weiz (fun x => η x * f x)).toReal +
      2 * ∑ i, ∫ x, (trFlow d (coord i)).deriv f x *
        (η x * (trFlow d (coord i)).deriv f x + (fderiv ℝ η x (coord i)) * f x) := by
  obtain ⟨⟨L,hL⟩,M,hM⟩ := hη
  have hg : ∀ i, (trFlow d (coord i)).Reg (fun x => η x * f x) :=
    fun i => (hr i).smul_bl hL.continuous.measurable hM (bl_shift hL i)
  unfold weiz
  rw [ENNReal.toReal_sum (fun i _ => ((hr i).add (hg i)).en),
    ENNReal.toReal_sum (fun i _ => (hr i).en),ENNReal.toReal_sum (fun i _ => (hg i).en),
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [energy_polarization (hr i) (hg i)]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [(hr i).deriv_smul (G := η) (hg i),ae_hasDerivAt_shift hL i,
    hL.ae_differentiableAt (μ := volume)] with x hx he hd
  have h := hx _ he
  simp only [smul_eq_mul,hd.lineDeriv_eq_fderiv] at h
  rw [h,add_comm]

end GCOT
