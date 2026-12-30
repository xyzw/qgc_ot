import GCOT.DualMass

/-!
# The density multiplier for the quadratic term in a swap variation

A state of finite kinetic energy whose density is dominated by a finite
multiple of the reference density gives a bounded multiplier. Its square
root times the reference amplitude recovers the state's amplitude.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GCOT.Swap

variable {d q : ℕ} {s : Stat}

private lemma density_integral {ρ : Measure (X d)} {f : X d → ℝ} (hf : SqrtDens f ρ)
    {S : Set (X d)} (hS : MeasurableSet S) :
    (∫ x in S, f x ^ 2) = (ρ S).toReal := by
  rw [hf.dens, withDensity_apply _ hS, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) (hf.meas.pow_const 2).aestronglyMeasurable]

/-- The density of a dominated state, expressed as a nonnegative multiplier
of the original density. This includes the zero state and zeros of f. -/
lemma density_fraction {Γ C : GC d q s} {f : X d → ℝ} (hf : SqrtDens f Γ.dens)
    (hk : C.kinetic ≠ ∞) (hd : C.dens univ ≠ ∞) {R : ℝ≥0}
    (hdom : C.dens ≤ (R : ℝ≥0∞) • Γ.dens) :
    ∃ g : hf.multipliers, (∀ x, 0 ≤ g.val x) ∧
      C.dens = Γ.dens.withDensity (fun x => ENNReal.ofReal (g.val x)) := by
  have hc := C.sqrtDens hk hd
  let S := {x | C.sqrtD x ^ 2 ≤ (R : ℝ) * f x ^ 2}
  have hS : MeasurableSet S :=
    measurableSet_le (hc.meas.pow_const 2) ((hf.meas.pow_const 2).const_mul (R : ℝ))
  have hae : ∀ᵐ x, x ∈ S := by
    refine ae_le_of_forall_setIntegral_le (Flow.memLp_two hc.meas hc.sq).integrable_sq
      ((Flow.memLp_two hf.meas hf.sq).integrable_sq.const_mul (R : ℝ)) ?_
    intro T hT _
    rw [integral_const_mul, density_integral hc hT, density_integral hf hT]
    have h : C.dens T ≤ (R : ℝ≥0∞) * Γ.dens T := hdom T
    have hfT := ne_top_of_le_ne_top hf.fin (measure_mono (subset_univ T))
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfT) h
  let r := S.indicator fun x => C.sqrtD x / f x
  have hr : Measurable r := (hc.meas.div hf.meas).indicator hS
  have he : (fun x => r x * f x) =ᵐ[volume] C.sqrtD := by
    filter_upwards [hae] with x hx
    rw [show r x = _ from indicator_of_mem hx (fun y => C.sqrtD y / f y)]
    by_cases hz : f x = 0
    · change C.sqrtD x ^ 2 ≤ (R : ℝ) * f x ^ 2 at hx
      rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at hx
      rw [hz, mul_zero]
      nlinarith
    exact div_mul_cancel₀ _ hz
  have hmem : r ∈ hf.multipliers := by
    refine ⟨hr, ⟨√(R : ℝ), fun x => ?_⟩, fun i => ?_⟩
    · by_cases hx : x ∈ S
      · rw [show r x = _ from indicator_of_mem hx (fun y => C.sqrtD y / f y)]
        apply Real.le_sqrt_of_sq_le
        rw [sq_abs, div_pow]
        by_cases hz : f x = 0
        · simp [hz]
        exact (div_le_iff₀ (sq_pos_of_ne_zero hz)).mpr hx
      · simp [r,hx]
    · exact (hc.reg i).congr (hr.fun_mul hf.meas) he.symm
  refine ⟨⟨_, hf.square_mem hmem⟩, fun _ => sq_nonneg _, ?_⟩
  change C.dens = Γ.dens.withDensity (fun x => ENNReal.ofReal (r x ^ 2))
  rw [hc.dens, hf.dens, ← withDensity_mul _ (hf.meas.pow_const 2).ennreal_ofReal
    (hr.pow_const 2).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [he] with x hx
  simp only [Pi.mul_apply, ← hx, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

end GCOT.Swap
