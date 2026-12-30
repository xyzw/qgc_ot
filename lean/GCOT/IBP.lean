import GCOT.Pauli
import GCOT.Deriv
import GCOT.ShiftCont

/-!
# Integration by parts

`∫ w ∂u = - ∫ u ∂w` for two functions with a finite energy along a flow.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

namespace Flow

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}

/-- Convergence of integrals of products. -/
lemma tendsto_integral_mul {a : ℕ → Z → ℂ} {A b : Z → ℂ} (ha : ∀ k, Measurable (a k)) (hA : Measurable A) (hb : Measurable b)
    (ha2 : ∀ k, ∫⁻ z, ‖a k z‖ₑ ^ 2 ∂ν ≠ ∞) (hA2 : ∫⁻ z, ‖A z‖ₑ ^ 2 ∂ν ≠ ∞) (hb2 : ∫⁻ z, ‖b z‖ₑ ^ 2 ∂ν ≠ ∞)
    (h : Tendsto (fun k => ∫⁻ z, ‖a k z - A z‖ₑ ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, a k z * b z ∂ν) atTop (𝓝 (∫ z, A z * b z ∂ν)) := by
  have hi : ∀ {g : Z → ℂ}, Measurable g → ∫⁻ z, ‖g z‖ₑ ^ 2 ∂ν ≠ ∞ → Integrable (fun z => g z * b z) ν := fun {g} hg hg2 =>
    (memLp_two_of hg hg2).integrable_mul (memLp_two_of hb hb2)
  rw [tendsto_iff_edist_tendsto_0]
  have h1 : ∀ k, edist (∫ z, a k z * b z ∂ν) (∫ z, A z * b z ∂ν) ^ 2 ≤ (∫⁻ z, ‖a k z - A z‖ₑ ^ 2 ∂ν) * ∫⁻ z, ‖b z‖ₑ ^ 2 ∂ν := fun k => by
    rw [eDist_eq_eNorm_sub, ← integral_sub (hi (ha k) (ha2 k)) (hi hA hA2)]
    have e : ∀ z, a k z * b z - A z * b z = (a k z - A z) * b z := fun z => by ring
    simp_rw [e]
    exact enorm_integral_mul_sq_le ((ha k).sub hA) hb
  have h2 : Tendsto (fun k => (∫⁻ z, ‖a k z - A z‖ₑ ^ 2 ∂ν) * ∫⁻ z, ‖b z‖ₑ ^ 2 ∂ν) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := ∫⁻ z, ‖b z‖ₑ ^ 2 ∂ν) h (Or.inr hb2)
    rwa [zero_mul] at this
  have h3 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) h1
  have h4 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h3
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h4
  refine h4.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

variable {τ : Flow Z ν}

lemma Reg.dq_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : Z → E} (h : τ.Reg f) (k : ℕ) : ∫⁻ z, ‖τ.dq k f z‖ₑ ^ 2 ∂ν ≠ ∞ := by
  rw [lintegral_dq_sq]
  exact ne_top_of_le_ne_top h.en (τ.quot_le_energy f k)

/-- **Integration by parts.** -/
theorem Reg.ibp {u : Z → ℂ} {w : Z → ℝ} (hu : τ.Reg u) (hw : τ.Reg w) :
    ∫ z, (w z : ℂ) * τ.deriv u z ∂ν = - ∫ z, ((τ.deriv w z : ℝ) : ℂ) * u z ∂ν := by
  have hact : ∀ t, Measurable (τ.act t) := fun t => (τ.mp t).measurable
  have mw : Measurable fun z => (w z : ℂ) := Complex.measurable_ofReal.comp hw.meas
  have w2 : ∫⁻ z, ‖(w z : ℂ)‖ₑ ^ 2 ∂ν ≠ ∞ := by simp_rw [enorm_ofReal']; exact hw.sq
  have mdu := measurable_deriv (τ := τ) u
  have mdw := measurable_deriv (τ := τ) w
  have h1 : Tendsto (fun k => ∫ z, τ.dq k u z * (w z : ℂ) ∂ν) atTop (𝓝 (∫ z, τ.deriv u z * (w z : ℂ) ∂ν)) :=
    tendsto_integral_mul (fun k => τ.measurable_dq k hu.meas) mdu mw hu.dq_sq (by rw [hu.lintegral_deriv]; exact hu.en) w2 hu.tendsto_dq
  have h2 : Tendsto (fun k => ∫ z, ((τ.dq k w (τ.act (-step k) z) : ℝ) : ℂ) * u z ∂ν) atTop (𝓝 (∫ z, ((τ.deriv w z : ℝ) : ℂ) * u z ∂ν)) := by
    refine tendsto_integral_mul (fun k => Complex.measurable_ofReal.comp ((τ.measurable_dq k hw.meas).comp (hact _))) (Complex.measurable_ofReal.comp mdw)
      hu.meas (fun k => ?_) ?_ hu.sq ?_
    · simp_rw [enorm_ofReal']
      rw [(τ.mp (-step k)).lintegral_comp (f := fun z => ‖τ.dq k w z‖ₑ ^ 2) ((τ.measurable_dq k hw.meas).eNorm.pow_const 2)]
      exact hw.dq_sq k
    · simp_rw [enorm_ofReal']; rw [hw.lintegral_deriv]; exact hw.en
    · simp_rw [← Complex.ofReal_sub, enorm_ofReal']; exact hw.tendsto_dq_neg
  have h3 : ∀ k, ∫ z, τ.dq k u z * (w z : ℂ) ∂ν = - ∫ z, ((τ.dq k w (τ.act (-step k) z) : ℝ) : ℂ) * u z ∂ν := fun k => by
    have Lu := memLp_two_of hu.meas hu.sq
    have Lw := memLp_two_of mw w2
    have i1 : Integrable (fun z => u z * (w z : ℂ)) ν := Lu.integrable_mul Lw
    have i2 : Integrable (fun z => u (τ.act (step k) z) * (w z : ℂ)) ν := (Lu.comp_measurePreserving (τ.mp (step k))).integrable_mul Lw
    have i3 : Integrable (fun z => u z * (w (τ.act (-step k) z) : ℂ)) ν := Lu.integrable_mul (Lw.comp_measurePreserving (τ.mp (-step k)))
    have e1 : ∫ z, u (τ.act (step k) z) * (w z : ℂ) ∂ν = ∫ z, u z * (w (τ.act (-step k) z) : ℂ) ∂ν := by
      have h := (τ.mp (-step k)).map_eq
      have hm : AEStronglyMeasurable (fun z => u (τ.act (step k) z) * (w z : ℂ)) (Measure.map (τ.act (-step k)) ν) := by
        rw [h]; exact i2.aestronglyMeasurable
      have h5 := integral_map (hact (-step k)).aemeasurable hm
      rw [h] at h5
      rw [h5]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [act_act_neg]
    have e2 : ∀ z, τ.dq k u z * (w z : ℂ) = ((2 : ℝ) ^ k : ℝ) * (u (τ.act (step k) z) * (w z : ℂ) - u z * (w z : ℂ)) := fun z => by
      unfold dq; rw [Complex.real_smul]; ring
    have e3 : ∀ z, ((τ.dq k w (τ.act (-step k) z) : ℝ) : ℂ) * u z = ((2 : ℝ) ^ k : ℝ) * (u z * (w z : ℂ) - u z * (w (τ.act (-step k) z) : ℂ)) := fun z => by
      unfold dq; rw [act_act_neg, smul_eq_mul]; push_cast; ring
    simp_rw [e2, e3]
    rw [integral_const_mul, integral_const_mul, integral_sub i2 i1, integral_sub i1 i3, e1]; ring
  have h4 := tendsto_nhds_unique (h1.congr h3) h2.neg
  rw [← h4]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

end Flow

end GCOT
