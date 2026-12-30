import GCOT.SwapForm

/-!
# The countable spectral sum in Theorem C.1

Fubini gives an integrable function of the two component labels. Its
integral is the sum over the product of the two atomic measures.
-/

open MeasureTheory Set

namespace GCOT.Swap

/-- A vanishing integral over the joint purification yields a convergent
double series with the two spectral weights. -/
theorem series_zero {P Q Z : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace Z]
    [Countable P] [Countable Q] [MeasurableSingletonClass P] [MeasurableSingletonClass Q]
    {μ : Measure P} {ν : Measure Q} {ρ : Measure Z} [SFinite μ] [SFinite ν] [SFinite ρ]
    {F : (P × Q) × Z → ℝ} {G : P × Q → Z → ℝ}
    (hf : Integrable F ((μ.prod ν).prod ρ))
    (hz : (∫ z, F z ∂(μ.prod ν).prod ρ) = 0)
    (he : ∀ᵐ p ∂μ.prod ν, ∀ᵐ z ∂ρ, F (p,z) = G p z) :
    HasSum (fun p : P × Q => (μ {p.1}).toReal * (ν {p.2}).toReal * ∫ z, G p z ∂ρ) 0 := by
  have he' : (fun p => ∫ z, F (p,z) ∂ρ) =ᵐ[μ.prod ν] (fun p => ∫ z, G p z ∂ρ) :=
    he.mono fun _ hp => integral_congr_ae hp
  have hi := hf.integral_prod_left.congr he'
  rw [integral_prod _ hf, integral_congr_ae he'] at hz
  rw [← Measure.sum_smul_dirac (μ.prod ν)] at hi hz
  have hs := hasSum_integral_measure hi
  rw [hz] at hs
  refine hs.congr_fun ?_
  rintro ⟨p,q⟩
  rw [integral_smul_measure, integral_dirac, ← singleton_prod_singleton,
    Measure.prod_prod, ENNReal.toReal_mul, smul_eq_mul]

end GCOT.Swap
