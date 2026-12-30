import GCOT.SwapDensity
import GCOT.SwapCost

/-!
# The potential term in the Euler–Lagrange equation

Averaging the energy pairing with its exchange gives the signed difference
of the potentials on the distinguished particles. The full interaction may
be infinite on configurations where the wave function vanishes.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace GCOT.Swap

variable {d q n m : ℕ} {w : X d → ℝ≥0∞}

/-- The real part of α times the overlap with the exchanged wave function,
weighted by the tagged potential difference δw. -/
def potential {P : Type} (w : X d → ℝ≥0∞) (i : Fin n × Fin m)
    (α : (Fin n ⊕ Fin m → X d) → ℝ) (f : P × (Fin n ⊕ Fin m → Pt d q) → ℂ)
    (z : P × (Fin n ⊕ Fin m → Pt d q)) : ℝ :=
  α (pos z.2) * inner ℝ (f (z.1, z.2 ∘ exchange i)) (f z) * delta w i z.2

/-- In Step 3 of Theorem C.1 the factor 2 in the ordered-pair cost cancels
the factor 1/2 from averaging the two orders of the exchange. -/
lemma tagged_potential {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    {a : Family d n m} {f : P × (Fin n ⊕ Fin m → Pt d q) → ℂ}
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (ha : ∀ i, BL (a i)) (ho : Odd a) (hf : Measurable f)
    (hfin : expect μ f (pairSum w Finset.univ) ≠ ∞) (i : Fin n × Fin m) :
    Integrable (potential w i (a i) f) (μ.prod (confMeas d q (Fin n ⊕ Fin m))) ∧
      (∫ z, (internal w z.2).toReal * inner ℝ (f z) (term a i f z)
        ∂μ.prod (confMeas d q (Fin n ⊕ Fin m))) =
      ∫ z, potential w i (a i) f z ∂μ.prod (confMeas d q (Fin n ⊕ Fin m)) := by
  let ν := μ.prod (confMeas d q (Fin n ⊕ Fin m))
  let H := fun z : P × (Fin n ⊕ Fin m → Pt d q) =>
    (internal w z.2).toReal * inner ℝ (f z) (term a i f z)
  let H' := fun z : P × (Fin n ⊕ Fin m → Pt d q) => H (z.1, z.2 ∘ exchange i)
  have hfull {g : P × (Fin n ⊕ Fin m → Pt d q) → ℂ}
      (hg : expect μ g (pairSum w Finset.univ) ≠ ∞) : expect μ g (internal w) ≠ ∞ :=
    ne_top_of_le_ne_top hg (lintegral_mono fun z => mul_le_mul_left (internal_le w z.2) _)
  obtain ⟨M,hM⟩ := (ha i).2
  have ht : expect μ (term a i f) (pairSum w Finset.univ) ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (expect_term_le μ hf i hM (measurable_pairSum hw _) (total_perm w (exchange i)))
  have hi : Integrable H ν := weighted_integrable ((measurable_internal hw).comp measurable_snd)
    hf (measurable_term ha hf i) (hfull hfin) (hfull ht)
  have hmp := (MeasurePreserving.id μ).prod
    (measurePreserving_relabel (d := d) (q := q) (exchange i))
  have hi' : Integrable H' ν := hmp.integrable_comp_of_integrable hi
  have he : (∫ z, H z ∂ν) = ∫ z, H' z ∂ν := by
    have hm : Measurable H := ((measurable_internal hw).ennreal_toReal.comp measurable_snd).mul
      (hf.inner (measurable_term ha hf i))
    have h := integral_map (μ := ν) hmp.measurable.aemeasurable hm.aestronglyMeasurable
    rw [hmp.map_eq] at h
    exact h
  have hm : Measurable fun z : P × (Fin n ⊕ Fin m → Pt d q) =>
      pairSum w Finset.univ z.2 * ‖f z‖ₑ ^ 2 :=
    ((measurable_pairSum hw _).comp measurable_snd).fun_mul (hf.eNorm.pow_const 2)
  have havg : (fun z => (H z + H' z) * (2 : ℝ)⁻¹) =ᵐ[ν] potential w i (a i) f := by
    filter_upwards [ae_lt_top hm hfin] with z hz
    dsimp only [H', H]
    rw [term_inner_exchange ho, mul_neg, ← sub_eq_add_neg, ← sub_mul]
    by_cases h : pairSum w Finset.univ z.2 = ∞
    · have hz' : f z = 0 := by
        by_contra hn
        exact hz.ne (by rw [h, ENNReal.top_mul (pow_ne_zero _ (eNorm_ne_zero.mpr hn))])
      simp [potential, hz']
    · have hδ : (internal w z.2).toReal - (internal w (z.2 ∘ exchange i)).toReal =
          2 * delta w i z.2 := internal_swap hwe i z.2 h
      rw [hδ, term, ← Complex.real_smul, real_inner_smul_right, real_inner_comm, potential]
      ring
  refine ⟨((hi.add hi').mul_const (2 : ℝ)⁻¹).congr havg, ?_⟩
  change (∫ z, H z ∂ν) = _
  rw [← integral_congr_ae havg, integral_mul_const, integral_add hi hi', ← he]
  ring

end GCOT.Swap
end
