import GCOT.SwapGeometry
import GCOT.SwapForm

/-!
# Mass and density in the variation of Theorem C.1

For any nonnegative observable invariant under the exchanges, the linear
perturbation has no cross term. This applies to the constant one, to sums
of one-body observables, and to the interaction of all particles together.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section
namespace GCOT.Swap

variable {d n m q : ℕ} {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    {a : Family d n m} {f : P × (Fin n ⊕ Fin m → Pt d q) → ℂ}
    {O : (Fin n ⊕ Fin m → Pt d q) → ℝ≥0∞}

/-- A single relabelling preserves the measure, so only its multiplier
contributes to the bound. -/
theorem expect_term_le (hf : Measurable f) (i : Fin n × Fin m)
    {M : ℝ} (hM : ∀ x, |a i x| ≤ M) (hO : Measurable O)
    (hs : ∀ z, O (z ∘ exchange i) = O z) :
    expect μ (term a i f) O ≤ ENNReal.ofReal (M ^ 2) * expect μ f O := by
  have hmp := (MeasurePreserving.id μ).prod
    (measurePreserving_relabel (d := d) (q := q) (exchange i))
  have hF : Measurable fun z : P × (Fin n ⊕ Fin m → Pt d q) => O z.2 * ‖f z‖ₑ ^ 2 :=
    (hO.comp measurable_snd).mul (hf.eNorm.pow_const 2)
  unfold expect
  rw [← hmp.lintegral_comp hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  change O z.2 * ‖term a i f z‖ₑ ^ 2 ≤
    ENNReal.ofReal (M ^ 2) * (O (z.2 ∘ exchange i) * ‖f (z.1, z.2 ∘ exchange i)‖ₑ ^ 2)
  rw [hs, term, eNorm_mul, mul_pow, Flow.enorm_sq_eq_ofReal, Complex.norm_real,
    Real.norm_eq_abs, mul_left_comm (O z.2)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (abs_nonneg _) (hM _) _)) _

private lemma sum_sq_le {I : Type} [Fintype I] (v : I → ℂ) :
    ‖∑ i, v i‖ₑ ^ 2 ≤ (Fintype.card I : ℝ≥0∞) * ∑ i, ‖v i‖ₑ ^ 2 := by
  have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ v) 2).trans
    sq_sum_le_card_mul_sum_sq
  simpa only [Flow.enorm_sq_eq_ofReal, Finset.card_univ, ENNReal.ofReal_mul
    (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => sq_nonneg _)] using ENNReal.ofReal_le_ofReal h

/-- Uniform domination for all invariant observables, including unbounded ones. -/
theorem expect_gen_le (ha : ∀ i, BL (a i)) (hf : Measurable f) :
    ∃ R : ℝ≥0, ∀ O : (Fin n ⊕ Fin m → Pt d q) → ℝ≥0∞, Measurable O →
      (∀ i z, O (z ∘ exchange i) = O z) → expect μ (gen a f) O ≤ R * expect μ f O := by
  obtain ⟨_, M, _, hM⟩ := BL.uniform ha
  let k := Fintype.card (Fin n × Fin m)
  refine ⟨k * (k * (M ^ 2).toNNReal), fun O hO hs => ?_⟩
  have h : expect μ (gen a f) O ≤ k * ∑ i, expect μ (term a i f) O := by
    unfold expect
    have hm (i : Fin n × Fin m) : Measurable fun z => O z.2 * ‖term a i f z‖ₑ ^ 2 :=
      (hO.comp measurable_snd).mul ((measurable_term ha hf i).eNorm.pow_const 2)
    rw [← lintegral_finsetSum _ (fun i _ => hm i),
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top k)]
    refine lintegral_mono fun z => ?_
    rw [← Finset.mul_sum, mul_left_comm (k : ℝ≥0∞)]
    exact mul_le_mul_right (sum_sq_le (fun i => term a i f z)) _
  refine h.trans ((mul_le_mul_right (Finset.sum_le_sum fun i _ =>
    expect_term_le μ hf i (hM i) hO (hs i)) (k : ℝ≥0∞)).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ENNReal.coe_mul, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.ofReal, mul_assoc, mul_assoc]

omit [MeasurableSpace P] in
/-- The real inner product of a state with its image under an odd exchange
changes sign under that exchange. -/
lemma term_inner_exchange (ho : Odd a) (i : Fin n × Fin m)
    (p : P) (z : Fin n ⊕ Fin m → Pt d q) :
    inner ℝ (f (p, z ∘ exchange i)) (term a i f (p, z ∘ exchange i)) =
      -inner ℝ (f (p, z)) (term a i f (p, z)) := by
  have he : a i (pos (z ∘ exchange i)) = -a i (pos z) := ho i (pos z)
  unfold term
  rw [he, exchange_exchange, ← Complex.real_smul, ← Complex.real_smul,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm, neg_mul]

/-- The change of variables in one summand of the real cross term. -/
lemma term_inner_zero (ha : ∀ i, BL (a i)) (ho : Odd a) (hf : Measurable f)
    (i : Fin n × Fin m) (hO : Measurable O) (hs : ∀ z, O (z ∘ exchange i) = O z) :
    (∫ z, (O z.2).toReal * inner ℝ (f z) (term a i f z)
      ∂μ.prod (confMeas d q (Fin n ⊕ Fin m))) = 0 := by
  let H := fun z : P × (Fin n ⊕ Fin m → Pt d q) =>
    (O z.2).toReal * inner ℝ (f z) (term a i f z)
  have hH : Measurable H := (hO.ennreal_toReal.comp measurable_snd).mul
    (hf.inner (measurable_term ha hf i))
  have hmp := (MeasurePreserving.id μ).prod
    (measurePreserving_relabel (d := d) (q := q) (exchange i))
  have h := integral_map (μ := μ.prod (confMeas d q (Fin n ⊕ Fin m)))
    hmp.measurable.aemeasurable hH.aestronglyMeasurable
  have he : (fun z : P × (Fin n ⊕ Fin m → Pt d q) => H (z.1, z.2 ∘ exchange i)) =
      fun z => -H z := by
    funext z
    unfold H
    rw [hs, term_inner_exchange ho, mul_neg]
  rw [hmp.map_eq] at h
  change (∫ z, H z ∂μ.prod (confMeas d q (Fin n ⊕ Fin m))) =
    ∫ z, H (z.1, z.2 ∘ exchange i) ∂μ.prod (confMeas d q (Fin n ⊕ Fin m)) at h
  rw [he, integral_neg] at h
  change (∫ z, H z ∂μ.prod (confMeas d q (Fin n ⊕ Fin m))) = 0
  linarith

/-- The linear perturbation changes an invariant expectation only to second order. -/
theorem expect_add_gen (ha : ∀ i, BL (a i)) (ho : Odd a) (hf : Measurable f)
    (hO : Measurable O) (hs : ∀ i z, O (z ∘ exchange i) = O z)
    (hfin : expect μ f O ≠ ∞) (t : ℝ) :
    expect μ (fun z => f z + t • gen a f z) O =
      expect μ f O + ENNReal.ofReal (t ^ 2) * expect μ (gen a f) O := by
  obtain ⟨R, hR⟩ := expect_gen_le μ ha hf
  have hv : expect μ (gen a f) O ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) (hR O hO hs)
  have hi (i : Fin n × Fin m) : Integrable (fun z =>
      (O z.2).toReal * inner ℝ (f z) (term a i f z)) (μ.prod (confMeas d q (Fin n ⊕ Fin m))) := by
    obtain ⟨M, hM⟩ := (ha i).2
    have ht : expect μ (term a i f) O ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (expect_term_le μ hf i hM hO (hs i))
    exact weighted_integrable (hO.comp measurable_snd) hf (measurable_term ha hf i) hfin ht
  have hz : (∫ z, (O z.2).toReal * inner ℝ (f z) (gen a f z)
      ∂μ.prod (confMeas d q (Fin n ⊕ Fin m))) = 0 := by
    simp only [gen, inner_sum, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_eq_zero (fun i _ => term_inner_zero μ ha ho hf i hO (hs i))
  obtain ⟨ht, he⟩ := weighted_expansion (hO.comp measurable_snd) hf (measurable_gen ha hf)
    (ν := μ.prod (confMeas d q (Fin n ⊕ Fin m))) hfin hv t
  apply (ENNReal.toReal_eq_toReal_iff' ht
    (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv⟩)).mp
  rw [ENNReal.toReal_add hfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  simpa only [expect, Function.comp_apply, hz, mul_zero, add_zero] using he

end GCOT.Swap
end
