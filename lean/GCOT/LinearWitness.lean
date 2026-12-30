import GCOT.LinearCompact

/-!
# The two local test functions for `thm:exc_linear`

For the restricted density ν, domination of Lebesgue measure on B gives
positive mass to the support of a bump. Its L² normalization supplies the
reference needed to construct the signed test.
-/

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

noncomputable section
namespace GCOT

variable {d : ℕ} {ν : Measure (X d)} [IsFiniteMeasure ν] {B : Set (X d)}

private theorem linear_bump (hB : IsOpen B) (hne : B.Nonempty)
    (hac : volume.restrict B ≪ ν) :
    ∃ χ : X d → ℝ, BL χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ B ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (0 < ∫ x, χ x ∂ν) ∧
      (0 < ∫⁻ x, ENNReal.ofReal (χ x ^ 2) ∂ν) ∧
      (∫⁻ x, ENNReal.ofReal (χ x ^ 2) ∂ν) ≠ ∞ := by
  obtain ⟨x₀,hx⟩ := hne
  have hk : IsCompact ({x₀} : Set (X d)) := isCompact_singleton
  obtain ⟨δ,hd,hu⟩ := hk.exists_cthickening_subset_open hB (singleton_subset_iff.mpr hx)
  let χ := fun x => (thickenedIndicator hd {x₀} x : ℝ)
  have hχ (x) : 0 ≤ χ x ∧ χ x ≤ 1 := by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    exact_mod_cast thickenedIndicator_le_one hd {x₀} x
  have ha (x) : |χ x| ≤ 1 := by rw [abs_of_nonneg (hχ x).1]; exact (hχ x).2
  have hb : BL χ := ⟨⟨_, LipschitzWith.of_dist_le_mul fun x y =>
    (lipschitzWith_thickenedIndicator hd {x₀}).dist_le_mul x y⟩,1,ha⟩
  have hout (x) (h : x ∉ Metric.cthickening δ {x₀}) : χ x = 0 := by
    unfold χ
    rw [thickenedIndicator_zero hd {x₀}
      (fun he => h (Metric.thickening_subset_cthickening _ _ he))]
    rfl
  have hs : Function.support χ ⊆ Metric.cthickening δ {x₀} :=
    fun x hx' => by_contra fun he => hx' (hout x he)
  have hp : 0 < ν (Function.support χ) := by
    have ho := hb.continuous.isOpen_support
    have hne' : (Function.support χ).Nonempty := by
      refine ⟨x₀,?_⟩
      change χ x₀ ≠ 0
      unfold χ
      rw [thickenedIndicator_one hd {x₀} (mem_singleton x₀)]
      exact one_ne_zero
    apply pos_iff_ne_zero.mpr
    intro h
    have hv := hac h
    rw [Measure.restrict_apply ho.measurableSet, inter_eq_self_of_subset_left (hs.trans hu)] at hv
    exact (ho.measure_pos volume hne').ne' hv
  have hi : Integrable χ ν := Integrable.of_bound hb.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact ha x)
  refine ⟨χ,hb,HasCompactSupport.intro hk.cthickening hout,
    (closure_minimal hs hk.cthickening.isClosed).trans hu,hχ,
    (integral_pos_iff_support_of_nonneg (fun x => (hχ x).1) hi).mpr hp,?_,?_⟩
  · apply (lintegral_pos_iff_support (hb.continuous.measurable.pow_const 2).ennreal_ofReal).mpr
    refine lt_of_lt_of_le hp (measure_mono fun x hx' => ?_)
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hx')).ne'
  · have hle : (∫⁻ x, ENNReal.ofReal (χ x ^ 2) ∂ν) ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂ν := by
      apply lintegral_mono
      intro x
      exact (ENNReal.ofReal_le_ofReal (pow_le_one₀ (hχ x).1 (hχ x).2 (n := 2))).trans
        ENNReal.ofReal_one.le
    exact ne_top_of_le_ne_top (by simp [measure_ne_top]) hle

/-- Both compactly supported tests, without a preassigned normalized function. -/
theorem exists_linear_tests {w : X d → ℝ≥0∞}
    (hB : IsOpen B) (hne : B.Nonempty) (hνB : ∀ᵐ x ∂ν, x ∈ B)
    (hac : volume.restrict B ≪ ν) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hwB : ¬ ∃ C, ∀ᵐ z, z ∈ B - B → w z = C)
    (hfin : ∫⁻ p, w (p.1 - p.2) ∂(ν.prod ν) ≠ ∞) :
    ∃ ψ χ : X d → ℝ, BL ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ B ∧
      (∫ x, ψ x ∂ν) = 0 ∧ signedInteraction ν w ψ ψ ≠ 0 ∧
      BL χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ B ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ 0 < ∫ x, χ x ∂ν := by
  obtain ⟨χ,hb,hc,hs,hχ,hi,hp,ht⟩ := linear_bump hB hne hac
  set M := ∫⁻ x, ENNReal.ofReal (χ x ^ 2) ∂ν with he
  have hm := ENNReal.toReal_pos hp.ne' ht
  let f := fun x => √(M.toReal⁻¹) * χ x
  have hzero (x) (hx : x ∉ B) : f x = 0 := by
    have hz : χ x = 0 := by_contra fun h => hx (hs (subset_closure h))
    simp [f,hz]
  have hnorm : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν = 1 := by
    simp only [f, mul_pow, Real.sq_sqrt (inv_nonneg.2 hm.le),
      ENNReal.ofReal_mul (inv_nonneg.2 hm.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← he]
    nth_rewrite 2 [← ENNReal.ofReal_toReal ht]
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hm.le), inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]
  obtain ⟨ψ,hψ,hcψ,hsψ,hmean,hwψ⟩ := exists_linear_test_compact hB hne hνB hac hw hwe hwB
    (hb.const_mul _) hzero hnorm hfin
  exact ⟨ψ,χ,hψ,hcψ,hsψ,hmean,hwψ,hb,hc,hs,hχ,hi⟩

end GCOT
end
