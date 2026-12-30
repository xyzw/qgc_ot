import GCOT.LinearTest

/-!
# Compactly supported tests for the linear excess bound

Cut the signed test off on a compact exhaustion and subtract its weighted
mean inside the cutoff. Dominated convergence preserves nonzero interaction.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise

noncomputable section

namespace GCOT

variable {d : ℕ} {B : Set (X d)}

private lemma linear_cutoffs (hB : IsOpen B) :
    ∃ a : ℕ → X d → ℝ, (∀ n, BL (a n)) ∧ (∀ n, HasCompactSupport (a n)) ∧
      (∀ n, tsupport (a n) ⊆ B) ∧ (∀ n x, |a n x| ≤ 1) ∧
      ∀ x ∈ B, Tendsto (fun n => a n x) atTop (𝓝 1) := by
  have := hB.locallyCompactSpace
  let E := CompactExhaustion.choice B
  let K := fun n => Subtype.val '' E n
  have hk (n) : IsCompact (K n) := (E.isCompact n).image continuous_subtypeVal
  have hs (n) : K n ⊆ B := by rintro x ⟨y,_,rfl⟩; exact y.property
  choose δ hd hu using fun n => (hk n).exists_cthickening_subset_open hB (hs n)
  let a := fun n x => (thickenedIndicator (hd n) (K n) x : ℝ)
  have ha (n) (x) : |a n x| ≤ 1 := by
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast thickenedIndicator_le_one (hd n) (K n) x
  have hout (n) (x) (hx : x ∉ Metric.cthickening (δ n) (K n)) : a n x = 0 := by
    have h := thickenedIndicator_zero (hd n) (K n) (x := x)
      (fun he => hx (Metric.thickening_subset_cthickening _ _ he))
    unfold a; rw [h]; rfl
  refine ⟨a, fun n => ⟨⟨_, LipschitzWith.of_dist_le_mul fun x y =>
    (lipschitzWith_thickenedIndicator (hd n) (K n)).dist_le_mul x y⟩,1,ha n⟩,
    fun n => HasCompactSupport.intro (hk n).cthickening (hout n),?_,ha,?_⟩
  · intro n
    refine (closure_minimal (fun x hx => ?_) (hk n).cthickening.isClosed).trans (hu n)
    exact by_contra fun he => hx (hout n x he)
  intro x hx
  obtain ⟨k,hk⟩ := E.exists_mem ⟨x,hx⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have h : x ∈ K n := ⟨⟨x,hx⟩,E.subset hn hk,rfl⟩
  unfold a; rw [thickenedIndicator_one (hd n) (K n) h]; rfl

private lemma linear_dom {ν : Measure (X d)} {w : X d → ℝ≥0∞}
    (hw : Measurable w) (hfin : ∫⁻ p, w (p.1 - p.2) ∂(ν.prod ν) ≠ ∞)
    {u : ℕ → X d → ℝ} {f : X d → ℝ} (hu : ∀ n, BL (u n)) {M : ℝ}
    (hb : ∀ n x, |u n x| ≤ M) (ht : ∀ᵐ x ∂ν, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => signedInteraction ν w (u n) (u n)) atTop (𝓝 (signedInteraction ν w f f)) := by
  have hm : Measurable fun p : X d × X d => w (p.1-p.2) :=
    hw.comp (measurable_fst.sub measurable_snd)
  have hi := (integrable_toReal_iff hm.aemeasurable
    ((ae_lt_top hm hfin).mono fun _ h => h.ne)).mpr hfin
  unfold signedInteraction
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((((hu n).continuous.measurable.comp measurable_fst).mul
      ((hu n).continuous.measurable.comp measurable_snd)).mul hm.ennreal_toReal).aestronglyMeasurable)
    (hi.norm.const_mul (M*M)) (fun n => Eventually.of_forall fun p => ?_) ?_
  · rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs (u n p.2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hb n _) (hb n _) (abs_nonneg _) ((abs_nonneg _).trans (hb n p.1))) (norm_nonneg _)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
      Measure.quasiMeasurePreserving_snd.ae ht] with p hp hq
    exact (hp.mul hq).mul_const _

/-- A compactly supported mean-zero test with nonzero interaction. -/
theorem exists_linear_test_compact {ν : Measure (X d)} [IsFiniteMeasure ν] {B : Set (X d)}
    {w : X d → ℝ≥0∞} {h₀ : X d → ℝ}
    (hB : IsOpen B) (hne : B.Nonempty) (hνB : ∀ᵐ x ∂ν, x ∈ B)
    (hac : volume.restrict B ≪ ν) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hwB : ¬ ∃ C, ∀ᵐ z, z ∈ B - B → w z = C)
    (hb : BL h₀) (hb0 : ∀ x, x ∉ B → h₀ x = 0)
    (hm0 : ∫⁻ x, ENNReal.ofReal (h₀ x ^ 2) ∂ν = 1)
    (hfin : ∫⁻ p, w (p.1 - p.2) ∂(ν.prod ν) ≠ ∞) :
    ∃ ψ : X d → ℝ, BL ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ B ∧
      (∫ x, ψ x ∂ν) = 0 ∧ signedInteraction ν w ψ ψ ≠ 0 := by
  obtain ⟨ψ,hψ,_,hm,hne'⟩ := exists_linear_test hB hne hνB hac hw hwe hwB hb hb0 hm0 hfin
  obtain ⟨a,ha,hc,hs,hab,ht⟩ := linear_cutoffs hB
  have hin {f : X d → ℝ} (hf : BL f) : Integrable f ν :=
    Integrable.of_bound hf.continuous.aestronglyMeasurable hf.2.choose
      (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hf.2.choose_spec x))
  have h0 : ν.real univ ≠ 0 := by
    have hν : ν univ ≠ 0 := fun h => (hB.measure_pos volume hne).ne' (by
      simpa using hac h)
    exact (ENNReal.toReal_pos hν (measure_ne_top _ _)).ne'
  let m := fun n => ∫ x, a n x ∂ν
  let b := fun n => ∫ x, a n x * ψ x ∂ν
  have hm' : Tendsto m atTop (𝓝 (ν.real univ)) := by
    have he : ν.real univ = ∫ _x, (1:ℝ) ∂ν := by simp
    rw [he]
    exact tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hin (ha n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hab _ _)
      (hνB.mono ht)
  have hb' : Tendsto b atTop (𝓝 0) := by
    rw [← hm]
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (hin ((ha n).mul hψ)).aestronglyMeasurable) (hin hψ).norm
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hab n x)
    · filter_upwards [hνB] with x hx
      simpa using (ht x hx).mul_const (ψ x)
  let t := fun n => b n / m n
  have htl : Tendsto t atTop (𝓝 0) := by
    have h := hb'.div hm' h0
    rw [zero_div] at h
    exact h
  let v := fun n x => a n x * (ψ x + -t n)
  have hv (n) : BL (v n) := (ha n).mul (hψ.add (BL.const _))
  have hl : ∀ᵐ x ∂ν, Tendsto (fun n => v n x) atTop (𝓝 (ψ x)) := by
    filter_upwards [hνB] with x hx
    simpa [v] using (ht x hx).mul (htl.neg.const_add (ψ x))
  obtain ⟨M,hM⟩ := htl.abs.bddAbove_range
  have hvb (n) (x) : |v n x| ≤ hψ.2.choose + M := by
    unfold v; rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hab n x)).trans ((abs_add_le _ _).trans ?_)
    rw [abs_neg]
    exact add_le_add (hψ.2.choose_spec x) (hM (mem_range_self n))
  obtain ⟨n,hn,hn'⟩ := ((linear_dom hw hfin hv hvb hl).eventually_ne hne' |>.and
    (hm'.eventually_ne h0)).exists
  refine ⟨v n,hv n,(hc n).mul_right,tsupport_mul_subset_left.trans (hs n),?_,hn⟩
  unfold v
  simp only [mul_add]
  rw [integral_add (hin ((ha n).mul hψ)) (hin ((ha n).mul (BL.const (-t n)))),
    integral_mul_const]
  change b n + m n * -(b n / m n) = 0
  field_simp
  ring

end GCOT
