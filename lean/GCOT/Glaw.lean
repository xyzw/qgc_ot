import GCOT.Beta

/-!
# The grand-canonical law of the positions

The law of the positions of the particles in a grand-canonical state, as a measure on the disjoint
union `⋃_K (ℝ^d)^K`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- Configurations with an arbitrary number of particles. -/
abbrev Cfg (d : ℕ) := Σ K : ℕ, Fin K → X d

section

variable {d q : ℕ} {s : Stat}

lemma measurable_mk (K : ℕ) : Measurable fun Y : Fin K → X d => (⟨K, Y⟩ : Cfg d) :=
  Measurable.of_le_map (iInf_le _ K)

lemma measurable_of_mk {E : Type*} [MeasurableSpace E] {f : Cfg d → E}
    (h : ∀ K, Measurable fun Y : Fin K → X d => f ⟨K, Y⟩) : Measurable f := by
  intro A hA
  exact (MeasurableSpace.measurableSet_iInf.2 fun K => h K hA)

lemma Comp.plaw_ac {n : ℕ} (C : Comp d q s n) : C.plaw ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have hm : Measurable (A.indicator (1 : (Fin n → X d) → ℝ≥0∞)) := measurable_one.indicator hA
  have hae : ∀ᵐ x : Fin n → X d, x ∉ A := measure_eq_zero_iff_ae_notMem.1 h0
  rw [← lintegral_indicator_one hA]
  have hmp : Measurable fun z : Fin n → Pt d q => A.indicator (1 : (Fin n → X d) → ℝ≥0∞) (pos z) :=
    hm.comp measurable_pos
  unfold Comp.plaw
  rw [lintegral_map hm measurable_pos, C.lintegral_law hmp]
  unfold Comp.ex expect
  rw [← lintegral_zero (μ := C.μ.prod (confMeas d q (Fin n)))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos (q := q) C.μ hae] with z hz
  rw [Set.indicator_of_notMem hz, zero_mul]

lemma Comp.lintegral_plaw_sum {n : ℕ} (C : Comp d q s n) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ Y, ∑ k, φ (Y k) ∂C.plaw = ∫⁻ x, φ x ∂C.dens := by
  have h1 : Measurable fun Y : Fin n → X d => ∑ k, φ (Y k) := by fun_prop
  unfold Comp.plaw
  rw [lintegral_map h1 measurable_pos, C.lintegral_dens hφ, ← C.lintegral_law (measurable_oneSum hφ _)]
  rfl

/-- The grand-canonical law of the positions. -/
noncomputable def GC.glaw (Γ : GC d q s) : Measure (Cfg d) :=
  Measure.sum fun K => (Γ K).plaw.map fun Y => ⟨K, Y⟩

variable (Γ : GC d q s)

lemma GC.lintegral_glaw {F : Cfg d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ c, F c ∂Γ.glaw = ∑' K, ∫⁻ Y, F ⟨K, Y⟩ ∂(Γ K).plaw := by
  unfold GC.glaw
  rw [lintegral_sum_measure]
  exact tsum_congr fun K => lintegral_map hF (measurable_mk K)

lemma GC.glaw_univ : Γ.glaw Set.univ = Γ.tot := by
  have := Γ.lintegral_glaw (F := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, Comp.plaw_univ] at this
  exact this

lemma ae_map_mk {K : ℕ} {μ : Measure (Fin K → X d)} {p : Cfg d → Prop} (h : ∀ᵐ Y ∂μ, p ⟨K, Y⟩) :
    ∀ᵐ c ∂(μ.map fun Y => (⟨K, Y⟩ : Cfg d)), p c := by
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  -- the image of a measurable set is measurable
  set B : Set (Cfg d) := {c | ∀ hc : c.1 = K, (hc ▸ c.2) ∈ A} ∩ {c | c.1 = K} with hB
  have hBm : MeasurableSet B := by
    have : Measurable fun c : Cfg d => (c ∈ B) := by
      refine measurable_of_mk fun K' => ?_
      by_cases hK : K' = K
      · subst hK
        have e : (fun Y : Fin K' → X d => ((⟨K', Y⟩ : Cfg d) ∈ B)) = fun Y => Y ∈ A := by
          ext1 Y; simp [hB]
        rw [e]; exact hA2.mem
      · have e : (fun Y : Fin K' → X d => ((⟨K', Y⟩ : Cfg d) ∈ B)) = fun _ => False := by
          ext1 Y; simp [hB, hK]
        rw [e]; exact measurable_const
    exact measurableSet_setOfPred.2 this
  rw [ae_iff]
  have h2 : (μ.map fun Y => (⟨K, Y⟩ : Cfg d)) (B ∪ {c | c.1 ≠ K}) = 0 := by
    have hm2 : MeasurableSet {c : Cfg d | c.1 ≠ K} := by
      have : Measurable fun c : Cfg d => (c.1 ≠ K) :=
        measurable_of_mk fun K' => (measurable_const : Measurable fun _ : Fin K' → X d => (K' ≠ K))
      exact measurableSet_setOfPred.2 this
    rw [Measure.map_apply (measurable_mk K) (hBm.union hm2)]
    refine measure_mono_null ?_ hA3
    intro Y hY
    simpa [hB] using hY
  refine measure_mono_null ?_ h2
  rintro ⟨K', Y⟩ hY
  by_cases hK : K' = K
  · subst hK
    refine Or.inl ⟨fun hc => ?_, rfl⟩
    exact hA1 hY
  · exact Or.inr hK

lemma GC.ae_glaw {p : Cfg d → Prop} (h : ∀ K, ∀ᵐ Y ∂(Γ K).plaw, p ⟨K, Y⟩) : ∀ᵐ c ∂Γ.glaw, p c := by
  unfold GC.glaw
  exact Measure.ae_sum_iff.2 fun K => ae_map_mk (h K)

lemma GC.isProbabilityMeasure_glaw (h : Γ.tot = 1) : IsProbabilityMeasure Γ.glaw :=
  ⟨by rw [Γ.glaw_univ, h]⟩

lemma GC.lintegral_glaw_sum {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ c, ∑ k, φ (c.2 k) ∂Γ.glaw = ∫⁻ x, φ x ∂Γ.dens := by
  have hm : Measurable fun c : Cfg d => ∑ k, φ (c.2 k) := measurable_of_mk fun K => by
    show Measurable fun Y : Fin K → X d => ∑ k, φ (Y k)
    fun_prop
  rw [Γ.lintegral_glaw hm, Γ.lintegral_dens]
  exact tsum_congr fun K => (Γ K).lintegral_plaw_sum hφ

end
end GCOT
