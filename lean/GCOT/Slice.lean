import GCOT.OneBody

/-!
# Slices and transport of derivatives

* `Flow.Reg.slice`: for a function `v (p, z)` of finite energy, almost all the functions `v (p, ·)` have a finite
  energy, and their derivative is the one of `v`.
* `Flow.Reg.comp_mp`: derivatives are transported by equivariant measure preserving maps.
* `GC.ob_deriv`: the derivative in the one-body picture.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

namespace Flow

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma Reg.comp_mp {Z' : Type*} [MeasurableSpace Z'] {ν' : Measure Z'} {τ' : Flow Z' ν'} {e : Z' → Z}
    (he : MeasurePreserving e ν' ν) (hc : ∀ t z, e (τ'.act t z) = τ.act t (e z)) {f : Z → E}
    (h : τ.Reg f) : τ'.Reg (f ∘ e) ∧ ∀ᵐ z ∂ν', τ'.deriv (f ∘ e) z = τ.deriv f (e z) := by
  have hr : τ'.Reg (f ∘ e) := by
    refine ⟨h.meas.comp he.measurable, ?_, by rw [energy_comp τ τ' he hc h.meas]; exact h.en⟩
    have := he.lintegral_comp (h.meas.eNorm.pow_const 2)
    rw [show ∫⁻ z, ‖(f ∘ e) z‖ₑ ^ 2 ∂ν' = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν from this]
    exact h.sq
  refine ⟨hr, ?_⟩
  obtain ⟨φ₁, h1, h2⟩ := h.exists_subseq strictMono_id
  obtain ⟨φ₂, h3, h4⟩ := hr.exists_subseq h1
  filter_upwards [he.quasiMeasurePreserving.ae h2, h4] with z a1 a2
  refine tendsto_nhds_unique a2 ((a1.comp h3.tendsto_atTop).congr fun n => ?_)
  show (2 : ℝ) ^ _ • (f (τ.act _ (e z)) - f (e z)) = (2 : ℝ) ^ _ • (f (e (τ'.act _ z)) - f (e z))
  rw [hc]; rfl

variable [SFinite ν] {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

lemma lintegral_energy_slice {v : P × Z → E} (hv : Measurable v) :
    ∫⁻ p, τ.energy (fun z => v (p, z)) ∂μ = (τ.prodRight μ).energy v := by
  have hq : ∀ k, Measurable fun x : P × Z => ‖v (x.1, τ.act (step k) x.2) - v x‖ₑ ^ 2 := fun k =>
    ((hv.comp (measurable_fst.prodMk ((τ.mp _).measurable.comp measurable_snd))).sub hv).eNorm.pow_const 2
  have hm : ∀ k, Measurable fun p => τ.quot (fun z => v (p, z)) k := fun k =>
    ((hq k).lintegral_prod_right').const_mul _
  have hmono : Monotone fun k p => τ.quot (fun z => v (p, z)) k := fun k l hkl p =>
    τ.quot_mono (hv.comp measurable_prodMk_left) hkl
  unfold energy
  rw [lintegral_iSup hm hmono]
  congr 1; ext1 k
  unfold quot incr
  rw [lintegral_const_mul _ (hq k).lintegral_prod_right']
  congr 1
  exact (lintegral_prod _ (hq k).aemeasurable).symm

/-- **Slices.** -/
theorem Reg.slice {v : P × Z → E} (h : (τ.prodRight μ).Reg v) :
    ∀ᵐ p ∂μ, τ.Reg (fun z => v (p, z)) ∧
      ∀ᵐ z ∂ν, (τ.prodRight μ).deriv v (p, z) = τ.deriv (fun z => v (p, z)) z := by
  have hm : Measurable fun x => ‖v x‖ₑ ^ 2 := h.meas.eNorm.pow_const 2
  have h1 : ∀ᵐ p ∂μ, ∫⁻ z, ‖v (p, z)‖ₑ ^ 2 ∂ν ≠ ∞ := by
    have := h.sq
    rw [lintegral_prod _ hm.aemeasurable] at this
    filter_upwards [ae_lt_top hm.lintegral_prod_right' this] with p hp using hp.ne
  have h2 : ∀ᵐ p ∂μ, τ.energy (fun z => v (p, z)) ≠ ∞ := by
    have h3 : ∫⁻ p, τ.energy (fun z => v (p, z)) ∂μ ≠ ∞ := by
      rw [lintegral_energy_slice μ h.meas]; exact h.en
    have h4 : Measurable fun p => τ.energy (fun z => v (p, z)) := by
      unfold energy
      refine Measurable.iSup fun k => ?_
      exact Measurable.const_mul (Measurable.lintegral_prod_right'
        (f := fun x : P × Z => ‖v (x.1, τ.act (step k) x.2) - v x‖ₑ ^ 2)
        (((h.meas.comp (measurable_fst.prodMk ((τ.mp _).measurable.comp measurable_snd))).sub
          h.meas).eNorm.pow_const 2)) _
    filter_upwards [ae_lt_top h4 h3] with p hp using hp.ne
  obtain ⟨φ, hφ, h5⟩ := h.exists_subseq strictMono_id
  filter_upwards [h1, h2, Measure.ae_ae_of_ae_prod h5] with p a1 a2 a3
  have hr : τ.Reg (fun z => v (p, z)) := ⟨h.meas.comp measurable_prodMk_left, a1, a2⟩
  refine ⟨hr, ?_⟩
  obtain ⟨ψ, hψ, h6⟩ := hr.exists_subseq hφ
  filter_upwards [a3, h6] with z b1 b2
  exact tendsto_nhds_unique (b1.comp hψ.tendsto_atTop) b2

end Flow

/-! ### Derivatives in the one-body picture -/

lemma ae_sigma_prod {ι : Type} {A : ι → Type} [∀ a, MeasurableSpace (A a)] [Countable ι]
    (m : ∀ a, Measure (A a)) [∀ a, SFinite (m a)] {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    {p : (Σ a, A a) × X → Prop} :
    (∀ᵐ z ∂((sigmaMeas m).prod ν), p z) ↔ ∀ a, ∀ᵐ z ∂((m a).prod ν), p (⟨a, z.1⟩, z.2) := by
  have hmk : ∀ a, Measurable fun z : A a × X => ((⟨a, z.1⟩, z.2) : (Σ a, A a) × X) := fun a =>
    ((measurable_sigma_mk a).comp measurable_fst).prodMk measurable_snd
  constructor
  · intro h a
    set N := toMeasurable ((sigmaMeas m).prod ν) {z | ¬ p z} with hN
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    have h1 : ((sigmaMeas m).prod ν) N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
    rw [← lintegral_indicator_one hNm, lintegral_sigma_prod _ _ (measurable_one.indicator hNm),
      tsum_eq_zero_iff] at h1
    have h2 := h1 a
    have h3 : ((m a).prod ν) ((fun z : A a × X => ((⟨a, z.1⟩, z.2) : (Σ a, A a) × X)) ⁻¹' N) = 0 := by
      rw [← lintegral_indicator_one (hmk a hNm)]; exact h2
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) h3
    show ((⟨a, z.1⟩, z.2) : (Σ a, A a) × X) ∈ N
    exact subset_toMeasurable _ _ hz
  · intro h
    -- null sets in every section
    have h1 : ∀ a, ∃ N, MeasurableSet N ∧ {z : A a × X | ¬ p (⟨a, z.1⟩, z.2)} ⊆ N ∧ ((m a).prod ν) N = 0 :=
      fun a => by
        obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 (h a))
        exact ⟨N, h2, h1, h3⟩
    choose N hN1 hN2 hN3 using h1
    have hm : Measurable fun z : (Σ a, A a) × X => (N z.1.1).indicator (1 : A z.1.1 × X → ℝ≥0∞) (z.1.2, z.2) :=
      measurable_sigma_prod fun a => (measurable_one.indicator (hN1 a)).comp (measurable_fst.prodMk measurable_snd)
    have h2 : ∫⁻ z : (Σ a, A a) × X, (N z.1.1).indicator (1 : A z.1.1 × X → ℝ≥0∞) (z.1.2, z.2)
        ∂((sigmaMeas m).prod ν) = 0 := by
      rw [lintegral_sigma_prod _ _ hm, tsum_eq_zero_iff]
      intro a
      rw [show ∫⁻ z : A a × X, (N a).indicator (1 : A a × X → ℝ≥0∞) (z.1, z.2) ∂((m a).prod ν)
        = ((m a).prod ν) (N a) from lintegral_indicator_one (hN1 a)]
      exact hN3 a
    rw [lintegral_eq_zero_iff hm] at h2
    filter_upwards [h2] with z hz
    by_contra h3
    have h4 : (z.1.2, z.2) ∈ N z.1.1 := hN2 z.1.1 h3
    simp [indicator_of_mem h4] at hz

variable {d q : ℕ} {s : Stat} (Γ : GC d q s)

lemma GC.reg_ob (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (c : Fin d) : (Γ.obF c).Reg Γ.obV := by
  refine ⟨Γ.measurable_obV, ?_, fun h => hk ?_⟩
  · have := Γ.ob_density (φ := 1) measurable_one
    simp only [Pi.one_apply, one_mul, lintegral_const] at this
    rw [this]; exact hd
  · rw [← Γ.ob_kinetic]
    exact ENNReal.sum_eq_top.2 ⟨c, Finset.mem_univ _, h⟩

lemma GC.reg_pa (hk : Γ.kinetic ≠ ∞) (a : PIdx) (c : Fin d) : (Γ.paF a c).Reg (Γ (a.1 + 1)).ψ := by
  refine ⟨(Γ (a.1 + 1)).meas, (Γ (a.1 + 1)).fin, fun h => hk ?_⟩
  refine tsum_eq_top_of_eq_top ⟨a.1 + 1, ?_⟩
  unfold Comp.kinetic kin kinOne
  exact ENNReal.sum_eq_top.2 ⟨a.2, Finset.mem_univ _, ENNReal.sum_eq_top.2 ⟨c, Finset.mem_univ _, h⟩⟩

/-- The derivative in the one-body picture. -/
lemma GC.ob_deriv (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (c : Fin d) (a : PIdx) :
    ∀ᵐ z ∂((restM d q a.1 (Γ (a.1 + 1)).μ).prod volume),
      (Γ.obF c).deriv Γ.obV (⟨a, z.1⟩, z.2) = (Γ.paF a c).deriv (Γ (a.1 + 1)).ψ (ins a.2 z) := by
  obtain ⟨φ₁, h1, h2⟩ := (Γ.reg_ob hk hd c).exists_subseq strictMono_id
  obtain ⟨φ₂, h3, h4⟩ := (Γ.reg_pa hk a c).exists_subseq h1
  have h5 := (ae_sigma_prod (fun a : PIdx => restM d q a.1 (Γ (a.1 + 1)).μ) (volume : Measure (X d))).1 h2 a
  filter_upwards [h5, (measurePreserving_ins a.2 (Γ (a.1 + 1)).μ).quasiMeasurePreserving.ae h4] with z a1 a2
  refine tendsto_nhds_unique ((a1.comp h3.tendsto_atTop).congr fun n => ?_) a2
  show (2 : ℝ) ^ _ • (Γ.obV ((Γ.obF c).act _ (⟨a, z.1⟩, z.2)) - Γ.obV (⟨a, z.1⟩, z.2)) = _
  rw [Γ.ob_act]; rfl

end GCOT
