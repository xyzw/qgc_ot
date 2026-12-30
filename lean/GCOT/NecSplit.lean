import GCOT.NecState
import GCOT.DisjProd

/-!
# Splitting the configurations

If the density is supported in the union of two sets at a positive distance, then the kinetic energy is the sum of the ones of the two parts of
the wave function, where all the particles are in the second set and where some particle is in the first set.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d q n : ℕ} {s : Stat}

/-- The part of a component in a symmetric set of configurations. -/
noncomputable def Comp.cutP (C : Comp d q s n) (P : Set (Fin n → Pt d q)) (hP : MeasurableSet P)
    (hs : ∀ (π : Equiv.Perm (Fin n)) z, z ∘ π ∈ P ↔ z ∈ P) : Comp d q s n where
  Ω := C.Ω
  mΩ := C.mΩ
  μ := C.μ
  sf := C.sf
  ψ := (Prod.snd ⁻¹' P).indicator C.ψ
  meas := C.meas.indicator (measurable_snd hP)
  symm := fun π ω z => by
    by_cases hz : z ∈ P
    · rw [indicator_of_mem (show (ω, z) ∈ Prod.snd ⁻¹' P from hz), indicator_of_mem (show (ω, z ∘ π) ∈ Prod.snd ⁻¹' P from (hs π z).2 hz)]
      exact C.symm π ω z
    · rw [indicator_of_notMem (show (ω, z) ∉ Prod.snd ⁻¹' P from hz),
        indicator_of_notMem (show (ω, z ∘ π) ∉ Prod.snd ⁻¹' P from fun h => hz ((hs π z).1 h)), mul_zero]
  fin := by
    refine ne_top_of_le_ne_top C.fin (lintegral_mono fun z => ?_)
    by_cases hz : z ∈ Prod.snd ⁻¹' P
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]; simp

lemma Comp.cutP_law (C : Comp d q s n) {P : Set (Fin n → Pt d q)} (hP : MeasurableSet P)
    (hs : ∀ (π : Equiv.Perm (Fin n)) z, z ∘ π ∈ P ↔ z ∈ P) : (C.cutP P hP hs).law = C.law.restrict P := by
  refine Comp.measure_ext_lintegral fun F hF => ?_
  rw [Comp.lintegral_law _ hF, ← lintegral_indicator hP, C.lintegral_law (hF.indicator hP)]
  unfold Comp.ex expect
  show ∫⁻ z : C.Ω × (Fin n → Pt d q), F z.2 * ‖(Prod.snd ⁻¹' P).indicator C.ψ z‖ₑ ^ 2 ∂(C.μ.prod (confMeas d q (Fin n))) = _
  refine lintegral_congr fun z => ?_
  by_cases hz : z.2 ∈ P
  · rw [indicator_of_mem (show z ∈ Prod.snd ⁻¹' P from hz), indicator_of_mem hz]
  · rw [indicator_of_notMem (show z ∉ Prod.snd ⁻¹' P from hz), indicator_of_notMem hz]; simp

lemma Flow.energy_split {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} (τ : Flow Z ν) {f : Z → ℂ} (hf : Measurable f) {P : Set Z} (hP : MeasurableSet P)
    {K : ℕ} (h : ∀ k, K ≤ k → ∀ z, f z ≠ 0 → f (τ.act (step k) z) ≠ 0 → (τ.act (step k) z ∈ P ↔ z ∈ P)) :
    τ.energy (P.indicator f) + τ.energy (Pᶜ.indicator f) = τ.energy f := by
  have h1 := (τ.tendsto_quot (hf.indicator hP)).add (τ.tendsto_quot (hf.indicator hP.compl))
  refine tendsto_nhds_unique h1 ((τ.tendsto_quot hf).congr' ?_)
  filter_upwards [eventually_ge_atTop K] with k hk
  unfold Flow.quot Flow.incr
  have hm := (τ.mp (step k)).measurable
  have hm2 : Measurable fun z => ‖P.indicator f (τ.act (step k) z) - P.indicator f z‖ₑ ^ 2 :=
    (((hf.indicator hP).comp hm).sub (hf.indicator hP)).eNorm.pow_const 2
  rw [← mul_add, ← lintegral_add_left hm2]
  congr 1
  refine lintegral_congr fun z => ?_
  have h2 := h k hk z
  by_cases a : z ∈ P <;> by_cases b : τ.act (step k) z ∈ P <;> by_cases c : f z = 0 <;> by_cases e : f (τ.act (step k) z) = 0 <;>
    simp_all [indicator]

theorem Comp.exists_split (C : Comp d q s n) {A T : Set (X d)} (hA : MeasurableSet A) (hT : MeasurableSet T) {η : ℝ} (hη : 0 < η)
    (hd : ∀ x ∈ A, ∀ y ∈ T, η ≤ ‖x - y‖) (h : C.dens (A ∪ T)ᶜ = 0) :
    ∃ C₀ C₁ : Comp d q s n, C₀.kinetic + C₁.kinetic = C.kinetic ∧ C.law = C₀.law + C₁.law ∧
      (∀ᵐ z ∂C₀.law, ∀ i, (z i).1 ∈ T) ∧ (∀ᵐ z ∂C₁.law, (∀ i, (z i).1 ∈ A ∪ T) ∧ ∃ i, (z i).1 ∈ A) := by
  obtain ⟨C', hl, hk, hs⟩ := C.clean (hA.union hT).compl h
  have hAT : ∀ x ∈ A, x ∉ T := fun x h1 h2 => by have := hd x h1 x h2; simp at this; linarith
  set P : Set (Fin n → Pt d q) := {z | ∀ i, (z i).1 ∈ T} with hP
  have hPm : MeasurableSet P := by
    have : P = ⋂ k, (fun z : Fin n → Pt d q => (z k).1) ⁻¹' T := by ext z; simp [hP]
    rw [this]; exact MeasurableSet.iInter fun k => (measurable_fst.comp (measurable_pi_apply k)) hT
  have hPs : ∀ (π : Equiv.Perm (Fin n)) z, z ∘ π ∈ P ↔ z ∈ P := fun π z =>
    ⟨fun h1 k => by simpa using h1 (π.symm k), fun h1 k => h1 (π k)⟩
  have hPs' : ∀ (π : Equiv.Perm (Fin n)) z, z ∘ π ∈ Pᶜ ↔ z ∈ Pᶜ := fun π z => not_congr (hPs π z)
  have hAE : ∀ᵐ z ∂C'.law, ∀ i, (z i).1 ∈ A ∪ T := by
    unfold Comp.law
    have hE : MeasurableSet {z : Fin n → Pt d q | ∀ i, (z i).1 ∈ A ∪ T} := by
      have : {z : Fin n → Pt d q | ∀ i, (z i).1 ∈ A ∪ T} = ⋂ k, (fun z : Fin n → Pt d q => (z k).1) ⁻¹' (A ∪ T) := by ext z; simp
      rw [this]; exact MeasurableSet.iInter fun k => (measurable_fst.comp (measurable_pi_apply k)) (hA.union hT)
    rw [ae_map_iff measurable_snd.aemeasurable hE, ae_withDensity_iff C'.measurable_sq]
    refine ae_of_all _ fun z hz i => ?_
    have := hs z (by intro h0; simp [h0] at hz) i
    exact not_not.1 this
  refine ⟨C'.cutP P hPm hPs, C'.cutP Pᶜ hPm.compl hPs', ?_, ?_, ?_, ?_⟩
  · rw [← hk]
    unfold Comp.kinetic kin kinOne
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 tendsto_step).2 η hη)
    have key := ((partFlow d q (Fin n) i (coord c)).prodRight C'.μ).energy_split C'.meas (P := Prod.snd ⁻¹' P) (measurable_snd hPm) (K := K) ?_
    · exact key
    · intro k hk z h1 h2
      have a1 := hs _ h1
      have a2 := hs _ h2
      set z' := ((partFlow d q (Fin n) i (coord c)).prodRight C'.μ).act (step k) z with hz'
      have a3 : ∀ j, ‖(z.2 j).1 - (z'.2 j).1‖ < η := fun j => by
        have : (z'.2 j).1 = if j = i then (z.2 j).1 + step k • coord c else (z.2 j).1 := by
          rw [hz']; unfold Flow.prodRight partFlow
          simp only [moveOne_apply]
          split_ifs <;> simp [Pt.shift]
        rw [this]
        split_ifs
        · rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (step_pos k).le]
          simpa using hK k hk
        · simpa using hη
      have a4 : ∀ j, (z'.2 j).1 ∈ T ↔ (z.2 j).1 ∈ T := fun j => by
        have b1 : (z.2 j).1 ∈ A ∪ T := not_not.1 (a1 j)
        have b2 : (z'.2 j).1 ∈ A ∪ T := not_not.1 (a2 j)
        constructor
        · intro b3
          rcases b1 with b1 | b1
          · exact absurd (hd _ b1 _ b3) (not_le.2 (a3 j))
          · exact b1
        · intro b3
          rcases b2 with b2 | b2
          · have := hd _ b2 _ b3
            rw [norm_sub_rev] at this
            exact absurd this (not_le.2 (a3 j))
          · exact b2
      exact forall_congr' a4
  · rw [Comp.cutP_law, Comp.cutP_law, ← hl, Measure.restrict_add_restrict_compl hPm]
  · rw [Comp.cutP_law]; exact ae_restrict_mem hPm
  · rw [Comp.cutP_law]
    filter_upwards [ae_restrict_mem hPm.compl, ae_restrict_of_ae hAE] with z h1 h2
    refine ⟨h2, ?_⟩
    have h3 : ¬ ∀ i, (z i).1 ∈ T := h1
    push Not at h3
    obtain ⟨i, hi⟩ := h3
    exact ⟨i, (h2 i).resolve_right hi⟩

end GCOT
