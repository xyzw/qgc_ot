import GCOT.Master
import GCOT.Convex

/-!
# Variations preserving the particle number

Unlike a grand-canonical minimizer, a minimizer of the Lieb functional can only
be compared to mixtures of components of its own particle number.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GCOT
namespace Comp

variable {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞}

/-- An optimizer of the mixed-state constrained search at fixed particle number. -/
structure IsCanonical (ħ : ℝ) (w : X d → ℝ≥0∞) (C : Comp d q s N) : Prop where
  trace_eq : C.trace = 1
  finite : C.energy ħ w ≠ ∞
  optimal : ∀ D : Comp d q s N, D.trace = 1 → D.dens = C.dens → C.energy ħ w ≤ D.energy ħ w

theorem isCanonical_iff (C : Comp d q s N) :
    C.IsCanonical ħ w ↔ C.trace = 1 ∧ C.energy ħ w ≠ ∞ ∧
      C.energy ħ w = canonicalE d q s ħ (pairC w) N C.dens := by
  constructor
  · intro h
    exact ⟨h.trace_eq, h.finite, le_antisymm
      (le_iInf fun D => le_iInf fun ht => le_iInf fun hd => h.optimal D ht hd)
      (iInf_le_of_le C (iInf_le_of_le h.trace_eq (iInf_le_of_le rfl le_rfl)))⟩
  · rintro ⟨ht, hf, he⟩
    refine ⟨ht, hf, fun D hD hd => ?_⟩
    rw [he]
    exact iInf_le_of_le D (iInf_le_of_le hD (iInf_le_of_le hd le_rfl))

lemma exists_sum_same (ħ : ℝ) (hw : Measurable w) {A : Type*} [DecidableEq A]
    (T : Finset A) (C : A → Comp d q s N) :
    ∃ D : Comp d q s N, D.trace = ∑ a ∈ T, (C a).trace ∧ D.dens = ∑ a ∈ T, (C a).dens ∧
      D.energy ħ w ≤ ∑ a ∈ T, (C a).energy ħ w := by
  induction T using Finset.induction_on with
  | empty => exact ⟨zero d q s N, by simp, by simp, by simp [energy]⟩
  | insert a T ha ih =>
    obtain ⟨D, ht, hd, he⟩ := ih
    refine ⟨(C a).add D, ?_, ?_, ?_⟩
    · rw [trace_add, ht, Finset.sum_insert ha]
    · rw [dens_add, hd, Finset.sum_insert ha]
    · rw [Finset.sum_insert ha]
      refine le_trans ?_ (add_le_add_right he _)
      unfold energy
      rw [cost_add hw, add_add_add_comm (_ * _) ((C a).cost w) (_ * _), ← mul_add]
      exact add_le_add_left (mul_le_mul_right (kinetic_add_le _ _) _) _

/-- Extraction with a prescribed cardinality, so all competitors inhabit the same sector. -/
theorem extract_fixed {ι : Type} [Fintype ι] [DecidableEq ι] {P : Type}
    [MeasurableSpace P] (μ : Measure P) [SFinite μ] (S : Finset ι) (hS : S.card = N)
    {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f) (hfin : mass μ f ≠ ∞) (hadm : s.Adm S f) :
    ∃ D : Comp d q s N, D.trace = mass μ f ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂D.dens = expect μ f (oneSum φ S)) ∧
      (∀ w : X d → ℝ≥0∞, Measurable w → (∀ x, w (-x) = w x) →
        2 * D.cost w = expect μ f (pairSum w S)) ∧
      D.kinetic ≤ ∑ i ∈ S, kinOne μ i f := by
  subst N
  exact exists_comp s μ S hf hfin hadm

end Comp
/-- **Variational inequality for the separation of particles.** -/
theorem Comp.IsCanonical.master {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {N : ℕ} {B : Comp d q s N} (h : B.IsCanonical ħ w)
    {A : Type} [Fintype A] [DecidableEq A] {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    (S : A → Finset ι) (hcard : ∀ a, (S a).card = N) (hcard' : ∀ a, (S a)ᶜ.card = N)
    {f : A → P × (ι → Pt d q) → ℂ} (hf : ∀ a, Measurable (f a))
    (h1 : ∀ a, s.Adm (S a) (f a)) (h2 : ∀ a, s.Adm (S a)ᶜ (f a))
    (hm : ∑ a, mass μ (f a) = B.trace * B.trace)
    (hd : ∀ φ : X d → ℝ≥0∞, Measurable φ → ∑ a, expect μ (f a) (oneSum φ Finset.univ)
      = B.trace * ∫⁻ x, φ x ∂B.dens + B.trace * ∫⁻ x, φ x ∂B.dens) :
    2 * (B.trace * B.energy ħ w + B.trace * B.energy ħ w)
      ≤ ∑ a, (2 * (ENNReal.ofReal (ħ ^ 2) * kin μ (f a))
        + (expect μ (f a) (pairSum w (S a)) + expect μ (f a) (pairSum w (S a)ᶜ))) := by
  have htN := B.trace_ne_top
  have htK := B.trace_ne_top
  have hmf : ∀ a, mass μ (f a) ≠ ∞ := fun a =>
    ne_top_of_le_ne_top (hm ▸ ENNReal.mul_ne_top htK htN)
      (Finset.single_le_sum (f := fun a => mass μ (f a)) (fun _ _ => bot_le) (Finset.mem_univ a))
  choose C hC1 hC2 hC3 hC4 using fun a => Comp.extract_fixed μ (S a) (hcard a) (hf a) (hmf a) (h1 a)
  choose C' hC1' hC2' hC3' hC4' using fun a => Comp.extract_fixed μ (S a)ᶜ (hcard' a) (hf a) (hmf a) (h2 a)
  let D (a : A) := (C a).add (C' a)
  obtain ⟨R, hR1, hR2, hR3⟩ := Comp.exists_sum_same ħ hw Finset.univ D
  have ht : R.trace = 2 := by
    rw [hR1]
    simp only [D, Comp.trace_add, hC1, hC1', Finset.sum_add_distrib, hm, h.trace_eq]
    norm_num
  have hdens : (R.smul 2⁻¹).dens = B.dens := by
    refine Comp.measure_ext_lintegral fun φ hφ => ?_
    rw [Comp.dens_smul, lintegral_smul_measure, hR2, lintegral_finsetSum_measure]
    have hD : ∀ a, ∫⁻ x, φ x ∂(D a).dens = expect μ (f a) (oneSum φ Finset.univ) := by
      intro a
      rw [show (D a).dens = _ from Comp.dens_add _ _, lintegral_add_measure, hC2 a φ hφ, hC2' a φ hφ]
      unfold expect
      have hmeas : Measurable fun z : P × (ι → Pt d q) => oneSum φ (S a) z.2 * ‖f a z‖ₑ ^ 2 :=
        ((measurable_oneSum hφ _).comp measurable_snd).mul ((hf a).eNorm.pow_const 2)
      rw [← lintegral_add_left hmeas]
      refine lintegral_congr fun z => ?_
      rw [← add_mul]; congr 1
      exact Finset.sum_add_sum_compl (S a) _
    simp_rw [hD]
    rw [hd φ hφ, h.trace_eq, one_mul, ← two_mul, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv_two,
      ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)]
  have htrace : (R.smul 2⁻¹).trace = 1 := by
    rw [Comp.trace_smul, ht, ENNReal.coe_inv_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have key := h.optimal _ htrace hdens
  rw [Comp.energy_smul, ENNReal.coe_inv_two] at key
  have key2 := mul_le_mul_right key 2
  rw [ENNReal.mul_inv_cancel_left (by norm_num) (by norm_num)] at key2
  rw [h.trace_eq, one_mul, ← two_mul]
  refine (mul_le_mul_right (key2.trans hR3) 2).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hD : (D a).energy ħ w ≤ (C a).energy ħ w + (C' a).energy ħ w := by
    unfold D Comp.energy
    rw [Comp.cost_add hw, add_add_add_comm (_ * _) ((C a).cost w) (_ * _), ← mul_add]
    gcongr
    exact Comp.kinetic_add_le _ _
  refine le_trans (mul_le_mul_right hD 2) ?_
  have hk : (C a).kinetic + (C' a).kinetic ≤ kin μ (f a) := by
    refine (add_le_add (hC4 a) (hC4' a)).trans (le_of_eq ?_)
    exact Finset.sum_add_sum_compl (S a) _
  rw [← hC3 a w hw hwe, ← hC3' a w hw hwe]
  unfold Comp.energy
  calc 2 * (ENNReal.ofReal (ħ ^ 2) * (C a).kinetic + (C a).cost w
        + (ENNReal.ofReal (ħ ^ 2) * (C' a).kinetic + (C' a).cost w))
      = 2 * (ENNReal.ofReal (ħ ^ 2) * ((C a).kinetic + (C' a).kinetic))
        + (2 * (C a).cost w + 2 * (C' a).cost w) := by ring
    _ ≤ _ := by gcongr

end GCOT

