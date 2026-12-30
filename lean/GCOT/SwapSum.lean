import GCOT.SwapEnergy
import GCOT.SwapCost

/-!
# The sum over tagged exchanges in Theorem C.1

The first variation pairs the original state with the generator. Both
the kinetic and the interaction pairings split over the tagged pairs.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace GCOT.Swap

variable {d q n m : ℕ} {ι P : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace P]

/-- Real pairing of the doubled energy form, with W counting ordered pairs. -/
def pairing (μ : Measure P) [SFinite μ] (ħ : ℝ) (W : (ι → Pt d q) → ℝ≥0∞)
    (f g : P × (ι → Pt d q) → ℂ) : ℝ :=
  2 * ħ^2 * kinCross μ f g +
    ∫ z, (W z.2).toReal * inner ℝ (f z) (g z) ∂μ.prod (confMeas d q ι)

section sum

variable {μ : Measure P} [SFinite μ] {I : Type} {g : I → P × (ι → Pt d q) → ℂ}

private lemma regular_sum (hg : ∀ i, Regular μ (g i)) (S : Finset I) :
    Regular μ (fun z => ∑ i ∈ S, g i z) ∧
      ∀ j c, ∀ᵐ z ∂μ.prod (confMeas d q ι),
        (shift μ q j c).deriv (fun z => ∑ i ∈ S, g i z) z =
          ∑ i ∈ S, (shift μ q j c).deriv (g i) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h : Regular μ (fun _ : P × (ι → Pt d q) => (0 : ℂ)) :=
      ⟨measurable_const, by simp [mass], by simp [kin,kinOne]⟩
    exact ⟨h, fun j c => (h.reg j c).deriv_eq_zero.mono fun _ hz => hz rfl⟩
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨by simpa only [one_smul] using (hg i).perturb ih.1 1, fun j c => ?_⟩
    filter_upwards [((hg i).reg j c).deriv_add (ih.1.reg j c), ih.2 j c] with z hz he
    rw [hz, he]

private lemma kinCross_sum {f : P × (ι → Pt d q) → ℂ}
    (hf : Regular μ f) (hg : ∀ i, Regular μ (g i)) (S : Finset I) :
    kinCross μ f (fun z => ∑ i ∈ S, g i z) = ∑ i ∈ S, kinCross μ f (g i) := by
  unfold kinCross
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hi (i : I) : Integrable (fun z =>
      inner ℝ ((shift μ q j c).deriv f z) ((shift μ q j c).deriv (g i) z))
      (μ.prod (confMeas d q ι)) := by
    have h₁ := hf.reg j c
    have h₂ := (hg i).reg j c
    simpa only [ENNReal.toReal_one, one_mul] using weighted_integrable
      (ν := μ.prod (confMeas d q ι)) (O := fun _ => 1) measurable_const
      ((shift μ q j c).measurable_deriv f) ((shift μ q j c).measurable_deriv (g i))
      (by simpa only [one_mul, h₁.lintegral_deriv] using h₁.en)
      (by simpa only [one_mul, h₂.lintegral_deriv] using h₂.en)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [(regular_sum hg S).2 j c] with z hz
  rw [hz, inner_sum]

end sum

/-- Sum the individual contributions to the first variation. Only the
full interaction needs to be finite on the original wave function. -/
lemma gen_sum (μ : Measure P) [SFinite μ] (ħ : ℝ) {w : X d → ℝ≥0∞}
    {a : Family d n m} {f : P × (Fin n ⊕ Fin m → Pt d q) → ℂ}
    (hw : Measurable w) (ha : ∀ i, BL (a i)) (hf : Regular μ f)
    (hfin : expect μ f (pairSum w Finset.univ) ≠ ∞) :
    Regular μ (gen a f) ∧
      pairing μ ħ (internal w) f (gen a f) = ∑ i, pairing μ ħ (internal w) f (term a i f) := by
  have hg (i) := hf.term ha i
  refine ⟨(regular_sum hg Finset.univ).1, ?_⟩
  have hfull {g : P × (Fin n ⊕ Fin m → Pt d q) → ℂ}
      (h : expect μ g (pairSum w Finset.univ) ≠ ∞) : expect μ g (internal w) ≠ ∞ :=
    ne_top_of_le_ne_top h (lintegral_mono fun z => mul_le_mul_left (internal_le w z.2) _)
  have hi (i : Fin n × Fin m) : Integrable (fun z =>
      (internal w z.2).toReal * inner ℝ (f z) (term a i f z))
      (μ.prod (confMeas d q (Fin n ⊕ Fin m))) := by
    obtain ⟨M,hM⟩ := (ha i).2
    have ht : expect μ (term a i f) (pairSum w Finset.univ) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      (expect_term_le μ hf.meas i hM (measurable_pairSum hw _) (total_perm w (exchange i)))
    exact weighted_integrable ((measurable_internal hw).comp measurable_snd)
      hf.meas (hg i).meas (hfull hfin) (hfull ht)
  unfold pairing gen
  rw [kinCross_sum hf hg, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [inner_sum, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]

end GCOT.Swap
end
