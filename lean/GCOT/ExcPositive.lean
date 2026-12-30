import GCOT.ExcVanish
import GCOT.Unique

/-!
# Positivity of the excess for bosons (after `thm:exc_vanishing`)
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise

set_option linter.unusedSectionVars false

namespace GCOT

variable {d : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞} {f : X d → ℝ} {ρ : Measure (X d)}

/-- For bosons, with a positive probability all the particles of a component are in `B`. -/
lemma GC.IsMinimizer.all_in (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hH : StrH f ρ w) {Γ : GC d 1 .boson}
    (h : Γ.IsMinimizer ħ w) (hd : Γ.dens = ρ) {n : ℕ} (hn : n ∈ Γ.supp) {B : Set (X d)} (hB : IsOpen B)
    (hne : B.Nonempty) (hBU : B ⊆ {x | 0 < f x}) : ¬ ∀ᵐ z ∂(Γ n).law, ¬ ∀ j, (z j).1 ∈ B := by
  intro h0
  set E : Set (Fin n → Pt d 1) := {z | ∀ j, (z j).1 ∈ B} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋂ j, (fun z : Fin n → Pt d 1 => (z j).1) ⁻¹' B := by ext z; simp [hE]
    rw [this]
    exact MeasurableSet.iInter fun j => (measurable_fst.comp (measurable_pi_apply j)) hB.measurableSet
  have hFm : Measurable (E.indicator (1 : (Fin n → Pt d 1) → ℝ≥0∞)) := measurable_one.indicator hEm
  have h1 : (Γ n).ex (E.indicator 1) = 0 := by
    rw [← (Γ n).lintegral_law hFm, lintegral_indicator_one hEm]
    simpa [ae_iff] using h0
  rw [← (Γ n).lintegral_amp_mul hFm] at h1
  have hm : Measurable fun z => E.indicator (1 : (Fin n → Pt d 1) → ℝ≥0∞) z * ‖(Γ n).amp z‖ₑ ^ 2 :=
    hFm.mul ((Flow.measurable_marg (Γ n).μ (Γ n).meas).eNorm.pow_const 2)
  have h2 := ae_conf.1 ((lintegral_eq_zero_iff hm).1 h1) 0
  have h3 := h.positive hħ hw hwe hH hd hn 0
  have h4 : ∀ᵐ x : Fin n → X d, x ∉ powO B n := by
    filter_upwards [h2, h3] with x a1 a2 hx
    have hx' := mem_powO.1 hx
    have hmem : withSpin (0 : Fin n → Fin 1) x ∈ E := fun j => hx' j
    simp only [Pi.zero_apply] at a1
    rw [indicator_of_mem hmem, Pi.one_apply, one_mul] at a1
    have a3 := a2 (mem_powO.2 fun j => hBU (hx' j))
    have a4 : (Γ n).amp (withSpin 0 x) = 0 := by simpa using a1
    exact a3.ne' a4
  have h5 : volume (powO B n) = 0 := by simpa [ae_iff] using h4
  unfold powO at h5
  rw [volume_pi_pi, Finset.prod_eq_zero_iff] at h5
  obtain ⟨_, _, h6⟩ := h5
  exact (hB.measure_pos volume hne).ne' h6

/-- **Positivity of the excess for bosons** (after `thm:exc_vanishing`), for a connected open set `B ⊂ {ρ > 0}`. -/
theorem GC.IsMinimizer.exc_positive_open (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hH : StrH f ρ w)
    {Γ : GC d 1 .boson} (h : Γ.IsMinimizer ħ w) (hd : Γ.dens = ρ) (hs : ¬ Γ.supp ⊆ {0, 1}) {B : Set (X d)} (hB : IsOpen B)
    (hBc : IsPreconnected B) (hBU : B ⊆ {x | 0 < f x}) (hwB : ¬ ∃ C : ℝ≥0∞, ∀ᵐ z, z ∈ B - B → w z = C) :
    0 < ∫⁻ x in B, Γ.theta x := by
  rw [pos_iff_ne_zero]
  intro h0
  have hθ : ∀ᵐ x, x ∈ B → Γ.theta x = 0 := by
    rw [← ae_restrict_iff' hB.measurableSet]
    exact (lintegral_eq_zero_iff Γ.measurable_theta).1 h0
  have hne : B.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    subst hcon
    exact hwB ⟨0, Eventually.of_forall fun z hz => by simp at hz⟩
  obtain ⟨n, hn, hn2⟩ := not_subset.1 hs
  have hn2' : 2 ≤ n := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn2
    omega
  have h1 := (h.exc_vanishing hħ hw hwe hB hBc (ρ := fun x => f x ^ 2) ((hH.cont.pow 2).continuousOn)
    (fun x hx => pow_pos (hBU hx) 2) (by rw [hd, hH.sqrt.dens, restrict_withDensity hB.measurableSet]) hwB hθ).1 n
  refine h.all_in hħ hw hwe hH hd hn hB hne hBU ?_
  filter_upwards [h1] with z hz hall
  classical
  unfold numIn at hz
  rw [Finset.filter_true_of_mem (fun i _ => hall i), Finset.card_univ, Fintype.card_fin] at hz
  omega

/-- **Positivity of the excess for bosons** (after `thm:exc_vanishing`). -/
theorem GC.IsMinimizer.exc_positive (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hH : StrH f ρ w)
    {Γ : GC d 1 .boson} (h : Γ.IsMinimizer ħ w) (hd : Γ.dens = ρ) (hs : ¬ Γ.supp ⊆ {0, 1}) (x : X d) (r : ℝ)
    (hBU : Metric.ball x r ⊆ {x | 0 < f x})
    (hwB : ¬ ∃ C : ℝ≥0∞, ∀ᵐ z, z ∈ Metric.ball x r - Metric.ball x r → w z = C) :
    0 < ∫⁻ y in Metric.ball x r, Γ.theta y :=
  h.exc_positive_open hħ hw hwe hH hd hs Metric.isOpen_ball (convex_ball x r).isPreconnected hBU hwB

end GCOT
