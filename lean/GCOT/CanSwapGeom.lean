import GCOT.DiagBound

/-!
# Fixed-particle exchanges between two independent copies

A branch selects a pair of particles and exchanges them. The two new groups both
have the prescribed cardinality, including in the branch where nothing changes.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal


namespace GCOT

variable {d q N : ℕ} {s : Stat}

/-- The joint position law of two independent copies. -/
noncomputable def Comp.swapLaw (C : Comp d q s N) : Measure (Fin N ⊕ Fin N → X d) :=
  (C.plaw.prod C.plaw).map joinP

instance (C : Comp d q s N) : IsFiniteMeasure (C.swapLaw) := by unfold Comp.swapLaw; infer_instance

lemma Comp.lintegral_swapLaw (C : Comp d q s N) {H : (Fin N ⊕ Fin N → X d) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x ∂(C.swapLaw) = ∫⁻ x, ∫⁻ y, H (joinP (x, y)) ∂C.plaw ∂C.plaw := by
  have hm : Measurable fun p => H (joinP (d := d) (N := N) (K := N) p) := hH.comp measurable_joinP
  unfold Comp.swapLaw
  rw [lintegral_map hH measurable_joinP]
  exact lintegral_prod _ hm.aemeasurable

lemma Comp.expect_swap_pos (C : Comp d q s N) {H : (Fin N ⊕ Fin N → X d) → ℝ≥0∞} (hH : Measurable H) :
    expect (C.μ.prod C.μ) (tens C.ψ C.ψ) (fun z => H (pos z))
      = ∫⁻ x, H x ∂(C.swapLaw) := by
  have hHj := hH.comp (measurable_joinP (d := d) (N := N) (K := N))
  have hHp : Measurable fun z : Fin N ⊕ Fin N → Pt d q => H (pos z) := hH.comp measurable_pos
  rw [C.lintegral_swapLaw hH]
  refine (expect_tens C C hHp).trans ?_
  unfold Comp.plaw
  have h1 : Measurable fun x => ∫⁻ y, H (joinP (x, y)) ∂(C.law.map pos) :=
    hHj.lintegral_prod_right'
  rw [lintegral_map h1 measurable_pos]
  refine lintegral_congr fun x => ?_
  have h2 : Measurable fun y => H (joinP (pos x, y)) := hHj.comp measurable_prodMk_left
  rw [lintegral_map h2 measurable_pos]
  refine lintegral_congr fun y => ?_
  congr 1
  ext1 i; cases i <;> rfl

lemma Comp.swapLaw_ac (C : Comp d q s N) : C.swapLaw ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have hm : Measurable (A.indicator (1 : (Fin N ⊕ Fin N → X d) → ℝ≥0∞)) :=
    measurable_one.indicator hA
  rw [← lintegral_indicator_one hA, ← C.expect_swap_pos hm]
  have hae : ∀ᵐ x : Fin N ⊕ Fin N → X d, x ∉ A := measure_eq_zero_iff_ae_notMem.1 h0
  unfold expect
  rw [← lintegral_zero (μ := (C.μ.prod C.μ).prod (confMeas d q (Fin N ⊕ Fin N)))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos (q := q) (C.μ.prod C.μ) hae] with z hz
  rw [Set.indicator_of_notMem hz, zero_mul]


/-- The two marks transform under relabelling of their respective copies. -/
def SwapEquivar (u : Fin N × Fin N → (Fin N ⊕ Fin N → X d) → ℝ) : Prop :=
  ∀ (π σ : Equiv.Perm (Fin N)) i x,
    u i (x ∘ Equiv.Perm.sumCongr π σ) = u (π i.1, σ i.2) x

/-- Each incoming particle is separated from its new companions. -/
def SwapSep (r : ℝ) (u : Fin N × Fin N → (Fin N ⊕ Fin N → X d) → ℝ) : Prop :=
  ∀ i x, u i x ≠ 0 →
    (∀ j, j ≠ i.2 → r ≤ dist (x (Sum.inl i.1)) (x (Sum.inr j))) ∧
    (∀ j, j ≠ i.1 → r ≤ dist (x (Sum.inr i.2)) (x (Sum.inl j)))

namespace CanSwap

def group (N : ℕ) : Option (Fin N × Fin N) → Finset (Fin N ⊕ Fin N)
  | none => leftS N N
  | some i => insert (Sum.inr i.2) ((leftS N N).erase (Sum.inl i.1))

@[simp] lemma left_mem (i : Fin N × Fin N) (j : Fin N) :
    Sum.inl j ∈ group N (some i) ↔ j ≠ i.1 := by simp [group]

@[simp] lemma right_mem (i : Fin N × Fin N) (j : Fin N) :
    Sum.inr j ∈ group N (some i) ↔ j = i.2 := by simp [group]

lemma group_compl (i : Fin N × Fin N) :
    (group N (some i))ᶜ = insert (Sum.inl i.1) ((leftS N N)ᶜ.erase (Sum.inr i.2)) := by
  ext j; cases j <;> simp

lemma left_card (N : ℕ) : (leftS N N).card = N := by
  suffices (leftS N N).card = Fintype.card (Fin N) by simpa using this
  rw [← Finset.card_univ]
  symm
  refine Finset.card_bij (fun i _ => Sum.inl i) (fun i _ => inl_mem_leftS i)
    (fun i _ j _ h => Sum.inl.inj h) ?_
  rintro (j | j) hj
  · exact ⟨j, Finset.mem_univ _, rfl⟩
  · simp at hj

lemma group_card (a : Option (Fin N × Fin N)) : (group N a).card = N := by
  cases a with
  | none => exact left_card _
  | some i =>
    rw [group, Finset.card_insert_of_notMem (by simp),
      Finset.card_erase_of_mem (inl_mem_leftS _), left_card]
    have := i.1.isLt
    omega

lemma group_compl_card (a : Option (Fin N × Fin N)) : (group N a)ᶜ.card = N := by
  rw [Finset.card_compl, group_card, Fintype.card_sum, Fintype.card_fin]
  omega

noncomputable def loss (w : X d → ℝ≥0∞) (i : Fin N × Fin N) (z : Fin N ⊕ Fin N → Pt d q) :
    ℝ≥0∞ :=
  selfInt w i.1 z +
    ∑ j ∈ (leftS N N)ᶜ.erase (Sum.inr i.2), w ((z (Sum.inr i.2)).1 - (z j).1)

noncomputable def gain (w : X d → ℝ≥0∞) (i : Fin N × Fin N) (z : Fin N ⊕ Fin N → Pt d q) :
    ℝ≥0∞ :=
  (∑ j ∈ (leftS N N).erase (Sum.inl i.1), w ((z (Sum.inr i.2)).1 - (z j).1)) +
    ∑ j ∈ (leftS N N)ᶜ.erase (Sum.inr i.2), w ((z (Sum.inl i.1)).1 - (z j).1)

lemma measurable_loss {w : X d → ℝ≥0∞} (hw : Measurable w) (i : Fin N × Fin N) :
    Measurable (loss (q := q) w i) := by unfold loss selfInt; fun_prop

lemma measurable_gain {w : X d → ℝ≥0∞} (hw : Measurable w) (i : Fin N × Fin N) :
    Measurable (gain (q := q) w i) := by unfold gain; fun_prop

lemma gain_le {w : X d → ℝ≥0∞} {r : ℝ} {u : Fin N × Fin N → (Fin N ⊕ Fin N → X d) → ℝ}
    (hv : SwapSep r u) (i : Fin N × Fin N) (z : Fin N ⊕ Fin N → Pt d q) (hz : u i (pos z) ≠ 0) :
    gain w i z ≤ 2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r := by
  obtain ⟨h₁, h₂⟩ := hv i _ hz
  unfold gain
  have hc : (leftS N N)ᶜ.card = N := group_compl_card none
  calc _ ≤ (∑ _j ∈ (leftS N N).erase (Sum.inl i.1), supW w r) +
            ∑ _j ∈ (leftS N N)ᶜ.erase (Sum.inr i.2), supW w r := by
          apply add_le_add
          · refine Finset.sum_le_sum ?_
            rintro (j | j) hj
            · apply le_supW
              rw [← dist_eq_norm]
              exact h₂ j (by simpa using hj)
            · simp at hj
          · refine Finset.sum_le_sum ?_
            rintro (j | j) hj
            · simp at hj
            · apply le_supW
              rw [← dist_eq_norm]
              exact h₁ j (by simpa using hj)
    _ = _ := by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_erase_of_mem (inl_mem_leftS _),
        Finset.card_erase_of_mem (by simp), left_card, hc, nsmul_eq_mul, ← two_mul, mul_assoc]

lemma cost_swap {w : X d → ℝ≥0∞} (hwe : ∀ x, w (-x) = w x) (i : Fin N × Fin N)
    (z : Fin N ⊕ Fin N → Pt d q) :
    pairSum w (group N (some i)) z + pairSum w (group N (some i))ᶜ z + 2 * loss w i z =
      pairSum w (leftS N N) z + pairSum w (leftS N N)ᶜ z + 2 * gain w i z := by
  have hc : (Sum.inr i.2 : Fin N ⊕ Fin N) ∈ (leftS N N)ᶜ := by simp
  have hh : pairSum w (leftS N N)ᶜ z = pairSum w ((leftS N N)ᶜ.erase (Sum.inr i.2)) z +
      2 * ∑ j ∈ (leftS N N)ᶜ.erase (Sum.inr i.2), w ((z (Sum.inr i.2)).1 - (z j).1) := by
    simpa only [Finset.insert_erase hc] using
      pairSum_insert hwe (Finset.notMem_erase (Sum.inr i.2) (leftS N N)ᶜ) z
  rw [group_compl, group, pairSum_insert hwe (by simp), pairSum_insert hwe (by simp),
    pairSum_left hwe i.1 z, hh]
  unfold gain loss transS
  ring

end CanSwap
end GCOT
