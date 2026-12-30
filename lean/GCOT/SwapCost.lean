import GCOT.TransferCore

/-!
# Interaction under the exchanges in `lem:exc_swaps`

The full interaction dominates the two internal costs and is invariant under
every exchange. For the internal costs only the pairs containing a tagged
particle contribute to the difference. We count ordered pairs throughout.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace GCOT.Swap

variable {d q n m : ℕ}

/-- Twice the sum of the costs inside the two groups. -/
def internal (w : X d → ℝ≥0∞) (x : Fin n ⊕ Fin m → Pt d q) : ℝ≥0∞ :=
  pairSum w (leftS n m) x + pairSum w (leftS n m)ᶜ x

/-- The signed difference δw of the two tagged potentials. -/
def delta (w : X d → ℝ≥0∞) (i : Fin n × Fin m) (x : Fin n ⊕ Fin m → Pt d q) : ℝ :=
  (∑ j ∈ (leftS n m).erase (Sum.inl i.1),
    ((w ((x (Sum.inl i.1)).1 - (x j).1)).toReal - (w ((x (Sum.inr i.2)).1 - (x j).1)).toReal)) -
  ∑ j ∈ (leftS n m)ᶜ.erase (Sum.inr i.2),
    ((w ((x (Sum.inl i.1)).1 - (x j).1)).toReal - (w ((x (Sum.inr i.2)).1 - (x j).1)).toReal)

lemma measurable_internal {w : X d → ℝ≥0∞} (hw : Measurable w) :
    Measurable (internal (q := q) (n := n) (m := m) w) :=
  (measurable_pairSum hw _).add (measurable_pairSum hw _)

lemma measurable_delta {w : X d → ℝ≥0∞} (hw : Measurable w) (i : Fin n × Fin m) :
    Measurable (delta (q := q) w i) := by unfold delta; fun_prop

lemma internal_le (w : X d → ℝ≥0∞) (x : Fin n ⊕ Fin m → Pt d q) :
    internal w x ≤ pairSum w Finset.univ x := by
  unfold internal pairSum
  rw [← Finset.sum_add_sum_compl (leftS n m) (fun i =>
    ∑ j ∈ Finset.univ.erase i, w ((x i).1 - (x j).1))]
  apply add_le_add <;> apply Finset.sum_le_sum <;> intro i _
  all_goals exact Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ (Finset.subset_univ _))

lemma total_perm (w : X d → ℝ≥0∞) (π : Equiv.Perm (Fin n ⊕ Fin m))
    (x : Fin n ⊕ Fin m → Pt d q) :
    pairSum w Finset.univ (x ∘ π) = pairSum w Finset.univ x :=
  pairSum_comp w (fun _ => by simp) x

lemma internal_perm (w : X d → ℝ≥0∞) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (x : Fin n ⊕ Fin m → Pt d q) :
    internal w (x ∘ Equiv.Perm.sumCongr σ τ) = internal w x := by
  unfold internal
  congr 1 <;> apply pairSum_comp <;> intro i <;> cases i <;> simp

private lemma pairSum_tag {ι : Type} [Fintype ι] [DecidableEq ι] {w : X d → ℝ≥0∞}
    (hwe : ∀ x, w (-x) = w x) {S : Finset ι} {a : ι} (ha : a ∈ S)
    {x : ι → Pt d q} (hx : pairSum w S x ≠ ∞) :
    (pairSum w S x).toReal = (pairSum w (S.erase a) x).toReal +
      2 * ∑ j ∈ S.erase a, (w ((x a).1 - (x j).1)).toReal := by
  have he := pairSum_insert hwe (Finset.notMem_erase a S) x
  rw [Finset.insert_erase ha] at he
  have hf := ENNReal.sum_ne_top.mp hx a ha
  rw [he] at hx ⊢
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hx).1 (ENNReal.add_ne_top.mp hx).2,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hf)]

private lemma pairSum_change {ι : Type} [Fintype ι] [DecidableEq ι] {w : X d → ℝ≥0∞}
    (hwe : ∀ x, w (-x) = w x) {S : Finset ι} {a b : ι} (ha : a ∈ S)
    {x y : ι → Pt d q} (hx : pairSum w S x ≠ ∞) (hy : pairSum w S y ≠ ∞)
    (hab : y a = x b) (he : ∀ j ∈ S.erase a, y j = x j) :
    (pairSum w S x).toReal - (pairSum w S y).toReal =
      2 * ∑ j ∈ S.erase a, ((w ((x a).1 - (x j).1)).toReal -
        (w ((x b).1 - (x j).1)).toReal) := by
  have hsame : pairSum w (S.erase a) y = pairSum w (S.erase a) x := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [he i hi, he j (Finset.mem_of_mem_erase hj)]
  rw [pairSum_tag hwe ha hx, pairSum_tag hwe ha hy, hsame, hab,
    add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [he j hj]

/-- Cancellation of all interactions among the untagged particles in Step 3.
Finiteness of the full cost suffices before and after the exchange. -/
theorem internal_swap {w : X d → ℝ≥0∞} (hwe : ∀ x, w (-x) = w x)
    (i : Fin n × Fin m) (x : Fin n ⊕ Fin m → Pt d q) (hx : pairSum w Finset.univ x ≠ ∞) :
    (internal w x).toReal - (internal w (x ∘ Equiv.swap (Sum.inl i.1) (Sum.inr i.2))).toReal =
      2 * delta w i x := by
  let π : Equiv.Perm (Fin n ⊕ Fin m) := Equiv.swap (Sum.inl i.1) (Sum.inr i.2)
  have hy : pairSum w Finset.univ (x ∘ π) ≠ ∞ := (total_perm w π x).trans_ne hx
  obtain ⟨hx₁, hx₂⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hx (internal_le w x))
  obtain ⟨hy₁, hy₂⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hy (internal_le w (x ∘ π)))
  have ha := inl_mem_leftS (K := m) i.1
  have hb : Sum.inr i.2 ∈ (leftS n m)ᶜ := by simp
  have h₁ := pairSum_change hwe ha hx₁ hy₁ (b := Sum.inr i.2) (by simp [π]) (by
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne
      (show j ≠ Sum.inr i.2 from fun h => (Finset.mem_compl.mp hb) (h ▸ hj))])
  have h₂ := pairSum_change hwe hb hx₂ hy₂ (b := Sum.inl i.1) (by simp [π]) (by
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
      (show j ≠ Sum.inl i.1 from fun h => (Finset.mem_compl.mp hj) (h.symm ▸ ha)) hne])
  unfold internal delta
  rw [ENNReal.toReal_add hx₁ hx₂, ENNReal.toReal_add hy₁ hy₂]
  simp only [Finset.sum_sub_distrib] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

end GCOT.Swap
end
