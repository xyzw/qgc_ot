import GCOT.TripleKernelBase
import GCOT.SwapCost
import GCOT.ExcInsert

/-!
# Separating the third particle from the spectator potentials
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace GCOT.Triple

variable {n m : ℕ} {s : Stat} {Γ : GC 3 1 s} {w : X 3 → ℝ≥0∞}

private lemma left_sum (i : Fin (n+1)) (F : Fin (n+1) ⊕ Fin m → ℝ) :
    (∑ j ∈ (leftS (n+1) m).erase (.inl i), F j) =
      ∑ l, F (.inl (i.succAbove l)) := by
  have he : (∑ j ∈ leftS (n+1) m, F j) = ∑ j, F (Sum.inl j) := by
    symm
    refine Finset.sum_bij (fun k _ => Sum.inl k) (by simp) (by simp) ?_ (by simp)
    rintro (j | j) hj
    · exact ⟨j, Finset.mem_univ _, rfl⟩
    · simp at hj
  rw [Fin.sum_univ_succAbove _ i, ← Finset.add_sum_erase _ _ (inl_mem_leftS i)] at he
  exact add_left_cancel he

private lemma right_sum (j : Fin (m+1)) (F : Fin n ⊕ Fin (m+1) → ℝ) :
    (∑ l ∈ (leftS n (m+1))ᶜ.erase (.inr j), F l) =
      ∑ l, F (.inr (j.succAbove l)) := by
  have he := sum_leftS_compl _ _ F
  rw [Fin.sum_univ_succAbove _ j, ← Finset.add_sum_erase _ _ (by simp : Sum.inr j ∈ (leftS n (m+1))ᶜ)] at he
  exact add_left_cancel he

def field (w : X 3 → ℝ≥0∞) (a : Fin n → X 3) (b : Fin m → X 3) (x : X 3) : ℝ :=
  (∑ l, (w (x - a l)).toReal) - ∑ l, (w (x - b l)).toReal

def diff (w : X 3 → ℝ≥0∞) (V : X 3 → ℝ) (z x y : X 3) : ℝ :=
  ((w (x-z)).toReal + V x) - ((w (y-z)).toReal + V y)

theorem delta_joint (i : Fin (n+2)) (k : Fin (n+1)) (j : Fin (m+1)) (p : A Γ n × D Γ m) :
    (fun z x y => Swap.delta w (i,j) (joint Γ i k j p z x y)) =
      diff w (field w (fun l => (p.1.2.1 l).1) (fun l => (p.2.2.1 l).1)) := by
  funext z x y
  unfold Swap.delta
  rw [left_sum, right_sum, Fin.sum_univ_succAbove _ k]
  simp only [joint, Sum.elim_inl, Sum.elim_inr, insert2, insertZ, ins, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, diff, field, Finset.sum_sub_distrib]
  ring

end GCOT.Triple
end
