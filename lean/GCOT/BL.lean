import GCOT.SmallLoc

/-!
# Bounded Lipschitz functions
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GCOT

/-- Bounded Lipschitz real functions. -/
def BL {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) : Prop :=
  (∃ L : ℝ≥0, LipschitzWith L f) ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M

namespace BL

variable {E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E'] {f g : E → ℝ}

lemma continuous (hf : BL f) : Continuous f := hf.1.choose_spec.continuous

lemma const (c : ℝ) : BL fun _ : E => c := ⟨⟨0, LipschitzWith.const c⟩, |c|, fun _ => le_rfl⟩

lemma mul (hf : BL f) (hg : BL g) : BL fun x => f x * g x := by
  obtain ⟨⟨L, hL⟩, M, hM⟩ := hf
  obtain ⟨⟨L', hL'⟩, M', hM'⟩ := hg
  refine ⟨⟨(|M| * L' + |M'| * L).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, |M| * |M'|,
    fun x => ?_⟩
  · have h1 := hL.dist_le_mul x y
    have h2 := hL'.dist_le_mul x y
    rw [Real.dist_eq] at h1 h2 ⊢
    rw [Real.coe_toNNReal _ (by positivity)]
    have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [e]
    calc _ ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ |M| * (L' * dist x y) + |M'| * (L * dist x y) :=
          add_le_add (mul_le_mul ((hM x).trans (le_abs_self _)) h2 (abs_nonneg _) (abs_nonneg _))
            (mul_le_mul ((hM' y).trans (le_abs_self _)) h1 (abs_nonneg _) (abs_nonneg _))
      _ = _ := by ring
  · rw [abs_mul]
    exact mul_le_mul ((hM x).trans (le_abs_self _)) ((hM' x).trans (le_abs_self _)) (abs_nonneg _)
      (abs_nonneg _)

lemma const_mul (c : ℝ) (hf : BL f) : BL fun x => c * f x := (BL.const c).mul hf

lemma pow (hf : BL f) (n : ℕ) : BL fun x => f x ^ n := by
  induction n with
  | zero => simpa using BL.const (E := E) 1
  | succ n ih => simp_rw [pow_succ]; exact ih.mul hf

lemma comp (hf : BL f) {L : ℝ≥0} {h : E' → E} (hh : LipschitzWith L h) : BL (f ∘ h) := by
  obtain ⟨⟨L', hL'⟩, M, hM⟩ := hf
  exact ⟨⟨L' * L, hL'.comp hh⟩, M, fun x => hM _⟩

lemma uniform {A : Type*} [Fintype A] {u : A → E → ℝ} (h : ∀ a, BL (u a)) :
    ∃ (L : ℝ≥0) (M : ℝ), (∀ a, LipschitzWith L (u a)) ∧ ∀ a x, |u a x| ≤ M := by
  choose L hL using fun a => (h a).1
  choose M hM using fun a => (h a).2
  refine ⟨∑ a, L a, ∑ a, |M a|, fun a => (hL a).weaken ?_, fun a x => ?_⟩
  · exact Finset.single_le_sum (f := L) (fun _ _ => bot_le) (Finset.mem_univ a)
  · exact ((hM a x).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun a => |M a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))

end BL

end GCOT
