import GCOT.Exclusion
import GCOT.Minimizers
import GCOT.Unique

/-!
# Local pair counts and the linear excess bound (`thm:exc_linear`)

For spinless fermions, exclusion alone gives the coefficient `gap / N` for every
state supported in sectors of at most `N` particles. The two consequences for
the collision probability and the local mass hold for either statistic.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GCOT.GC

variable {d q : ℕ} {s : Stat} (Γ : GC d q s) {B : Set (X d)} {N : ℕ}

/-- The local second factorial moment, counting ordered pairs in `B`. -/
noncomputable def orderedPairs (B : Set (X d)) : ℝ≥0∞ :=
  Γ.exN B fun k => ((k * (k - 1) : ℕ) : ℝ≥0∞)

/-- The probability of finding at least two particles in `B` for a normalized state. -/
noncomputable def collisionProb (B : Set (X d)) : ℝ≥0∞ :=
  Γ.exN B fun k => if 2 ≤ k then 1 else 0

lemma exN_mul (B : Set (X d)) {a : ℝ≥0∞} (ha : a ≠ ∞) (F : ℕ → ℝ≥0∞) :
    Γ.exN B (fun k => a * F k) = a * Γ.exN B F := by
  unfold exN
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold Comp.ex expect
  rw [← lintegral_const_mul' _ _ ha]
  exact lintegral_congr fun _ => mul_assoc _ _ _

lemma exN_mono_of_supp (B : Set (X d)) (hs : ∀ n ∈ Γ.supp, n ≤ N)
    {F G : ℕ → ℝ≥0∞} (h : ∀ k ≤ N, F k ≤ G k) : Γ.exN B F ≤ Γ.exN B G := by
  classical
  refine tsum_le_tsum fun n => ?_
  by_cases ht : (Γ n).trace = 0
  · unfold Comp.ex expect
    apply lintegral_mono_ae
    filter_upwards [(Γ n).ψ_of_trace_zero ht] with z hz
    simp [hz]
  refine lintegral_mono fun z => mul_le_mul_left (h _ ?_) _
  exact (Finset.card_filter_le _ _).trans (by simpa using hs n ht)

lemma orderedPairs_le (B : Set (X d)) (hs : ∀ n ∈ Γ.supp, n ≤ N) :
    Γ.orderedPairs B ≤ N * Γ.exN B (fun k => ((k - 1 : ℕ) : ℝ≥0∞)) := by
  rw [← Γ.exN_mul B (ENNReal.natCast_ne_top N)]
  refine Γ.exN_mono_of_supp B hs fun k hk => ?_
  exact_mod_cast Nat.mul_le_mul_right (k - 1) hk

lemma orderedPairs_ne_top (B : Set (X d)) (ht : Γ.tot = 1) (hs : ∀ n ∈ Γ.supp, n ≤ N) :
    Γ.orderedPairs B ≠ ∞ := by
  have h : Γ.orderedPairs B ≤ Γ.exN B (fun _ => ((N * N : ℕ) : ℝ≥0∞)) := by
    refine Γ.exN_mono_of_supp B hs fun k hk => ?_
    exact_mod_cast Nat.mul_le_mul hk (le_trans (Nat.sub_le _ _) hk)
  rw [Γ.exN_const, ht, mul_one] at h
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) h

lemma orderedPairs_eq_zero (B : Set (X d)) (hs : ∀ n ∈ Γ.supp, n ≤ 1) :
    Γ.orderedPairs B = 0 := by
  have h : Γ.orderedPairs B ≤ Γ.exN B (fun _ => 0) := by
    refine Γ.exN_mono_of_supp B hs fun k hk => ?_
    simp [Nat.sub_eq_zero_of_le hk]
  simpa [Γ.exN_const] using h

lemma collisionProb_le_orderedPairs (B : Set (X d)) :
    2 * Γ.collisionProb B ≤ Γ.orderedPairs B := by
  unfold collisionProb
  rw [← Γ.exN_mul B (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  refine Γ.exN_mono B fun k => ?_
  split_ifs with hk
  · rw [mul_one]
    exact_mod_cast (show 2 ≤ k * (k - 1) from le_trans hk (Nat.le_mul_of_pos_right _ (by omega)))
  · simp

/-- Jensen's bound for the second factorial moment, with truncated subtraction. -/
lemma mass_le_orderedPairs (hB : MeasurableSet B) (ht : Γ.tot = 1) (hd : Γ.dens B ≠ ∞) :
    Γ.dens B * Γ.dens B - Γ.dens B ≤ Γ.orderedPairs B := by
  let m := Γ.dens B
  have hm : m ≠ ∞ := hd
  have h : Γ.exN B (fun k => (m + m) * k) ≤
      Γ.exN B (fun k => (((k * (k - 1) : ℕ) : ℝ≥0∞) + k) + m * m) := by
    refine Γ.exN_mono B fun k => ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hm hm, ENNReal.toReal_add
      (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    cases k with
    | zero => simp [mul_self_nonneg]
    | succ k =>
      rw [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_succ]
      nlinarith [sq_nonneg (m.toReal - (k + 1 : ℝ))]
  rw [Γ.exN_mul B (by finiteness), Γ.exN_add hB, Γ.exN_add hB, Γ.exN_id hB, Γ.exN_const,
    ht, mul_one, add_mul] at h
  apply tsub_le_iff_right.mpr
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top hd hd) h

/-- Both quantitative consequences of any linear bound, for either statistic. -/
theorem linear_excess_consequences (hB : MeasurableSet B) (ht : Γ.tot = 1)
    (hd : Γ.dens B ≠ ∞) {c : ℝ≥0∞}
    (h : c * Γ.orderedPairs B ≤ ∫⁻ x in B, Γ.theta x) :
    c * max (2 * Γ.collisionProb B) (Γ.dens B * Γ.dens B - Γ.dens B) ≤ ∫⁻ x in B, Γ.theta x :=
  (mul_le_mul_right (max_le (Γ.collisionProb_le_orderedPairs B)
    (Γ.mass_le_orderedPairs hB ht hd)) c).trans h

variable [NeZero d]

/-- `thm:exc_linear` for spinless fermions by `thm:exc_exclusion`. No optimality is needed. -/
theorem linear_excess_fermion (Λ : GC d 1 .fermion) (hk : Λ.kinetic ≠ ∞)
    (hd : Λ.dens univ ≠ ∞) (hB : MeasurableSet B) (hN : 0 < N) (hs : ∀ n ∈ Λ.supp, n ≤ N) :
    gap Λ.sqrtD B / N * Λ.orderedPairs B ≤ ∫⁻ x in B, Λ.theta x := by
  refine (mul_le_mul_right (Λ.orderedPairs_le B hs) _).trans ?_
  rw [← mul_assoc, ENNReal.div_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)]
  exact Λ.exclusion hk hd hB

/-- Finite support supplies a single cutoff for all measurable sets for Coulomb minimizers. -/
theorem linear_excess_fermion_coulomb {ħ : ℝ} (hħ : 0 < ħ) {Λ : GC 3 1 .fermion}
    (h : Λ.IsMinimizer ħ coul) :
    ∃ N : ℕ, 0 < N ∧ ∀ B : Set (X 3), MeasurableSet B →
      gap Λ.sqrtD B / N * Λ.orderedPairs B ≤ ∫⁻ x in B, Λ.theta x := by
  obtain ⟨N, hN⟩ := (coulomb_finite_support (by decide) hħ h).bddAbove
  exact ⟨N + 1, Nat.succ_pos _, fun _ hB =>
    Λ.linear_excess_fermion (h.kinetic_ne_top hħ.ne') h.dens_fin hB (Nat.succ_pos _)
      (fun _ hn => (hN hn).trans (Nat.le_succ _))⟩

end GCOT.GC
