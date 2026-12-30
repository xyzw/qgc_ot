import GCOT.Bumps
import GCOT.Unique
import GCOT.Balance

/-!
# The geometry of the example with an unbounded number of particles (`thm:unb_example`)

The cost is `w(x) = min(1, (|x₁| - |x₂|)₊)`. It vanishes on the cone `|x₁| ≤ |x₂|`. The `k`-th group consists of `k + 1`
small balls aligned in the direction `x₂`, so that the differences of two points in different balls of the same group are
in the cone. The different groups are separated in the direction `x₁`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d : ℕ}

/-- The cost. -/
noncomputable def coneW (c₀ c₁ : Fin d) (x : X d) : ℝ := min 1 (max 0 (|x c₀| - |x c₁|))

section cost

variable (c₀ c₁ : Fin d)

lemma continuous_coord (c : Fin d) : Continuous fun x : X d => x c := by fun_prop

lemma continuous_coneW : Continuous (coneW c₀ c₁) := by
  unfold coneW
  exact continuous_const.min (continuous_const.max ((continuous_coord c₀).abs.sub (continuous_coord c₁).abs))

lemma coneW_even (x : X d) : coneW c₀ c₁ (-x) = coneW c₀ c₁ x := by unfold coneW; simp

lemma coneW_nonneg (x : X d) : 0 ≤ coneW c₀ c₁ x := le_min zero_le_one (le_max_left _ _)

lemma coneW_le_one (x : X d) : coneW c₀ c₁ x ≤ 1 := min_le_left _ _

lemma coneW_eq_zero {x : X d} (h : |x c₀| ≤ |x c₁|) : coneW c₀ c₁ x = 0 := by
  unfold coneW; rw [max_eq_left (by linarith), min_eq_right zero_le_one]

lemma coneW_pos {x : X d} (h : |x c₁| < |x c₀|) : 0 < coneW c₀ c₁ x :=
  lt_min zero_lt_one (lt_max_of_lt_right (by linarith))

end cost

/-- The index of the balls. -/
abbrev BIx := Σ k : ℕ, Fin (k + 1)

/-- The radius of the balls of the group `k`. -/
noncomputable def rad (k : ℕ) : ℝ := (1 / 4) ^ k / 32

lemma rad_pos (k : ℕ) : 0 < rad k := by unfold rad; positivity

/-- The centers. -/
noncomputable def cen (c₀ c₁ : Fin d) (i : BIx) : X d :=
  ((1 / 2 : ℝ) ^ i.1) • coord c₀ + (4 * rad i.1 * (i.2 : ℕ)) • coord c₁

/-- The balls. -/
noncomputable def bal (c₀ c₁ : Fin d) (i : BIx) : Set (X d) := Metric.ball (cen c₀ c₁ i) (rad i.1)

section geom

variable {c₀ c₁ : Fin d} (hc : c₀ ≠ c₁)

lemma abs_apply_le (x : X d) (c : Fin d) : |x c| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x c

include hc

lemma bal_coord {i : BIx} {x : X d} (hx : x ∈ bal c₀ c₁ i) :
    |x c₀ - (1 / 2) ^ i.1| < rad i.1 ∧ |x c₁ - 4 * rad i.1 * (i.2 : ℕ)| < rad i.1 := by
  unfold bal at hx
  rw [mem_ball_iff_norm] at hx
  have h0 := (abs_apply_le (x - cen c₀ c₁ i) c₀).trans_lt hx
  have h1 := (abs_apply_le (x - cen c₀ c₁ i) c₁).trans_lt hx
  have e0 : (x - cen c₀ c₁ i) c₀ = x c₀ - (1 / 2) ^ i.1 := by
    unfold cen coord; simp [hc]
  have e1 : (x - cen c₀ c₁ i) c₁ = x c₁ - 4 * rad i.1 * (i.2 : ℕ) := by
    unfold cen coord; simp [Ne.symm hc]
  rw [e0] at h0; rw [e1] at h1
  exact ⟨h0, h1⟩

lemma geo_same {k : ℕ} {j j' : Fin (k + 1)} (hj : j ≠ j') {x y : X d} (hx : x ∈ bal c₀ c₁ ⟨k, j⟩) (hy : y ∈ bal c₀ c₁ ⟨k, j'⟩) :
    |(x - y) c₀| < |(x - y) c₁| := by
  obtain ⟨a0, a1⟩ := bal_coord hc hx
  obtain ⟨b0, b1⟩ := bal_coord hc hy
  simp only at a0 a1 b0 b1
  have hr := rad_pos k
  have e0 : (x - y) c₀ = x c₀ - y c₀ := rfl
  have e1 : (x - y) c₁ = x c₁ - y c₁ := rfl
  rw [e0, e1]
  have h0 : |x c₀ - y c₀| < 2 * rad k := by
    rw [abs_lt] at a0 b0 ⊢; constructor <;> linarith [a0.1, a0.2, b0.1, b0.2]
  have h1 : 2 * rad k < |x c₁ - y c₁| := by
    have hne : (j : ℕ) ≠ (j' : ℕ) := fun h => hj (Fin.ext h)
    rw [abs_lt] at a1 b1
    rcases lt_or_gt_of_ne hne with h | h
    · have h2 : ((j : ℕ) : ℝ) + 1 ≤ (j' : ℕ) := by exact_mod_cast h
      have h3 : 4 * rad k * ((j : ℕ) + 1 : ℝ) ≤ 4 * rad k * (j' : ℕ) := mul_le_mul_of_nonneg_left h2 (by linarith)
      rw [lt_abs]; right; linarith [a1.1, a1.2, b1.1, b1.2]
    · have h2 : ((j' : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      have h3 : 4 * rad k * ((j' : ℕ) + 1 : ℝ) ≤ 4 * rad k * (j : ℕ) := mul_le_mul_of_nonneg_left h2 (by linarith)
      rw [lt_abs]; left; linarith [a1.1, a1.2, b1.1, b1.2]
  linarith

lemma geo_lt {i i' : BIx} (hi : i.1 < i'.1) {x y : X d} (hx : x ∈ bal c₀ c₁ i) (hy : y ∈ bal c₀ c₁ i') :
    |(x - y) c₁| < |(x - y) c₀| := by
  obtain ⟨a0, a1⟩ := bal_coord hc hx
  obtain ⟨b0, b1⟩ := bal_coord hc hy
  have e0 : (x - y) c₀ = x c₀ - y c₀ := rfl
  have e1 : (x - y) c₁ = x c₁ - y c₁ := rfl
  rw [e0, e1]
  -- the sizes
  have key : ∀ i : BIx, 0 ≤ 4 * rad i.1 * (i.2 : ℕ) ∧ 4 * rad i.1 * (i.2 : ℕ) ≤ (1 / 2) ^ i.1 / 8 ∧ rad i.1 ≤ (1 / 2) ^ i.1 / 32 := by
    intro i
    have h1 : ((i.2 : ℕ) : ℝ) ≤ 2 ^ i.1 := by
      have h2 : (i.2 : ℕ) ≤ i.1 := Nat.lt_succ_iff.1 i.2.2
      have h3 : i.1 < 2 ^ i.1 := Nat.lt_two_pow_self
      exact_mod_cast h2.trans h3.le
    have h4 : ((1 : ℝ) / 4) ^ i.1 = (1 / 2) ^ i.1 * (1 / 2) ^ i.1 := by rw [← mul_pow]; norm_num
    have h5 : ((1 : ℝ) / 2) ^ i.1 * 2 ^ i.1 = 1 := by rw [← mul_pow]; norm_num
    have h6 : (0 : ℝ) < (1 / 2) ^ i.1 := by positivity
    have h7 : ((1 : ℝ) / 2) ^ i.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨by have := rad_pos i.1; positivity, ?_, ?_⟩
    · unfold rad
      calc 4 * ((1 / 4) ^ i.1 / 32) * ((i.2 : ℕ) : ℝ) ≤ 4 * ((1 / 4) ^ i.1 / 32) * 2 ^ i.1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / 2) ^ i.1 * ((1 / 2) ^ i.1 * 2 ^ i.1) / 8 := by rw [h4]; ring
        _ = _ := by rw [h5, mul_one]
    · unfold rad
      rw [h4]
      have := mul_le_mul_of_nonneg_left h7 h6.le
      linarith
  obtain ⟨k0, k1, k2⟩ := key i
  obtain ⟨l0, l1, l2⟩ := key i'
  have hp : (0 : ℝ) < (1 / 2) ^ i.1 := by positivity
  have hp' : ((1 : ℝ) / 2) ^ i'.1 ≤ (1 / 2) ^ i.1 / 2 := by
    have : ((1 : ℝ) / 2) ^ i'.1 ≤ (1 / 2) ^ (i.1 + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
    rw [pow_succ] at this; linarith
  rw [abs_lt] at a0 a1 b0 b1
  have h0 : (1 / 2) ^ i.1 / 4 < |x c₀ - y c₀| := by
    rw [lt_abs]; left; linarith [a0.1, b0.2]
  have h1 : |x c₁ - y c₁| < (1 / 2) ^ i.1 / 4 := by
    rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, b1.1, b1.2]
  linarith

lemma geo_diff {i i' : BIx} (hi : i.1 ≠ i'.1) {x y : X d} (hx : x ∈ bal c₀ c₁ i) (hy : y ∈ bal c₀ c₁ i') :
    |(x - y) c₁| < |(x - y) c₀| := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact geo_lt hc h hx hy
  · have := geo_lt hc h hy hx
    have e : ∀ c, |(x - y) c| = |(y - x) c| := fun c => abs_sub_comm (x c) (y c)
    rw [e, e]; exact this

lemma bal_disjoint {i i' : BIx} (hi : i ≠ i') : Disjoint (bal c₀ c₁ i) (bal c₀ c₁ i') := by
  rw [Set.disjoint_left]
  intro x hx hy
  by_cases h : i.1 = i'.1
  · obtain ⟨k, j⟩ := i
    obtain ⟨k', j'⟩ := i'
    simp only at h
    subst h
    have := geo_same hc (fun h => hi (by rw [h])) hx hy
    simp at this
  · have := geo_diff hc h hx hy
    simp at this

omit hc in
/-- Two points of the same ball which interact. -/
lemma geo_self (hc : c₀ ≠ c₁) (i : BIx) : ∃ x ∈ bal c₀ c₁ i, ∃ y ∈ bal c₀ c₁ i, 0 < coneW c₀ c₁ (x - y) := by
  have hr := rad_pos i.1
  have hcoord : ‖(coord c₀ : X d)‖ = 1 := by unfold coord; simp
  refine ⟨cen c₀ c₁ i + (rad i.1 / 2) • coord c₀, ?_, cen c₀ c₁ i, Metric.mem_ball_self hr, coneW_pos _ _ ?_⟩
  · unfold bal
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, hcoord, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [add_sub_cancel_left]
    unfold coord
    simp [Ne.symm hc, hr.ne']

omit hc in
lemma bal_subset (i : BIx) : bal c₀ c₁ i ⊆ Metric.closedBall 0 3 := by
  intro x hx
  unfold bal at hx
  rw [mem_ball_iff_norm] at hx
  rw [mem_closedBall_zero_iff]
  have hcoord : ∀ c : Fin d, ‖(coord c : X d)‖ = 1 := fun c => by unfold coord; simp
  have h4 : rad i.1 ≤ 1 / 32 := by
    unfold rad
    have : ((1 : ℝ) / 4) ^ i.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h5 : 4 * rad i.1 * (i.2 : ℕ) ≤ 1 := by
    have h1 : ((i.2 : ℕ) : ℝ) ≤ 4 ^ i.1 := by
      have h2 : (i.2 : ℕ) ≤ i.1 := Nat.lt_succ_iff.1 i.2.2
      have h3 : i.1 < 4 ^ i.1 := Nat.lt_pow_self (by norm_num)
      exact_mod_cast h2.trans h3.le
    unfold rad
    calc 4 * ((1 / 4) ^ i.1 / 32) * ((i.2 : ℕ) : ℝ) ≤ 4 * ((1 / 4) ^ i.1 / 32) * 4 ^ i.1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((1 / 4) ^ i.1 * 4 ^ i.1) / 8 := by ring
      _ = 1 / 8 := by rw [← mul_pow]; norm_num
      _ ≤ 1 := by norm_num
  have h6 : ‖cen c₀ c₁ i‖ ≤ 2 := by
    unfold cen
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hcoord, hcoord, mul_one, mul_one, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by have := rad_pos i.1; positivity)]
    have : ((1 : ℝ) / 2) ^ i.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  calc ‖x‖ = ‖(x - cen c₀ c₁ i) + cen c₀ c₁ i‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - cen c₀ c₁ i‖ + ‖cen c₀ c₁ i‖ := norm_add_le _ _
    _ ≤ 3 := by linarith

end geom

/-! ### The probabilistic argument -/

/-- Suppose that `N k j ≤ 1` almost surely, that two different groups are never occupied at the same time, and that the
average of `N k j` is `t k`, with `∑ t k = 1`. Then almost surely exactly one group is occupied, and completely. -/
lemma groups {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hP : P univ = 1) {N : (k : ℕ) → Fin (k + 1) → Ω → ℕ}
    (hN : ∀ k j, Measurable (N k j)) {t : ℕ → ℝ≥0∞} (ht : ∑' k, t k = 1) (h1 : ∀ k j, ∀ᵐ ω ∂P, N k j ω ≤ 1)
    (h2 : ∀ k k', k ≠ k' → ∀ j j', ∀ᵐ ω ∂P, N k j ω = 0 ∨ N k' j' ω = 0) (h3 : ∀ k j, ∫⁻ ω, N k j ω ∂P = t k) :
    (∀ᵐ ω ∂P, ∃ k, (∀ j, N k j ω = 1) ∧ ∀ k', k' ≠ k → ∀ j, N k' j ω = 0) ∧ ∀ k, P {ω | ∀ j, N k j ω = 1} = t k := by
  set g : ℕ → Ω → ℕ := fun k ω => Finset.univ.sup fun j => N k j ω with hg
  have hgm : ∀ k, Measurable (g k) := fun k =>
    (measurable_of_countable fun v : Fin (k + 1) → ℕ => Finset.univ.sup v).comp (Measurable.of_eval fun j => hN k j)
  have hgm' : ∀ k, Measurable fun ω => (g k ω : ℝ≥0∞) := fun k => (measurable_of_countable _).comp (hgm k)
  have hNm' : ∀ k j, Measurable fun ω => (N k j ω : ℝ≥0∞) := fun k j => (measurable_of_countable _).comp (hN k j)
  have hle : ∀ k j ω, N k j ω ≤ g k ω := fun k j ω => Finset.le_sup (f := fun j => N k j ω) (Finset.mem_univ j)
  have A1 : ∀ᵐ ω ∂P, ∀ k j, N k j ω ≤ 1 := ae_all_iff.2 fun k => ae_all_iff.2 fun j => h1 k j
  have A2 : ∀ᵐ ω ∂P, ∀ k k', k ≠ k' → ∀ j j', N k j ω = 0 ∨ N k' j' ω = 0 := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun k' => ?_
    by_cases h : k = k'
    · exact Eventually.of_forall fun ω h' => absurd h h'
    · filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 fun j' => h2 k k' h j j'] with ω hω _ using hω
  have B1 : ∀ᵐ ω ∂P, ∀ k, g k ω ≤ 1 := by
    filter_upwards [A1] with ω hω k using Finset.sup_le fun j _ => hω k j
  have B2 : ∀ᵐ ω ∂P, ∀ k k', k ≠ k' → g k ω ≠ 0 → g k' ω = 0 := by
    filter_upwards [A2] with ω hω k k' hk h0
    obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ, N k j ω ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 (Nat.eq_zero_of_le_zero (Finset.sup_le fun j hj => (hcon j hj).le))
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j' _ => ?_)
    exact ((hω k k' hk j j').resolve_left hj).le
  have B3 : ∀ᵐ ω ∂P, ∑' k, (g k ω : ℝ≥0∞) ≤ 1 := by
    filter_upwards [B1, B2] with ω b1 b2
    by_cases h0 : ∀ k, g k ω = 0
    · simp [h0]
    · push Not at h0
      obtain ⟨k, hk⟩ := h0
      rw [tsum_eq_single k fun k' hk' => by rw [b2 k k' (Ne.symm hk') hk]; simp]
      exact_mod_cast b1 k
  have C1 : ∀ k, t k ≤ ∫⁻ ω, g k ω ∂P := fun k => by
    rw [← h3 k 0]
    exact lintegral_mono fun ω => by exact_mod_cast hle k 0 ω
  have C2 : ∑' k, ∫⁻ ω, g k ω ∂P ≤ 1 := by
    rw [← lintegral_tsum fun k => (hgm' k).aemeasurable]
    calc _ ≤ ∫⁻ _, 1 ∂P := lintegral_mono_ae B3
      _ = 1 := by rw [MeasureTheory.lintegral_one, hP]
  have C3 : ∀ k, t k = ∫⁻ ω, g k ω ∂P := fun k =>
    tsum_eq_of_le C1 (ne_top_of_le_ne_top (by simp) C2) (by rw [ht]; exact C2) k
  have htfin : ∀ k, t k ≠ ∞ := fun k => ne_top_of_le_ne_top (by rw [ht]; simp : ∑' k, t k ≠ ∞) (le_tsum t k)
  have D1 : ∀ᵐ ω ∂P, ∀ k j, (N k j ω : ℝ≥0∞) = g k ω := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun j => ?_
    refine ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall fun ω => Nat.cast_le.2 (hle k j ω))
      (by rw [h3]; exact htfin k) (hgm' k).aemeasurable ?_
    rw [← C3, h3]
  have D2 : (fun ω => ∑' k, (g k ω : ℝ≥0∞)) =ᵐ[P] fun _ => 1 := by
    have e : ∫⁻ ω, ∑' k, (g k ω : ℝ≥0∞) ∂P = 1 := by
      rw [lintegral_tsum fun k => (hgm' k).aemeasurable, ← ht]
      exact tsum_congr fun k => (C3 k).symm
    refine ae_eq_of_ae_le_of_lintegral_le B3 (by rw [e]; simp) aemeasurable_const ?_
    rw [e, MeasureTheory.lintegral_one, hP]
  have E : ∀ᵐ ω ∂P, ∀ k j, (g k ω = 1 ↔ N k j ω = 1) := by
    filter_upwards [D1] with ω hω k j
    have := hω k j
    norm_cast at this
    rw [this]
  constructor
  · filter_upwards [B1, B2, D1, D2] with ω b1 b2 c1 c2
    have h0 : ∃ k, g k ω ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at c2
    obtain ⟨k, hk⟩ := h0
    have hN' : ∀ k j, N k j ω = g k ω := fun k j => by exact_mod_cast c1 k j
    refine ⟨k, fun j => ?_, fun k' hk' j => ?_⟩
    · rw [hN' k j]; have := b1 k; omega
    · rw [hN' k' j]; exact b2 k k' (Ne.symm hk') hk
  · intro k
    have hm : MeasurableSet {ω | ∀ j, N k j ω = 1} := by
      have : {ω | ∀ j, N k j ω = 1} = ⋂ j, N k j ⁻¹' {1} := by ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun j => hN k j (measurableSet_singleton 1)
    rw [← lintegral_indicator_one hm, C3 k]
    refine lintegral_congr_ae ?_
    filter_upwards [B1, D1] with ω b1 c1
    have hN' : ∀ j, N k j ω = g k ω := fun j => by exact_mod_cast c1 k j
    by_cases h : g k ω = 1
    · rw [indicator_of_mem (by intro j; rw [hN' j, h]), h]; simp
    · have h0 : g k ω = 0 := by have := b1 k; omega
      rw [indicator_of_notMem (fun h' => h (by rw [← hN' 0]; exact h' 0)), h0]; simp

end GCOT
