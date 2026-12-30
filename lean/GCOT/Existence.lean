import GCOT.CompLim
import GCOT.Excess

/-!
# Existence of optimizers (`thm:existence`)

The costs are general families `c = (c_n)` of measurable functions with values in `[0,∞]`. A stable cost `c_n ≥ -A - B n` is brought to this
form by adding `A + B n`, which only changes the energies by the constant `A + B ρ(ℝ^d)`. The lower semi-continuity of the costs is not
needed, because the minimizing sequences converge strongly.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-! ### General costs -/

/-- The cost of a state for a general family of costs. -/
noncomputable def GC.costE (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) (Γ : GC d q s) : ℝ≥0∞ := ∑' n, (Γ n).ex fun z => c n (pos z)

/-- The energy of a state for a general family of costs. -/
noncomputable def GC.energyE (ħ : ℝ) (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) (Γ : GC d q s) : ℝ≥0∞ :=
  ENNReal.ofReal (ħ ^ 2) * Γ.kinetic + Γ.costE c

/-- The universal functional for a general family of costs. -/
noncomputable def universalE (d q : ℕ) (s : Stat) (ħ : ℝ) (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) (ρ : Measure (X d)) : ℝ≥0∞ :=
  ⨅ (Γ : GC d q s) (_ : Γ.tot = 1) (_ : Γ.dens = ρ), Γ.energyE ħ c

/-- The pairwise costs. -/
noncomputable def pairC (w : X d → ℝ≥0∞) (n : ℕ) (x : Fin n → X d) : ℝ≥0∞ := ∑ j, ∑ k ∈ Finset.Ioi j, w (x j - x k)

lemma GC.energyE_pairC (ħ : ℝ) (w : X d → ℝ≥0∞) (Γ : GC d q s) : Γ.energyE ħ (pairC w) = Γ.energy ħ w := rfl

lemma universalE_pairC (ħ : ℝ) (w : X d → ℝ≥0∞) (ρ : Measure (X d)) : universalE d q s ħ (pairC w) ρ = GC.universalF d q s ħ w ρ := rfl

lemma measurable_pairC {w : X d → ℝ≥0∞} (hw : Measurable w) (n : ℕ) : Measurable (pairC w n) := by unfold pairC; fun_prop

/-! ### Limits of series -/

/-- Limits of series with uniformly small tails. -/
lemma tsum_lim' {a : ℕ → ℕ → ℝ≥0∞} {b : ℕ → ℝ≥0∞} {σ : ℕ → ℝ≥0∞} {S : ℝ≥0∞} (hl : ∀ n, Tendsto (fun k => a k n) atTop (𝓝 (b n)))
    (hS : ∀ k, ∑' n, a k n = σ k) (hσ : Tendsto σ atTop (𝓝 S)) (ht : ∀ η : ℝ≥0∞, 0 < η → ∃ M, ∀ k, ∑' n, a k (n + M) ≤ η) : ∑' n, b n = S := by
  have hfin : ∀ M, Tendsto (fun k => ∑ n ∈ Finset.range M, a k n) atTop (𝓝 (∑ n ∈ Finset.range M, b n)) := fun M =>
    tendsto_finsetSum _ fun n _ => hl n
  have hsplit : ∀ M k, ∑ n ∈ Finset.range M, a k n + ∑' n, a k (n + M) = σ k := fun M k => by
    rw [← hS k]; exact CompleteLattice.summable.sum_add_tsum_nat_add' 
  refine le_antisymm ?_ ?_
  · refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
    exact le_of_tendsto_of_tendsto' (hfin M) hσ fun k => by rw [← hsplit M k]; exact le_self_add
  · refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨M, hM⟩ := ht η (by exact_mod_cast hη)
    have h1 : S ≤ ∑ n ∈ Finset.range M, b n + η := by
      refine le_of_tendsto_of_tendsto' hσ ((hfin M).add_const (η : ℝ≥0∞)) fun k => ?_
      rw [← hsplit M k]; gcongr; exact hM k
    exact h1.trans (add_le_add_left (sum_le_tsum _) _)

lemma tsum_lim {a : ℕ → ℕ → ℝ≥0∞} {b : ℕ → ℝ≥0∞} {S : ℝ≥0∞} (hl : ∀ n, Tendsto (fun k => a k n) atTop (𝓝 (b n)))
    (hS : ∀ k, ∑' n, a k n = S) (ht : ∀ η : ℝ≥0∞, 0 < η → ∃ M, ∀ k, ∑' n, a k (n + M) ≤ η) : ∑' n, b n = S :=
  tsum_lim' hl hS tendsto_const_nhds ht

/-! ### The limit state -/

/-- The bounds on the components of a state. -/
lemma GC.bdd_le {Γ : GC d q s} {ρ : Measure (X d)} {T : ℝ≥0∞} (ht : Γ.tot = 1) (hd : Γ.dens ≤ ρ) (hk : Γ.kinetic ≤ T) (n : ℕ) :
    (Γ n).Bdd ρ T where
  tr := ht ▸ le_tsum (fun n => (Γ n).trace) n
  kin := (le_tsum (fun n => (Γ n).kinetic) n).trans hk
  dens := (Measure.le_sum (fun n => (Γ n).dens) n).trans hd

lemma GC.bdd {Γ : GC d q s} {ρ : Measure (X d)} {T : ℝ≥0∞} (ht : Γ.tot = 1) (hd : Γ.dens = ρ) (hk : Γ.kinetic ≤ T) (n : ℕ) :
    (Γ n).Bdd ρ T := GC.bdd_le ht hd.le hk n

/-- The probability of having many particles. -/
lemma GC.tail_trace (Γ : GC d q s) (M : ℕ) : (M : ℝ≥0∞) * ∑' n, (Γ (n + M)).trace ≤ Γ.dens univ := by
  rw [Γ.dens_univ, ← ENNReal.tsum_mul_left]
  calc ∑' n, (M : ℝ≥0∞) * (Γ (n + M)).trace ≤ ∑' n, ((n + M : ℕ) : ℝ≥0∞) * (Γ (n + M)).trace := by
        refine tsum_le_tsum fun n => ?_
        gcongr; exact Nat.le_add_left _ _
    _ ≤ _ := (CompleteLattice.summable.sum_add_tsum_nat_add' (f := fun n : ℕ => (n : ℝ≥0∞) * (Γ n).trace) (k := M)) ▸ le_add_self

/-- The density of a measurable set. -/
lemma Comp.dens_apply {n : ℕ} (C : Comp d q s n) {A : Set (X d)} (hA : MeasurableSet A) :
    C.dens A = C.ex (oneSum (A.indicator 1) Finset.univ) := by
  rw [← lintegral_indicator_one hA, C.lintegral_dens (measurable_one.indicator hA)]

/-- The tightness in the number of particles. -/
def GC.Tail (_ρ : Measure (X d)) (Γ : ℕ → GC d q s) : Prop :=
  ∀ R : ℕ, ∀ η : ℝ≥0∞, 0 < η → ∃ M, ∀ k, ∑' n, (Γ k (n + M)).dens (Metric.ball 0 R) ≤ η

/-- **The limit state** of a sequence of states with convergent densities. -/
theorem GC.exists_limit' {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {T : ℝ≥0∞} (hT : T ≠ ∞) {Γ : ℕ → GC d q s}
    (ht : ∀ k, (Γ k).tot = 1) (hd : ∀ k, (Γ k).dens ≤ ρ)
    (hdl : ∀ A, MeasurableSet A → Tendsto (fun k => (Γ k).dens A) atTop (𝓝 (ρ A))) (hk : ∀ k, (Γ k).kinetic ≤ T) (htail : GC.Tail ρ Γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ' : GC d q s, (∀ n, Comp.Lim (fun k => Γ (φ k) n) (Γ' n)) ∧ Γ'.tot = 1 ∧ Γ'.dens = ρ ∧
      Γ'.kinetic ≤ liminf (fun k => (Γ (φ k)).kinetic) atTop ∧
      ∀ c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞, (∀ n, Measurable (c n)) → Γ'.costE c ≤ liminf (fun k => (Γ (φ k)).costE c) atTop := by
  have hB : ∀ k n, (Γ k n).Bdd ρ T := fun k n => GC.bdd_le (ht k) (hd k) (hk k) n
  obtain ⟨φ, hφ, Γ', hL⟩ := GC.exists_lim hρ hT Γ hB
  refine ⟨φ, hφ, Γ', hL, ?_, ?_, ?_, ?_⟩
  · refine tsum_lim (a := fun k n => (Γ (φ k) n).trace) (fun n => ?_) (fun k => ht (φ k)) fun η hη => ?_
    · have h1 := (hL n).ex hρ hT (fun k => hB (φ k) n) (F := 1) measurable_one ENNReal.one_ne_top fun _ => le_rfl
      simpa only [← Comp.trace_eq_ex] using h1
    · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hρ hη.ne').ne
      refine ⟨M, fun k => ?_⟩
      have h2 := ((Γ (φ k)).tail_trace M).trans (hd _ univ)
      have hM0 : (M : ℝ≥0∞) ≠ 0 := (zero_le.trans_lt hM).ne'
      by_cases hηt : η = ∞
      · rw [hηt]; exact le_top
      have h3 : ρ univ ≤ M * η := (ENNReal.div_le_iff hη.ne' hηt).1 hM.le
      exact (ENNReal.mul_le_mul_iff_right hM0 (ENNReal.natCast_ne_top M)).1 (h2.trans h3)
  · -- the density of the bounded sets
    have key : ∀ (R : ℕ) (A : Set (X d)), MeasurableSet A → A ⊆ Metric.ball 0 R → Γ'.dens A = ρ A := by
      intro R A hA hAR
      unfold GC.dens
      rw [Measure.sum_apply _ hA]
      refine tsum_lim' (a := fun k n => (Γ (φ k) n).dens A) (fun n => ?_) (fun k => ?_) ((hdl A hA).comp hφ.tendsto_atTop) fun η hη => ?_
      · have hb : ∀ z : Fin n → Pt d q, oneSum (A.indicator 1) Finset.univ z ≤ (n : ℝ≥0∞) := fun z => by
          unfold oneSum
          refine (Finset.sum_le_sum fun i _ => indicator_le_self' (fun _ _ => zero_le) (z i).1).trans (le_of_eq ?_)
          simp
        have h1 := (hL n).ex hρ hT (fun k => hB (φ k) n) (measurable_oneSum (measurable_one.indicator hA) _) (ENNReal.natCast_ne_top n) hb
        simpa only [← Comp.dens_apply _ hA] using h1
      · simp only [Function.comp_apply]; unfold GC.dens; rw [Measure.sum_apply _ hA]
      · obtain ⟨M, hM⟩ := htail R η hη
        exact ⟨M, fun k => (tsum_le_tsum fun n => measure_mono hAR).trans (hM (φ k))⟩
    refine Measure.ext fun A hA => ?_
    have hU : (⋃ R : ℕ, A ∩ Metric.ball 0 R) = A := by
      rw [← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
    have hmono : Monotone fun R : ℕ => A ∩ Metric.ball (0 : X d) R := fun R R' h =>
      inter_subset_inter_right _ (Metric.ball_subset_ball (Nat.cast_le.2 h))
    rw [← hU, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_congr fun R => key R _ (hA.inter Metric.isOpen_ball.measurableSet) inter_subset_right
  · exact (tsum_le_tsum fun n => (hL n).kinetic_le).trans (tsum_liminf_le _)
  · intro c hc
    exact (tsum_le_tsum fun n => (hL n).ex_le hρ hT (fun k => hB (φ k) n) ((hc n).comp measurable_pos)).trans (tsum_liminf_le _)

/-- **The limit state** of a sequence of states with a fixed density. -/
theorem GC.exists_limit {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {T : ℝ≥0∞} (hT : T ≠ ∞) {Γ : ℕ → GC d q s}
    (ht : ∀ k, (Γ k).tot = 1) (hd : ∀ k, (Γ k).dens = ρ) (hk : ∀ k, (Γ k).kinetic ≤ T) (htail : GC.Tail ρ Γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ' : GC d q s, (∀ n, Comp.Lim (fun k => Γ (φ k) n) (Γ' n)) ∧ Γ'.tot = 1 ∧ Γ'.dens = ρ ∧
      Γ'.kinetic ≤ liminf (fun k => (Γ (φ k)).kinetic) atTop ∧
      ∀ c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞, (∀ n, Measurable (c n)) → Γ'.costE c ≤ liminf (fun k => (Γ (φ k)).costE c) atTop :=
  GC.exists_limit' hρ hT ht (fun k => (hd k).le) (fun A _ => by simp_rw [hd]; exact tendsto_const_nhds) hk htail

/-! ### Tightness from super-stability -/

/-- The super-stable costs: on every ball, `ε (∑ 1_K(x_j))² ≤ c_n(x) + D n` for `n` large enough. -/
def SuperStable (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) : Prop :=
  ∀ R : ℕ, ∃ ε : ℝ≥0∞, ε ≠ 0 ∧ ε ≠ ∞ ∧ ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ x : Fin n → X d,
    ε * (∑ j, (Metric.ball (0 : X d) R).indicator 1 (x j)) ^ 2 ≤ c n x + D * n

lemma GC.tail_superStable {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {E : ℝ≥0∞} (hE : E ≠ ∞) {Γ : ℕ → GC d q s}
    (hd : ∀ k, (Γ k).dens = ρ) {c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞} (hcm : ∀ n, Measurable (c n)) (hc : SuperStable c)
    (hcE : ∀ k, (Γ k).costE c ≤ E) : GC.Tail ρ Γ := by
  intro R η hη
  wlog hηt : η ≠ ∞ with H
  · obtain ⟨M, hM⟩ := H hρ hE hd hcm hc hcE R 1 one_pos ENNReal.one_ne_top
    exact ⟨M, fun k => (hM k).trans (by rw [not_not.1 hηt]; exact le_top)⟩
  obtain ⟨ε, hε0, hεt, D, hDt, n₀, hss⟩ := hc R
  set K := E + D * ρ univ with hK
  have hKt : K ≠ ∞ := ENNReal.add_ne_top.2 ⟨hE, ENNReal.mul_ne_top hDt hρ⟩
  have hη2 : η / 2 ≠ 0 := (ENNReal.half_pos hη.ne').ne'
  have hη2t : η / 2 ≠ ∞ := (ENNReal.half_lt_self hη.ne' hηt).ne_top
  -- `L ≥ 2 K / (ε η)`
  obtain ⟨L, hL⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hKt (mul_ne_zero hε0 hη2)).ne
  have hL0 : (L : ℝ≥0∞) ≠ 0 := (zero_le.trans_lt hL).ne'
  have hLt : (L : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top L
  have hLK : K ≤ L * (ε * (η / 2)) := (ENNReal.div_le_iff (mul_ne_zero hε0 hη2) (ENNReal.mul_ne_top hεt hη2t)).1 hL.le
  obtain ⟨M₁, hM₁⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top (ENNReal.mul_ne_top hLt hρ) hη2).ne
  have hM1 : L * ρ univ ≤ M₁ * (η / 2) := (ENNReal.div_le_iff hη2 hη2t).1 hM₁.le
  have hM10 : (M₁ : ℝ≥0∞) ≠ 0 := (zero_le.trans_lt hM₁).ne'
  refine ⟨max M₁ n₀, fun k => ?_⟩
  set M := max M₁ n₀ with hM
  have hBm : MeasurableSet (Metric.ball (0 : X d) R) := Metric.isOpen_ball.measurableSet
  have hp : ∀ n, (ε * L) * (Γ k (n + M)).dens (Metric.ball 0 R)
      ≤ ((Γ k (n + M)).ex fun z => c (n + M) (pos z)) + D * (Γ k (n + M)).dens univ + ε * (L * (L * (Γ k (n + M)).trace)) := by
    intro n
    set C := Γ k (n + M) with hC
    have hm1 : Measurable (oneSum (q := q) ((Metric.ball (0 : X d) R).indicator 1) (Finset.univ : Finset (Fin (n + M)))) :=
      measurable_oneSum (measurable_one.indicator hBm) _
    have hm2 : Measurable fun z : Fin (n + M) → Pt d q => c (n + M) (pos z) := (hcm _).comp measurable_pos
    have hpt : ∀ z : Fin (n + M) → Pt d q, ε * L * oneSum ((Metric.ball (0 : X d) R).indicator 1) Finset.univ z
        ≤ c (n + M) (pos z) + D * (n + M : ℕ) + ε * (L * L) := by
      intro z
      set N := oneSum ((Metric.ball (0 : X d) R).indicator 1) Finset.univ z with hN
      have h1 : ε * N ^ 2 ≤ c (n + M) (pos z) + D * (n + M : ℕ) := hss (n + M) ((le_max_right _ _).trans (Nat.le_add_left _ _)) (pos z)
      rcases le_total N L with h | h
      · refine le_add_left ?_
        rw [mul_assoc]; gcongr
      · refine le_add_right (le_trans ?_ h1)
        rw [mul_assoc, sq]; gcongr
    rw [C.dens_apply hBm, C.dens_univ, C.trace_eq_ex, ← C.lintegral_law hm1, ← C.lintegral_law hm2, ← C.lintegral_law measurable_one,
      ← lintegral_const_mul _ hm1]
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const, lintegral_const, lintegral_const]
    simp only [Pi.one_apply, MeasureTheory.lintegral_one]
    ring
  have htail := (Γ k).tail_trace M
  rw [hd] at htail
  have hsh : ∀ f : ℕ → ℝ≥0∞, ∑' n, f (n + M) ≤ ∑' n, f n := fun f =>
    (CompleteLattice.summable.sum_add_tsum_nat_add' (f := f) (k := M)) ▸ le_add_self
  have hsum : (ε * L) * ∑' n, (Γ k (n + M)).dens (Metric.ball 0 R) ≤ K + ε * (L * (L * ∑' n, (Γ k (n + M)).trace)) := by
    rw [← ENNReal.tsum_mul_left]
    refine (tsum_le_tsum hp).trans ?_
    rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    refine add_le_add (add_le_add ?_ ?_) le_rfl
    · exact (hsh fun n => (Γ k n).ex fun z => c n (pos z)).trans (hcE k)
    · refine mul_le_mul_right ?_ D
      refine (hsh fun n => (Γ k n).dens univ).trans (le_of_eq ?_)
      rw [← hd k]; unfold GC.dens; rw [Measure.sum_apply _ MeasurableSet.univ]
  have h3 : L * ∑' n, (Γ k (n + M)).trace ≤ η / 2 := by
    refine (ENNReal.mul_le_mul_iff_right hM10 (ENNReal.natCast_ne_top M₁)).1 ?_
    calc (M₁ : ℝ≥0∞) * (L * ∑' n, (Γ k (n + M)).trace) = L * (M₁ * ∑' n, (Γ k (n + M)).trace) := by ring
      _ ≤ L * (M * ∑' n, (Γ k (n + M)).trace) := by gcongr; exact le_max_left _ _
      _ ≤ L * ρ univ := by gcongr
      _ ≤ _ := hM1
  refine (ENNReal.mul_le_mul_iff_right (mul_ne_zero hε0 hL0) (ENNReal.mul_ne_top hεt hLt)).1 (hsum.trans ?_)
  calc K + ε * (L * (L * ∑' n, (Γ k (n + M)).trace)) ≤ L * (ε * (η / 2)) + ε * (L * (η / 2)) := by gcongr
    _ = ε * L * (η / 2 + η / 2) := by ring
    _ = _ := by rw [ENNReal.add_halves]

/-! ### Existence -/

/-- Existence from the tightness of the minimizing sequences. -/
theorem exists_minimizer_of_tail {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {ħ : ℝ} (hħ : ħ ≠ 0) {c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞}
    (hcm : ∀ n, Measurable (c n)) (hF : universalE d q s ħ c ρ ≠ ∞)
    (htail : ∀ (E : ℝ≥0∞), E ≠ ∞ → ∀ Γ : ℕ → GC d q s, (∀ k, (Γ k).tot = 1) → (∀ k, (Γ k).dens = ρ) → (∀ k, (Γ k).energyE ħ c ≤ E) →
      GC.Tail ρ Γ) :
    ∃ Γ : GC d q s, Γ.tot = 1 ∧ Γ.dens = ρ ∧ Γ.energyE ħ c = universalE d q s ħ c ρ := by
  have hħ2 : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hħ
  set F := universalE d q s ħ c ρ with hFdef
  have hseq : ∀ k : ℕ, ∃ Γ : GC d q s, Γ.tot = 1 ∧ Γ.dens = ρ ∧ Γ.energyE ħ c ≤ F + (k + 1 : ℝ≥0∞)⁻¹ := by
    intro k
    have h1 : F < F + (k + 1 : ℝ≥0∞)⁻¹ := ENNReal.lt_add_right hF (ENNReal.inv_ne_zero.2 (by finiteness))
    rw [hFdef] at h1
    nth_rewrite 1 [universalE] at h1
    simp only [iInf_lt_iff] at h1
    obtain ⟨Γ, a1, a2, a3⟩ := h1
    exact ⟨Γ, a1, a2, a3.le⟩
  choose Γ h1 h2 h3 using hseq
  have hE : ∀ k, (Γ k).energyE ħ c ≤ F + 1 := fun k => (h3 k).trans (by
    gcongr
    exact ENNReal.inv_le_one.2 le_add_self)
  have hEt : F + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hF, ENNReal.one_ne_top⟩
  have hk : ∀ k, (Γ k).kinetic ≤ (F + 1) / ENNReal.ofReal (ħ ^ 2) := fun k => by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hħ2) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact le_self_add.trans (hE k)
  obtain ⟨φ, hφ, Γ', -, t1, t2, t3, t4⟩ := GC.exists_limit hρ (ENNReal.div_ne_top hEt hħ2) h1 h2 hk (htail _ hEt Γ h1 h2 hE)
  refine ⟨Γ', t1, t2, le_antisymm ?_ (iInf_le_of_le Γ' (iInf_le_of_le t1 (iInf_le_of_le t2 le_rfl)))⟩
  have hlim : Tendsto (fun k => F + ((φ k : ℕ) + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 F) := by
    have a1 : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp
    simpa using (a1.comp hφ.tendsto_atTop).const_add F
  calc Γ'.energyE ħ c ≤ ENNReal.ofReal (ħ ^ 2) * liminf (fun k => (Γ (φ k)).kinetic) atTop + liminf (fun k => (Γ (φ k)).costE c) atTop := by
        unfold GC.energyE
        gcongr
        exact t4 c hcm
    _ = liminf (fun k => ENNReal.ofReal (ħ ^ 2) * (Γ (φ k)).kinetic) atTop + liminf (fun k => (Γ (φ k)).costE c) atTop := by
        rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    _ ≤ liminf (fun k => (Γ (φ k)).energyE ħ c) atTop := ENNReal.le_liminf_add _ _
    _ ≤ liminf (fun k => F + ((φ k : ℕ) + 1 : ℝ≥0∞)⁻¹) atTop := liminf_le_liminf (Eventually.of_forall fun k => h3 (φ k))
    _ = F := hlim.liminf_eq

/-- **Existence of optimizers** for super-stable costs (`thm:existence` for bosons; it holds for both statistics). -/
theorem exists_minimizer_superStable {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {ħ : ℝ} (hħ : ħ ≠ 0) {c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞}
    (hcm : ∀ n, Measurable (c n)) (hc : SuperStable c) (hF : universalE d q s ħ c ρ ≠ ∞) :
    ∃ Γ : GC d q s, Γ.tot = 1 ∧ Γ.dens = ρ ∧ Γ.energyE ħ c = universalE d q s ħ c ρ :=
  exists_minimizer_of_tail hρ hħ hcm hF fun _ hE _ _ h2 h3 =>
    GC.tail_superStable hρ hE h2 hcm hc fun k => le_add_self.trans (h3 k)

end GCOT
