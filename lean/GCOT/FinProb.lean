import GCOT.CompWeiz
import GCOT.Strong
import GCOT.Split
import GCOT.Pauli

/-!
# The finite-dimensional problem for the connected components

`{ρ > 0}` has finitely many connected components `U_1, ..., U_L`. We define the finite-dimensional grand-canonical problem
`𝓜(λ_1, ..., λ_L)` of `eq:str_finite` (`finM`) and construct, for every admissible probability `m` on `ℕ^L`, a bosonic state with density
`ρ`, with the kinetic energy `∫ |∇√ρ|²` and with the cost `∑ m_ν A(ν)` (`exists_trial_fin`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

variable {d q L : ℕ}

/-- The sets `U_1, ..., U_L` are the connected components of `{f > 0}`, with `f = √ρ` continuous and in `H¹(ℝ^d)`. -/
structure IsComps (f : X d → ℝ) (ρ : Measure (X d)) (U : Fin L → Set (X d)) : Prop where
  sq : SqrtDens f ρ
  cont : Continuous f
  op : ∀ l, IsOpen (U l)
  conn : ∀ l, IsPreconnected (U l)
  disj : Pairwise fun l m => Disjoint (U l) (U m)
  ne : ∀ l, (U l).Nonempty
  union : ⋃ l, U l = {x | 0 < f x}

/-- `D_w(p_l, p_k)`. -/
noncomputable def Acomp (w : X d → ℝ≥0∞) (ρ : Measure (X d)) (U : Fin L → Set (X d)) (l k : Fin L) : ℝ≥0∞ :=
  (ρ (U l))⁻¹ * (ρ (U k))⁻¹ * dirD w (ρ.restrict (U l)) (ρ.restrict (U k))

/-- The average cost `A(ν)` of `ν_l` independent particles of law `p_l` in each `U_l`. -/
noncomputable def costNu (A : Fin L → Fin L → ℝ≥0∞) (ν : Fin L → ℕ) : ℝ≥0∞ :=
  ∑ l, ((ν l).choose 2 : ℝ≥0∞) * A l l + ∑ l, ∑ k ∈ Finset.Ioi l, (ν l : ℝ≥0∞) * ν k * A l k

/-- The probabilities `m` on `ℕ^L` with the averages `λ_l`. -/
structure AdmM (lam : Fin L → ℝ≥0∞) (m : (Fin L → ℕ) → ℝ≥0∞) : Prop where
  tot : ∑' ν, m ν = 1
  mean : ∀ l, ∑' ν, m ν * ν l = lam l

/-- The finite-dimensional problem `eq:str_finite`. -/
noncomputable def finM (lam : Fin L → ℝ≥0∞) (A : Fin L → Fin L → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (m : (Fin L → ℕ) → ℝ≥0∞) (_ : AdmM lam m), ∑' ν, m ν * costNu A ν

/-! ### Counting -/

/-- The number of indices with the value `l`. -/
def cntT {n : ℕ} (τ : Fin n → Fin L) (l : Fin L) : ℕ := (Finset.univ.filter fun i => τ i = l).card

lemma sum_comp_cnt {n : ℕ} (τ : Fin n → Fin L) (a : Fin L → ℝ≥0∞) : ∑ i, a (τ i) = ∑ l, (cntT τ l : ℝ≥0∞) * a l := by
  rw [← Finset.sum_fiberwise Finset.univ τ fun i => a (τ i)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Twice the cost, as a double sum. -/
noncomputable def costTwo (A : Fin L → Fin L → ℝ≥0∞) (ν : Fin L → ℕ) : ℝ≥0∞ :=
  ∑ l, (ν l : ℝ≥0∞) * ∑ k, ((if k = l then ν k - 1 else ν k : ℕ) : ℝ≥0∞) * A l k

lemma sum_pairs_cnt {n : ℕ} (τ : Fin n → Fin L) (A : Fin L → Fin L → ℝ≥0∞) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, A (τ i) (τ j) = costTwo A (cntT τ) := by
  classical
  have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, A (τ i) (τ j)
      = ∑ k, ((if k = τ i then cntT τ k - 1 else cntT τ k : ℕ) : ℝ≥0∞) * A (τ i) k := by
    intro i
    rw [← Finset.sum_fiberwise (Finset.univ.erase i) τ fun j => A (τ i) (τ j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [Finset.filter_erase]
    split_ifs with hk
    · rw [Finset.card_erase_of_mem (by simp [hk])]; rfl
    · rw [Finset.erase_eq_of_notMem (by simp [Ne.symm hk])]; rfl
  simp only [h1]
  exact sum_comp_cnt τ fun l => ∑ k, ((if k = l then cntT τ k - 1 else cntT τ k : ℕ) : ℝ≥0∞) * A l k

lemma two_mul_costNu {A : Fin L → Fin L → ℝ≥0∞} (hA : ∀ l k, A l k = A k l) (ν : Fin L → ℕ) :
    2 * costNu A ν = costTwo A ν := by
  classical
  have h1 : costTwo A ν = ∑ l, ((ν l : ℝ≥0∞) * ((ν l - 1 : ℕ) : ℝ≥0∞) * A l l + ((∑ k ∈ Finset.Ioi l, (ν l : ℝ≥0∞) * ν k * A l k)
      + ∑ k ∈ Finset.Iio l, (ν l : ℝ≥0∞) * ν k * A l k)) := by
    unfold costTwo
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), mul_add, ite_eq_left rfl, mul_assoc]
    congr 1
    have h2 : Finset.univ.erase l = Finset.Ioi l ∪ Finset.Iio l := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim (fun h => h.ne') fun h => h.ne⟩
    have h3 : Disjoint (Finset.Ioi l) (Finset.Iio l) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      exact absurd (Finset.mem_Ioi.1 h1) (not_lt.2 (Finset.mem_Iio.1 h2).le)
    rw [← Finset.sum_union h3, ← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hk), mul_assoc]
  have h4 : ∑ l, ∑ k ∈ Finset.Iio l, (ν l : ℝ≥0∞) * ν k * A l k = ∑ l, ∑ k ∈ Finset.Ioi l, (ν l : ℝ≥0∞) * ν k * A l k := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun k => Finset.Ioi k) (by simp)]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hA k l]; ring
  have h5 : ∀ n : ℕ, (2 : ℝ≥0∞) * (n.choose 2 : ℝ≥0∞) = n * ((n - 1 : ℕ) : ℝ≥0∞) := fun n => by
    have : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    exact_mod_cast this
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, h4, ← two_mul]
  unfold costNu
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, h5]

/-- Every `ν` is the number of indices of some assignment. -/
lemma exists_cnt (ν : Fin L → ℕ) : ∃ τ : Fin (∑ l, ν l) → Fin L, cntT τ = ν := by
  refine ⟨fun i => (finSigmaFinEquiv.symm i).1, ?_⟩
  ext1 l
  unfold cntT
  have h1 : (Finset.univ.filter fun i : Fin (∑ l, ν l) => (finSigmaFinEquiv.symm i).1 = l).card
      = (Finset.univ.filter fun p : (Σ l, Fin (ν l)) => p.1 = l).card := by
    refine Finset.card_equiv finSigmaFinEquiv.symm fun i => ?_
    simp
  rw [h1]
  have h2 : (Finset.univ.filter fun p : (Σ l, Fin (ν l)) => p.1 = l) = Finset.univ.map (Function.Embedding.sigmaMk l) := by
    ext ⟨k, x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.sigmaMk_apply]
    constructor
    · rintro rfl; exact ⟨x, rfl⟩
    · rintro ⟨y, hy⟩; exact (congrArg Sigma.fst hy).symm
  rw [h2, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma sum_cnt {n : ℕ} (τ : Fin n → Fin L) : ∑ l, cntT τ l = n := by
  have := Finset.card_eq_sum_card_fiberwise (f := τ) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

/-! ### One particle -/

/-- The wave function of one particle, with all the spins. -/
lemma exists_wave [NeZero q] {g : X d → ℝ} (hg : Measurable g) (h1 : ∫⁻ x, ‖g x‖ₑ ^ 2 = 1) :
    ∃ u : Pt d q → ℝ, Measurable u ∧ ∫⁻ p, ‖u p‖ₑ ^ 2 ∂(ptMeas d q) = 1 ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ p, φ p.1 ∂(ptLaw u) = ∫⁻ x, φ x * ‖g x‖ₑ ^ 2) ∧
      ∑ c, (ptFlow d q (coord c)).energy u = weiz g := by
  have hq : (q : ℝ≥0) ≠ 0 := by exact_mod_cast NeZero.ne q
  set c : ℝ≥0 := (q : ℝ≥0)⁻¹ with hc
  have hcl : (c : ℝ≥0∞) * q = 1 := by rw [hc]; norm_cast; exact inv_mul_cancel₀ hq
  set u : Pt d q → ℝ := fun p => √c * g p.1 with hu
  have hum : Measurable u := (hg.comp measurable_fst).const_mul _
  have husq : ∀ p, ‖u p‖ₑ ^ 2 = c * ‖g p.1‖ₑ ^ 2 := fun p => by
    rw [hu]; dsimp only
    rw [eNorm_mul, mul_pow, Flow.enorm_real_sq (√c), Real.sq_sqrt c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hgm : Measurable fun x => ‖g x‖ₑ ^ 2 := hg.eNorm.pow_const 2
  have hint : ∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ p, φ p.1 * ‖u p‖ₑ ^ 2 ∂(ptMeas d q) = ∫⁻ x, φ x * ‖g x‖ₑ ^ 2 := by
    intro φ hφ
    have hm : Measurable fun x => φ x * ‖g x‖ₑ ^ 2 := hφ.mul hgm
    have e : ∀ p : Pt d q, φ p.1 * ‖u p‖ₑ ^ 2 = c * (φ p.1 * ‖g p.1‖ₑ ^ 2) := fun p => by rw [husq]; ring
    simp only [e]
    rw [lintegral_const_mul (c : ℝ≥0∞) (f := fun p : Pt d q => φ p.1 * ‖g p.1‖ₑ ^ 2) (hm.comp measurable_fst), lintegral_ptMeas_fst hm,
      ← mul_assoc, hcl, one_mul]
  refine ⟨u, hum, ?_, fun φ hφ => ?_, ?_⟩
  · have := hint 1 measurable_one
    simpa [h1] using this
  · unfold ptLaw
    rw [lintegral_withDensity_eq_lintegral_mul _ (hum.eNorm.pow_const 2) (g := fun p : Pt d q => φ p.1) (hφ.comp measurable_fst), ← hint φ hφ]
    refine lintegral_congr fun p => ?_
    simp [mul_comm]
  · unfold weiz
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [hu, energy_ptFlow (hg.const_mul _), Flow.Reg.energy_const_mul, Flow.enorm_real_sq,
      Real.sq_sqrt c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← mul_assoc, mul_comm (q : ℝ≥0∞), hcl, one_mul]

end GCOT
