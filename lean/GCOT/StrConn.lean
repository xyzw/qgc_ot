import GCOT.StrLimit

/-!
# Connected densities

`cor:str_connected`: if `{ρ > 0}` is connected and `ρ(ℝ^d) = k + τ`, then the limit for `ħ → ∞` of `F^ħ(ρ) - ħ² ∫ |∇√ρ|²` is
`k (k - 1 + 2τ) / 2 · D_w(ρ, ρ) / ρ(ℝ^d)²`, and the bosonic minimizers have `k` particles with probability `1 - τ + o(1)` and `k + 1`
particles with probability `τ + o(1)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

/-- The excess of the convex function `n (n-1) / 2` over its tangent. -/
def exE (k n : ℕ) : ℕ := if k ≤ n then (n - k).choose 2 else (k + 1 - n).choose 2

lemma exE_eq (k n : ℕ) : n.choose 2 + (k + 1).choose 2 = k * n + exE k n := by
  unfold exE
  have h2 : ∀ m : ℕ, (m + 1).choose 2 = m + m.choose 2 := fun m => by
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
  have h3 : ∀ a b : ℕ, (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih => rw [← add_assoc, h2, ih, h2]; ring
  have h4 : ∀ m : ℕ, 2 * m.choose 2 + m = m * m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [h2]; linarith
  split_ifs with h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [h3, h2, Nat.add_sub_cancel_left]
    linarith [h4 k]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 h)
    have e : n + j + 1 + 1 - n = j + 1 + 1 := by omega
    rw [e, show n + j + 1 + 1 = n + (j + 1 + 1) by ring, h3]
    have h5 := h4 n
    linarith

lemma exE_zero {k n : ℕ} (h : exE k n = 0) : n = k ∨ n = k + 1 := by
  unfold exE at h
  split_ifs at h with h1
  · rw [Nat.choose_eq_zero_iff] at h; omega
  · rw [Nat.choose_eq_zero_iff] at h; omega

section moments

variable {m : ℕ → ℝ≥0∞} {k : ℕ} {τ : ℝ≥0∞}

/-- The cost of a probability on `ℕ`. -/
lemma moment_eq (h1 : ∑' n, m n = 1) (h2 : ∑' n, m n * n = k + τ) :
    ∑' n, m n * (n.choose 2 : ℝ≥0∞) = (k.choose 2 : ℝ≥0∞) + k * τ + ∑' n, m n * (exE k n : ℝ≥0∞) := by
  have h3 : ∑' n, (m n * (n.choose 2 : ℝ≥0∞) + m n * ((k + 1).choose 2 : ℝ≥0∞)) = ∑' n, (k * (m n * n) + m n * (exE k n : ℝ≥0∞)) := by
    refine tsum_congr fun n => ?_
    have := congrArg (Nat.cast : ℕ → ℝ≥0∞) (exE_eq k n)
    push_cast at this
    rw [← mul_add, this]; ring
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, h1, h2, one_mul] at h3
  have h4 : ((k + 1).choose 2 : ℝ≥0∞) = k + k.choose 2 := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]; push_cast; rfl
  have h5 : (k : ℝ≥0∞) * k = k.choose 2 + (k + 1).choose 2 := by
    have := exE_eq k k
    unfold exE at this
    simp only [le_refl, ite_true, Nat.sub_self] at this
    have h6 : k * k = k.choose 2 + (k + 1).choose 2 := by simpa using this.symm
    exact_mod_cast h6
  rw [mul_add, h5] at h3
  have h7 : (((k + 1).choose 2 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  refine (ENNReal.add_left_inj h7).1 (h3.trans ?_)
  ring

/-- The minimizer is unique. -/
lemma moment_unique (hτ : τ < 1) (h1 : ∑' n, m n = 1) (h2 : ∑' n, m n * n = k + τ) (h3 : ∑' n, m n * (exE k n : ℝ≥0∞) = 0) :
    m k = 1 - τ ∧ m (k + 1) = τ ∧ ∀ n, n ≠ k → n ≠ k + 1 → m n = 0 := by
  have h4 : ∀ n, n ≠ k → n ≠ k + 1 → m n = 0 := fun n a b => by
    rcases mul_eq_zero.1 (tsum_eq_zero_iff.1 h3 n) with h | h
    · exact h
    · have := exE_zero (by exact_mod_cast h : exE k n = 0)
      tauto
  have h5 : ∀ a : ℕ → ℝ≥0∞, ∑' n, m n * a n = m k * a k + m (k + 1) * a (k + 1) := fun a => by
    rw [tsum_eq_sum (s := {k, k + 1}) fun n hn => ?_]
    · rw [Finset.sum_pair (by simp)]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [h4 n hn.1 hn.2, zero_mul]
  have h6 := h5 fun _ => 1
  simp only [mul_one, h1] at h6
  rw [h5] at h2
  push_cast at h2
  have h7 : m (k + 1) = τ := by
    have : m k * k + m (k + 1) * (k + 1) = k * (m k + m (k + 1)) + m (k + 1) := by ring
    rw [this, ← h6, mul_one] at h2
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h2
  refine ⟨?_, h7, h4⟩
  rw [h6, h7, ENNReal.add_sub_cancel_right (hτ.trans ENNReal.one_lt_top).ne]

end moments

variable {d q : ℕ} {f : X d → ℝ} {ρ : Measure (X d)} {w : X d → ℝ≥0∞}

/-- The single component. -/
lemma isComps_one (hf : SqrtDens f ρ) (hfc : Continuous f) (hc : IsConnected {x | 0 < f x}) : IsComps f ρ fun _ : Fin 1 => {x | 0 < f x} where
  sq := hf
  cont := hfc
  op _ := isOpen_lt continuous_const hfc
  conn _ := hc.isPreconnected
  disj l m h := absurd (Subsingleton.elim l m) h
  ne _ := hc.nonempty
  union := iUnion_const _

/-- Probabilities on `ℕ^1`. -/
lemma tsum_fin_one (a : (Fin 1 → ℕ) → ℝ≥0∞) : ∑' ν, a ν = ∑' n : ℕ, a fun _ => n :=
  ((Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq a).symm

section conn

variable (hf : SqrtDens f ρ) (hfc : Continuous f) (hc : IsConnected {x | 0 < f x})
include hf hfc hc

lemma lam_one : ρ {x | 0 < f x} = ρ univ := by
  have hU := isComps_one hf hfc hc
  have h1 := hU.compl_zero
  rw [iUnion_const] at h1
  refine le_antisymm (measure_mono (subset_univ _)) ?_
  calc ρ univ ≤ ρ {x | 0 < f x} + ρ {x | 0 < f x}ᶜ := by rw [← union_compl_self {x | 0 < f x}]; exact measure_union_le _ _
    _ = _ := by rw [h1, add_zero]

lemma Acomp_one : Acomp w ρ (fun _ : Fin 1 => {x | 0 < f x}) 0 0 = dirD w ρ ρ / ρ univ ^ 2 := by
  have hU := isComps_one hf hfc hc
  have h1 := hU.compl_zero
  rw [iUnion_const] at h1
  unfold Acomp
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h1), lam_one hf hfc hc, div_eq_mul_inv, sq, ENNReal.mul_inv (Or.inr ?_) (Or.inl ?_), mul_comm]
  · exact hU.rho_ne_top
  · exact hU.rho_ne_top

omit hf hfc hc in
lemma costNu_one (A : Fin 1 → Fin 1 → ℝ≥0∞) (ν : Fin 1 → ℕ) : costNu A ν = ((ν 0).choose 2 : ℝ≥0∞) * A 0 0 := by
  unfold costNu
  simp

/-- The value of the finite-dimensional problem. -/
lemma finM_one {k : ℕ} {τ : ℝ≥0∞} (hτ : τ < 1) (hN : ρ univ = k + τ) (hD0 : Acomp w ρ (fun _ : Fin 1 => {x | 0 < f x}) 0 0 ≠ 0)
    (hDt : Acomp w ρ (fun _ : Fin 1 => {x | 0 < f x}) 0 0 ≠ ∞) :
    finM (fun _ : Fin 1 => ρ {x | 0 < f x}) (Acomp w ρ fun _ : Fin 1 => {x | 0 < f x})
        = ((k.choose 2 : ℝ≥0∞) + k * τ) * Acomp w ρ (fun _ : Fin 1 => {x | 0 < f x}) 0 0 ∧
      ∀ m : (Fin 1 → ℕ) → ℝ≥0∞, AdmM (fun _ : Fin 1 => ρ {x | 0 < f x}) m →
        ∑' ν, m ν * costNu (Acomp w ρ fun _ : Fin 1 => {x | 0 < f x}) ν = finM (fun _ : Fin 1 => ρ {x | 0 < f x}) (Acomp w ρ fun _ : Fin 1 => {x | 0 < f x}) →
        m (fun _ => k) = 1 - τ ∧ m (fun _ => k + 1) = τ ∧ ∀ n : ℕ, n ≠ k → n ≠ k + 1 → m (fun _ => n) = 0 := by
  set A := Acomp w ρ fun _ : Fin 1 => {x | 0 < f x} with hA
  have hlam := (lam_one hf hfc hc).trans hN
  -- the cost of an admissible probability
  have key : ∀ m : (Fin 1 → ℕ) → ℝ≥0∞, AdmM (fun _ : Fin 1 => ρ {x | 0 < f x}) m →
      ∑' ν, m ν * costNu A ν = ((k.choose 2 : ℝ≥0∞) + k * τ + ∑' n : ℕ, m (fun _ => n) * (exE k n : ℝ≥0∞)) * A 0 0 := by
    intro m hm
    have h1 := hm.tot
    have h2 := hm.mean 0
    rw [tsum_fin_one] at h1 h2
    rw [tsum_fin_one, ← moment_eq h1 (h2.trans hlam), ← ENNReal.tsum_mul_right]
    exact tsum_congr fun n => by rw [costNu_one, mul_assoc]
  -- the optimal probability
  have hτt : τ ≠ ∞ := (hτ.trans ENNReal.one_lt_top).ne
  let m₀ : (Fin 1 → ℕ) → ℝ≥0∞ := fun ν => if ν 0 = k then 1 - τ else if ν 0 = k + 1 then τ else 0
  have hsum : ∀ a : ℕ → ℝ≥0∞, ∑' n : ℕ, m₀ (fun _ => n) * a n = (1 - τ) * a k + τ * a (k + 1) := fun a => by
    rw [tsum_eq_sum (s := {k, k + 1}) fun n hn => ?_]
    · rw [Finset.sum_pair (by simp)]; simp [m₀]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [m₀, hn.1, hn.2]
  have hadm : AdmM (fun _ : Fin 1 => ρ {x | 0 < f x}) m₀ := by
    constructor
    · rw [tsum_fin_one]
      have := hsum fun _ => 1
      simp only [mul_one] at this
      rw [this, tsub_add_cancel_of_le hτ.le]
    · intro l
      rw [tsum_fin_one, hlam]
      refine (hsum fun n => (n : ℝ≥0∞)).trans ?_
      push_cast
      calc (1 - τ) * k + τ * (k + 1) = (1 - τ + τ) * k + τ := by ring
        _ = _ := by rw [tsub_add_cancel_of_le hτ.le, one_mul]
  have hval : ∑' n : ℕ, m₀ (fun _ => n) * (exE k n : ℝ≥0∞) = 0 := by
    rw [hsum fun n => (exE k n : ℝ≥0∞)]
    have e1 : exE k k = 0 := by unfold exE; simp
    have e2 : exE k (k + 1) = 0 := by unfold exE; simp
    rw [e1, e2]; simp
  have hM : finM (fun _ : Fin 1 => ρ {x | 0 < f x}) A = ((k.choose 2 : ℝ≥0∞) + k * τ) * A 0 0 := by
    refine le_antisymm ?_ ?_
    · refine iInf_le_of_le m₀ (iInf_le_of_le hadm ?_)
      rw [key m₀ hadm, hval, add_zero]
    · refine le_iInf fun m => le_iInf fun hm => ?_
      rw [key m hm]
      exact mul_le_mul_left le_self_add _
  refine ⟨hM, fun m hm hmin => ?_⟩
  rw [hM, key m hm, ENNReal.mul_left_inj hD0 hDt] at hmin
  have hft : (k.choose 2 : ℝ≥0∞) + k * τ ≠ ∞ := by finiteness
  have h3 : ∑' n : ℕ, m (fun _ => n) * (exE k n : ℝ≥0∞) = 0 := by
    refine (ENNReal.add_right_inj hft).1 ?_
    rw [hmin, add_zero]
  have h1 := hm.tot
  have h2 := hm.mean 0
  rw [tsum_fin_one] at h1 h2
  exact moment_unique (m := fun n => m fun _ => n) hτ h1 (h2.trans hlam) h3

/-- **Connected densities** (`cor:str_connected`). Here `k (k - 1) / 2` is written as a binomial coefficient. -/
theorem str_connected [NeZero q] (hwl : LowerSemicontinuous w) (hw0 : ∀ x, w x ≠ 0) (hwe : ∀ x, w (-x) = w x)
    (hD : dirD w ρ ρ ≠ ∞) {k : ℕ} {τ : ℝ≥0∞} (hτ : τ < 1) (hN : ρ univ = k + τ) :
    Tendsto (fun ħ : ℝ => GC.universalF d q .boson ħ w ρ - ENNReal.ofReal (ħ ^ 2) * weiz f) atTop
      (𝓝 (((k.choose 2 : ℝ≥0∞) + k * τ) * (dirD w ρ ρ / ρ univ ^ 2))) ∧
    ∀ Γ : ℝ → GC d q .boson, (∀ ħ, 0 < ħ → (Γ ħ).IsMinimizer ħ w) → (∀ ħ, 0 < ħ → (Γ ħ).dens = ρ) →
      Tendsto (fun ħ => (Γ ħ k).trace) atTop (𝓝 (1 - τ)) ∧ Tendsto (fun ħ => (Γ ħ (k + 1)).trace) atTop (𝓝 τ) ∧
        ∀ n, n ≠ k → n ≠ k + 1 → Tendsto (fun ħ => (Γ ħ n).trace) atTop (𝓝 0) := by
  have hU := isComps_one hf hfc hc
  have h1 := str_limit (q := q) hU hwl hw0 hwe hD
  have hρ0 : ρ univ ≠ 0 := by rw [← lam_one hf hfc hc]; exact hU.lam_ne_zero 0
  have hA := Acomp_one hf hfc hc (w := w)
  have hw : Measurable w := hwl.measurable
  have hD0 : dirD w ρ ρ ≠ 0 := by
    intro h
    have hs := hU.sfin
    have hm : Measurable fun x => ∫⁻ y, w (x - y) ∂ρ := (hw.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
    unfold dirD at h
    rw [lintegral_eq_zero_iff hm] at h
    have hne : NeZero ρ := ⟨fun h => hρ0 (by rw [h]; rfl)⟩
    obtain ⟨x, hx⟩ := h.exists
    have hx' : ∫⁻ y, w (x - y) ∂ρ = 0 := hx
    have hm2 : Measurable fun y => w (x - y) := hw.comp (measurable_const.sub measurable_id)
    rw [lintegral_eq_zero_iff hm2] at hx'
    obtain ⟨y, hy⟩ := hx'.exists
    exact hw0 _ hy
  have hA0 : Acomp w ρ (fun _ : Fin 1 => {x | 0 < f x}) 0 0 ≠ 0 := by
    rw [hA]
    exact (ENNReal.div_pos hD0 (ENNReal.pow_ne_top hU.rho_ne_top)).ne'
  have hAt : Acomp w ρ (fun _ : Fin 1 => {x | 0 < f x}) 0 0 ≠ ∞ := by
    rw [hA]
    exact ENNReal.div_ne_top hD (pow_ne_zero 2 hρ0)
  obtain ⟨h2, h3⟩ := finM_one hf hfc hc hτ hN hA0 hAt
  constructor
  · have := h1.1
    rw [h2, hA] at this
    exact this
  intro Γ hΓ hd
  have key : ∀ n : ℕ, Tendsto (fun ħ => (Γ ħ n).trace) atTop (𝓝 (if n = k then 1 - τ else if n = k + 1 then τ else 0)) := by
    intro n
    refine tendsto_of_subseq_tendsto fun h hh => ?_
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hh.eventually_gt_atTop 0)
    have hpos : ∀ j, 0 < h (j + K) := fun j => hK _ (Nat.le_add_left _ _)
    obtain ⟨φ, hφ, Γ', m, a1, a2, a3, -⟩ := h1.2 (fun j => h (j + K)) (hh.comp (tendsto_add_atTop_nat K)) (fun j => Γ (h (j + K)))
      (fun j => hΓ _ (hpos j)) fun j => hd _ (hpos j)
    refine ⟨fun j => φ j + K, ?_⟩
    obtain ⟨b1, b2, b3⟩ := h3 m a1 a2
    have h4 : ∀ ħ, 0 < ħ → (Γ ħ).cntLaw (fun _ : Fin 1 => {x | 0 < f x}) (fun _ => n) = (Γ ħ n).trace := by
      intro ħ hħ
      rw [hU.cntLaw_eq (hd ħ hħ)]
      have hUm : MeasurableSet {x | 0 < f x} := hU.meas 0
      have e : ∀ j, j = n → (Γ ħ j).ex (fun z => ({fun _ => n} : Set (Fin 1 → ℕ)).indicator 1 (cntU (fun _ : Fin 1 => {x | 0 < f x}) z)) = (Γ ħ n).trace := by
        rintro j rfl
        have hd0 : (Γ ħ j).dens {x | 0 < f x}ᶜ = 0 := by
          have h1 : (Γ ħ).dens {x | 0 < f x}ᶜ = 0 := by
            rw [hd ħ hħ]; have := hU.compl_zero; rwa [iUnion_const] at this
          exact le_antisymm (h1 ▸ (Measure.le_sum (fun n => (Γ ħ n).dens) j) _) zero_le
        rw [← (Γ ħ j).lintegral_law (measurable_comp_cntU hU.meas _), Comp.trace_eq_law, ← MeasureTheory.lintegral_one]
        refine lintegral_congr_ae ?_
        filter_upwards [(Γ ħ j).ae_mem hUm hd0] with z hz
        have : cntU (fun _ : Fin 1 => {x | 0 < f x}) z = fun _ => j := by
          rw [cntU_eq hU.disj (τ := fun _ => 0) hz]
          ext1 l
          unfold cntT
          rw [Finset.filter_true_of_mem fun i _ => Subsingleton.elim _ _, Finset.card_univ, Fintype.card_fin]
        rw [this]; simp
      exact e _ (by simp)
    have h5 := a3 fun _ => n
    simp only [h4 _ (hpos _)] at h5
    have h6 : m (fun _ => n) = if n = k then 1 - τ else if n = k + 1 then τ else 0 := by
      split_ifs with c1 c2
      · rw [c1]; exact b1
      · rw [c2]; exact b2
      · exact b3 n c1 c2
    rwa [h6] at h5
  refine ⟨?_, ?_, fun n hn hn' => ?_⟩
  · simpa using key k
  · simpa using key (k + 1)
  · simpa [hn, hn'] using key n

end conn

end GCOT
