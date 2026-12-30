import Mathlib

/-!
# The species rotation

The algebra behind the exchange monotonicity for fermions. The particles get a fictitious internal
degree of freedom (the *species*), and we rotate the species of the particle `i` by an angle `tᵢ`.
Here the positions of the particles are fixed and everything is a finite sum over the species
`τ : ι → Bool`.
-/

open scoped ComplexConjugate

set_option linter.unusedSectionVars false

namespace GCOT

/-- The rotation matrix by the angle `t`; `true` is the species `a`, `false` is the species `b`. -/
noncomputable def rotM (t : ℝ) : Bool → Bool → ℝ
  | true, true => Real.cos t
  | true, false => -Real.sin t
  | false, true => Real.sin t
  | false, false => Real.cos t

lemma sum_rotM_mul (t t' : ℝ) (x y : Bool) :
    ∑ s, rotM t s x * rotM t' s y
      = if x = y then Real.cos (t - t') else (if x then 1 else -1) * Real.sin (t - t') := by
  rw [Real.cos_sub, Real.sin_sub, Fintype.sum_bool]
  cases x <;> cases y <;> simp [rotM] <;> ring

lemma sum_rotM_mul_self (t : ℝ) (x y : Bool) :
    ∑ s, rotM t s x * rotM t s y = if x = y then 1 else 0 := by
  rw [sum_rotM_mul, sub_self, Real.cos_zero, Real.sin_zero, mul_zero]

section species

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The species rotation. -/
noncomputable def rotS (t : ι → ℝ) (g : (ι → Bool) → ℂ) (τ : ι → Bool) : ℂ :=
  ∑ τ', ((∏ i, rotM (t i) (τ i) (τ' i) : ℝ) : ℂ) * g τ'

/-- Computation of weighted scalar products after the rotation. -/
lemma sum_weight_rotS (c : ι → Bool → ℝ) (t t' : ι → ℝ) (g g' : (ι → Bool) → ℂ) :
    ∑ τ, ((∏ i, c i (τ i) : ℝ) : ℂ) * (rotS t g τ * conj (rotS t' g' τ))
      = ∑ τ', ∑ τ'', ((∏ i, ∑ s, c i s * (rotM (t i) s (τ' i) * rotM (t' i) s (τ'' i)) : ℝ) : ℂ)
        * (g τ' * conj (g' τ'')) := by
  have h1 : ∀ τ' τ'' : ι → Bool,
      (∏ i, ∑ s, c i s * (rotM (t i) s (τ' i) * rotM (t' i) s (τ'' i)) : ℝ)
        = ∑ τ : ι → Bool, (∏ i, c i (τ i)) * ((∏ i, rotM (t i) (τ i) (τ' i))
          * ∏ i, rotM (t' i) (τ i) (τ'' i)) := by
    intro τ' τ''
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp_rw [h1]
  unfold rotS
  simp_rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ'' _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- The number of particles of the species `a`. -/
def cnt (τ : ι → Bool) : ℕ := ∑ i, (τ i).toNat

lemma cnt_comp (τ : ι → Bool) (π : Equiv.Perm ι) : cnt (τ ∘ π) = cnt τ :=
  Equiv.sum_comp π fun i => (τ i).toNat

/-- The function lives in the sector with a given number of particles of the species `a`. -/
def Cons (n : ℕ) (g : (ι → Bool) → ℂ) : Prop := ∀ τ, g τ ≠ 0 → cnt τ = n

lemma eq_of_cnt_one {τ τ' : ι → Bool} {i : ι} (h : ∀ k ≠ i, τ k = τ' k) (hc : cnt τ = cnt τ') :
    τ = τ' := by
  unfold cnt at hc
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun i => (τ' i).toNat) (Finset.mem_univ i),
    Finset.sum_congr rfl fun k hk => by rw [h k (Finset.ne_of_mem_erase hk)]] at hc
  have h1 : (τ i).toNat = (τ' i).toNat := by omega
  ext1 k
  by_cases hk : k = i
  · subst hk
    revert h1; cases τ k <;> cases τ' k <;> simp
  · exact h k hk

lemma eq_of_cnt_two {τ τ' : ι → Bool} {i j : ι} (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → τ k = τ' k) (hc : cnt τ = cnt τ') :
    τ' = τ ∨ (τ i ≠ τ j ∧ τ' = τ ∘ Equiv.swap i j) := by
  unfold cnt at hc
  have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun i => (τ' i).toNat) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ (fun i => (τ' i).toNat) hj,
    Finset.sum_congr rfl fun k hk => by
      rw [h k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk)]] at hc
  have h1 : (τ i).toNat + (τ j).toNat = (τ' i).toNat + (τ' j).toNat := by omega
  by_cases h2 : τ' i = τ i
  · left
    have h3 : τ' j = τ j := by
      rw [h2] at h1
      have : (τ j).toNat = (τ' j).toNat := by omega
      revert this; cases τ j <;> cases τ' j <;> simp
    ext1 k
    by_cases hk : k = i
    · rw [hk, h2]
    · by_cases hk' : k = j
      · rw [hk', h3]
      · exact (h k hk hk').symm
  · right
    have h3 : τ i ≠ τ j ∧ τ' i = τ j ∧ τ' j = τ i := by
      revert h1 h2; cases τ i <;> cases τ j <;> cases τ' i <;> cases τ' j <;> simp
    refine ⟨h3.1, ?_⟩
    ext1 k
    by_cases hk : k = i
    · rw [hk, Function.comp_apply, Equiv.swap_apply_left, h3.2.1]
    · by_cases hk' : k = j
      · rw [hk', Function.comp_apply, Equiv.swap_apply_right, h3.2.2]
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk hk', h k hk hk']

lemma re_sum_mul_conj_self (g : (ι → Bool) → ℂ) :
    (∑ τ, g τ * conj (g τ)) = ((∑ τ, ‖g τ‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun τ _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp

/-- The scalar products when only the angle of the particle `i` changes. -/
lemma sum_rotS_mul_conj {n : ℕ} {g g' : (ι → Bool) → ℂ} (hg : Cons n g) (hg' : Cons n g')
    {t t' : ι → ℝ} {i : ι} (h : ∀ k ≠ i, t k = t' k) :
    ∑ τ, rotS t g τ * conj (rotS t' g' τ)
      = ((Real.cos (t i - t' i) : ℝ) : ℂ) * ∑ τ, g τ * conj (g' τ) := by
  have h1 := sum_weight_rotS (fun _ _ => 1) t t' g g'
  simp only [Finset.prod_const_one, Complex.ofReal_one, one_mul] at h1
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single τ]
  · congr 2
    rw [Finset.prod_eq_single i]
    · rw [sum_rotM_mul]; simp
    · intro k _ hk
      rw [h k hk, sum_rotM_mul_self]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro τ' _ hne
    by_cases h0 : g τ = 0
    · simp [h0]
    by_cases h0' : g' τ' = 0
    · simp [h0']
    have hex : ∃ k ≠ i, τ k ≠ τ' k := by
      by_contra hc
      push Not at hc
      exact hne (eq_of_cnt_one hc ((hg τ h0).trans (hg' τ' h0').symm)).symm
    obtain ⟨k, hk1, hk2⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ k)]
    · simp
    · rw [h k hk1, sum_rotM_mul_self, ite_eq_right hk2]
  · intro hτ; exact absurd (Finset.mem_univ τ) hτ

/-- The rotation is unitary. -/
lemma sum_norm_rotS {n : ℕ} {g : (ι → Bool) → ℂ} (hg : Cons n g) (t : ι → ℝ) :
    ∑ τ, ‖rotS t g τ‖ ^ 2 = ∑ τ, ‖g τ‖ ^ 2 := by
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    have h := sum_rotS_mul_conj hg hg (t := t) (t' := t) (i := i) fun _ _ => rfl
    rw [sub_self, Real.cos_zero, Complex.ofReal_one, one_mul, re_sum_mul_conj_self,
      re_sum_mul_conj_self] at h
    exact_mod_cast h
  · have : IsEmpty ι := not_nonempty_iff.1 hι
    refine Finset.sum_congr rfl fun τ _ => ?_
    have e : rotS t g τ = g τ := by
      unfold rotS
      rw [Finset.sum_eq_single τ (fun τ' _ h => absurd (Subsingleton.elim τ' τ) h)
        (fun h => absurd (Finset.mem_univ τ) h)]
      simp
    rw [e]

/-- The variation of the rotated function when the particle `i` moves. -/
lemma sum_norm_rotS_sub_le {n : ℕ} {g g' : (ι → Bool) → ℂ} (hg : Cons n g) (hg' : Cons n g')
    {t t' : ι → ℝ} {i : ι} (h : ∀ k ≠ i, t k = t' k) :
    ∑ τ, ‖rotS t g τ - rotS t' g' τ‖ ^ 2
      ≤ ∑ τ, ‖g τ - g' τ‖ ^ 2
        + 1 / 2 * (t i - t' i) ^ 2 * (∑ τ, ‖g τ‖ ^ 2 + ∑ τ, ‖g' τ‖ ^ 2) := by
  have e : ∀ u v : (ι → Bool) → ℂ, ∑ τ, ‖u τ - v τ‖ ^ 2
      = ∑ τ, ‖u τ‖ ^ 2 + ∑ τ, ‖v τ‖ ^ 2 - 2 * (∑ τ, u τ * conj (v τ)).re := by
    intro u v
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [e, e, sum_norm_rotS hg, sum_norm_rotS hg', sum_rotS_mul_conj hg hg' h, Complex.re_ofReal_mul]
  set R := (∑ τ, g τ * conj (g' τ)).re
  set A := ∑ τ, ‖g τ‖ ^ 2
  set B := ∑ τ, ‖g' τ‖ ^ 2
  have h1 : 0 ≤ A + B - 2 * R := by rw [← e]; positivity
  have h2 := Real.one_sub_sq_div_two_le_cos (x := t i - t' i)
  have h3 := Real.cos_le_one (t i - t' i)
  nlinarith [mul_nonneg (sub_nonneg.2 h3) h1, mul_nonneg (by linarith :
    0 ≤ (t i - t' i) ^ 2 / 2 - (1 - Real.cos (t i - t' i)))
    (by positivity : 0 ≤ A + B)]

/-- The probability that the particles `i` and `j` are of the same species after the rotation. -/
lemma sum_same_rotS {n : ℕ} {g : (ι → Bool) → ℂ} (hg : Cons n g) (t : ι → ℝ) {i j : ι}
    (hij : i ≠ j) :
    ∑ τ, (if τ i = τ j then 1 else 0) * ‖rotS t g τ‖ ^ 2
      = ∑ τ, if τ i = τ j then (Real.cos (t i) ^ 2 * Real.cos (t j) ^ 2
            + Real.sin (t i) ^ 2 * Real.sin (t j) ^ 2) * ‖g τ‖ ^ 2
          else (Real.cos (t i) ^ 2 * Real.sin (t j) ^ 2 + Real.sin (t i) ^ 2 * Real.cos (t j) ^ 2)
            * ‖g τ‖ ^ 2 + 1 / 2 * (Real.sin (2 * t i) * Real.sin (2 * t j))
            * (g τ * conj (g (τ ∘ Equiv.swap i j))).re := by
  -- the weight is a sum of two products
  let c : Bool → ι → Bool → ℝ := fun r k s =>
    if k = i ∨ k = j then (if s = r then 1 else 0) else 1
  have hc : ∀ r (τ : ι → Bool), ∏ k, c r k (τ k) = if τ i = r ∧ τ j = r then 1 else 0 := by
    intro r τ
    rw [Finset.prod_eq_mul i j hij]
    · simp only [c, true_or, or_true, ite_true]
      split_ifs <;> simp_all
    · intro k _ hk
      simp [c, hk.1, hk.2]
    · simp
    · simp
  have hw : ∀ τ : ι → Bool, (if τ i = τ j then (1 : ℝ) else 0) = ∑ r, ∏ k, c r k (τ k) := by
    intro τ
    simp_rw [hc]
    rw [Fintype.sum_bool]
    cases τ i <;> cases τ j <;> simp
  -- the kernel after the rotation
  let Q : Bool → (ι → Bool) → (ι → Bool) → ℝ := fun r τ τ' =>
    (rotM (t i) r (τ i) * rotM (t i) r (τ' i)) * (rotM (t j) r (τ j) * rotM (t j) r (τ' j))
  have hK : ∀ r (τ τ' : ι → Bool), (∀ k, k ≠ i → k ≠ j → τ k = τ' k) →
      ∏ k, ∑ s, c r k s * (rotM (t k) s (τ k) * rotM (t k) s (τ' k)) = Q r τ τ' := by
    intro r τ τ' h
    rw [Finset.prod_eq_mul i j hij]
    · simp only [c, true_or, or_true, ite_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, Q]
    · intro k _ hk
      simp only [c, hk.1, hk.2, or_self, ite_false, one_mul]
      rw [sum_rotM_mul_self, h k hk.1 hk.2, ite_eq_left rfl]
    · simp
    · simp
  have hK0 : ∀ r (τ τ' : ι → Bool), (¬ ∀ k, k ≠ i → k ≠ j → τ k = τ' k) →
      ∏ k, ∑ s, c r k s * (rotM (t k) s (τ k) * rotM (t k) s (τ' k)) = 0 := by
    intro r τ τ' h
    push Not at h
    obtain ⟨k, h1, h2, h3⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp only [c, h1, h2, or_self, ite_false, one_mul]
    rw [sum_rotM_mul_self, ite_eq_right h3]
  -- the sum over the second species
  have hsum : ∀ (r : Bool) (τ : ι → Bool),
      ∑ τ', ((∏ k, ∑ s, c r k s * (rotM (t k) s (τ k) * rotM (t k) s (τ' k)) : ℝ) : ℂ)
        * (g τ * conj (g τ'))
      = ((Q r τ τ : ℝ) : ℂ) * (g τ * conj (g τ))
        + if τ i ≠ τ j then ((Q r τ (τ ∘ Equiv.swap i j) : ℝ) : ℂ)
          * (g τ * conj (g (τ ∘ Equiv.swap i j))) else 0 := by
    intro r τ
    have hne : τ i ≠ τ j → τ ≠ τ ∘ Equiv.swap i j := by
      intro h h'
      apply h
      have := congrFun h' i
      rwa [Function.comp_apply, Equiv.swap_apply_left] at this
    have hterm : ∀ τ', τ' ≠ τ → (τ i ≠ τ j → τ' ≠ τ ∘ Equiv.swap i j) →
        ((∏ k, ∑ s, c r k s * (rotM (t k) s (τ k) * rotM (t k) s (τ' k)) : ℝ) : ℂ)
          * (g τ * conj (g τ')) = 0 := by
      intro τ' h1 h2
      by_cases h0 : g τ = 0
      · simp [h0]
      by_cases h0' : g τ' = 0
      · simp [h0']
      rw [hK0 r τ τ' ?_]
      · simp
      · intro h
        rcases eq_of_cnt_two hij h ((hg τ h0).trans (hg τ' h0').symm) with h3 | ⟨h3, h4⟩
        · exact h1 h3
        · exact h2 h3 h4
    by_cases h : τ i = τ j
    · rw [ite_eq_right (by simpa using h), add_zero, Finset.sum_eq_single τ]
      · rw [hK r τ τ fun _ _ _ => rfl]
      · intro τ' _ h1
        exact hterm τ' h1 fun h2 => absurd h h2
      · simp
    · rw [ite_eq_left h, Finset.sum_eq_add τ (τ ∘ Equiv.swap i j) (hne h)]
      · rw [hK r τ τ fun _ _ _ => rfl, hK r τ (τ ∘ Equiv.swap i j) fun k h1 h2 => by
          rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]]
      · intro τ' _ h1
        exact hterm τ' h1.1 fun _ => h1.2
      · simp
      · simp
  -- conclusion
  have key : ((∑ τ, (if τ i = τ j then 1 else 0) * ‖rotS t g τ‖ ^ 2 : ℝ) : ℂ)
      = ∑ r, ∑ τ, (((Q r τ τ : ℝ) : ℂ) * (g τ * conj (g τ))
        + if τ i ≠ τ j then ((Q r τ (τ ∘ Equiv.swap i j) : ℝ) : ℂ)
          * (g τ * conj (g (τ ∘ Equiv.swap i j))) else 0) := by
    have h1 : ∀ r : Bool, ∑ τ, (((Q r τ τ : ℝ) : ℂ) * (g τ * conj (g τ))
        + if τ i ≠ τ j then ((Q r τ (τ ∘ Equiv.swap i j) : ℝ) : ℂ)
          * (g τ * conj (g (τ ∘ Equiv.swap i j))) else 0)
        = ∑ τ, ((∏ k, c r k (τ k) : ℝ) : ℂ) * (rotS t g τ * conj (rotS t g τ)) := by
      intro r
      rw [sum_weight_rotS]
      exact Finset.sum_congr rfl fun τ _ => (hsum r τ).symm
    simp_rw [h1]
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    · have := congrArg (fun x : ℝ => (x : ℂ)) (hw τ)
      push_cast at this
      exact this
    · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
  have key2 := congrArg Complex.re key
  rw [Complex.ofReal_re] at key2
  rw [key2, Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fintype.sum_bool]
  have hn : (g τ * conj (g τ)) = ((‖g τ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hn]
  have hs : ∀ x : ℝ, Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := Real.sin_two_mul
  have e1 : (τ ∘ Equiv.swap i j) i = τ j := by simp
  have e2 : (τ ∘ Equiv.swap i j) j = τ i := by simp
  simp only [Q, e1, e2, hs]
  generalize g τ * conj (g (τ ∘ Equiv.swap i j)) = y
  cases h1 : τ i <;> cases h2 : τ j <;>
    simp only [rotM, ne_eq, not_true_eq_false, ite_false, reduceCtorEq, not_false_eq_true, ite_true,
      Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, add_zero] <;>
    ring

/-- The weight of a pair of particles of different species, symmetrized. -/
noncomputable def excH (t : ι → ℝ) (g : (ι → Bool) → ℂ) (i j : ι) (τ : ι → Bool) : ℝ :=
  1 / 2 * (Real.cos (t i) ^ 2 * Real.sin (t j) ^ 2 + Real.sin (t i) ^ 2 * Real.cos (t j) ^ 2)
      * (‖g τ‖ ^ 2 + ‖g (τ ∘ Equiv.swap i j)‖ ^ 2)
    + 1 / 2 * (Real.sin (2 * t i) * Real.sin (2 * t j))
      * (g τ * conj (g (τ ∘ Equiv.swap i j))).re

lemma abs_sin_two_mul_le (a b : ℝ) : |1 / 2 * (Real.sin (2 * a) * Real.sin (2 * b))|
    ≤ Real.cos a ^ 2 * Real.sin b ^ 2 + Real.sin a ^ 2 * Real.cos b ^ 2 := by
  rw [Real.sin_two_mul, Real.sin_two_mul, abs_le]
  constructor <;> nlinarith [sq_nonneg (Real.cos a * Real.sin b - Real.sin a * Real.cos b),
    sq_nonneg (Real.cos a * Real.sin b + Real.sin a * Real.cos b)]

lemma abs_re_mul_conj_le (x y : ℂ) : |(x * conj y).re| ≤ 1 / 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.im - y.im),
    sq_nonneg (x.re + y.re), sq_nonneg (x.im + y.im)]

lemma abs_exc_le (a b : ℝ) (x y : ℂ) :
    |1 / 2 * (Real.sin (2 * a) * Real.sin (2 * b)) * (x * conj y).re|
      ≤ 1 / 2 * (Real.cos a ^ 2 * Real.sin b ^ 2 + Real.sin a ^ 2 * Real.cos b ^ 2)
        * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [abs_mul]
  calc _ ≤ (Real.cos a ^ 2 * Real.sin b ^ 2 + Real.sin a ^ 2 * Real.cos b ^ 2)
        * (1 / 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :=
        mul_le_mul (abs_sin_two_mul_le a b) (abs_re_mul_conj_le x y) (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

lemma excH_nonneg (t : ι → ℝ) (g : (ι → Bool) → ℂ) (i j : ι) (τ : ι → Bool) :
    0 ≤ excH t g i j τ := by
  unfold excH
  linarith [(abs_le.1 (abs_exc_le (t i) (t j) (g τ) (g (τ ∘ Equiv.swap i j)))).1]

lemma comp_bijective (ρ : Equiv.Perm ι) :
    Function.Bijective fun τ : ι → Bool => τ ∘ ρ :=
  ⟨fun τ τ' h => by
    ext1 i; have := congrFun h (ρ.symm i); simpa using this,
   fun τ => ⟨τ ∘ ρ.symm, by ext1 i; simp⟩⟩

lemma sum_same_rotS' {n : ℕ} {g : (ι → Bool) → ℂ} (hg : Cons n g) (t : ι → ℝ) {i j : ι}
    (hij : i ≠ j) :
    ∑ τ, (if τ i = τ j then 1 else 0) * ‖rotS t g τ‖ ^ 2
      = ∑ τ, if τ i = τ j then (Real.cos (t i) ^ 2 * Real.cos (t j) ^ 2
            + Real.sin (t i) ^ 2 * Real.sin (t j) ^ 2) * ‖g τ‖ ^ 2
          else excH t g i j τ := by
  rw [sum_same_rotS hg t hij]
  set m := Real.cos (t i) ^ 2 * Real.sin (t j) ^ 2 + Real.sin (t i) ^ 2 * Real.cos (t j) ^ 2
  have h1 : ∑ τ : ι → Bool, (if τ i = τ j then 0 else 1 / 2 * m * ‖g τ‖ ^ 2)
      = ∑ τ : ι → Bool, (if τ i = τ j then 0 else 1 / 2 * m * ‖g (τ ∘ Equiv.swap i j)‖ ^ 2) := by
    rw [← Function.Bijective.sum_comp (comp_bijective (Equiv.swap i j))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, eq_comm]
  rw [← sub_eq_zero] at h1 ⊢
  rw [← Finset.sum_sub_distrib] at h1 ⊢
  rw [← h1]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold excH
  split_ifs <;> ring

end species

end GCOT
