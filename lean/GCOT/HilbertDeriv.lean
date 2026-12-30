import Mathlib

/-!
# Strong convergence of dyadic difference quotients in a Hilbert space

Let `V k`, `k = 0, 1, …`, be commuting contractions of a Hilbert space with `V k = (V (k+1))²`
(in the applications the translations by `2^{-k}`). If `‖V k f - f‖ ≤ 2^{-k} M` for all `k`, then the
difference quotients `2^k (V k f - f)` converge strongly. The proof uses only averages and the
parallelogram law.
-/

open Filter Topology

namespace GCOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The difference quotient `2^k (V k f - f)`. -/
noncomputable def hdq (V : ℕ → H →L[ℝ] H) (k : ℕ) (f : H) : H := (2 : ℝ) ^ k • (V k f - f)

/-- The average over the translates by `j 2^{-(l+n)}`, `0 ≤ j < 2^n`. -/
noncomputable def havg (V : ℕ → H →L[ℝ] H) (l : ℕ) : ℕ → H →L[ℝ] H
  | 0 => 1
  | n + 1 => havg V l n * ((2⁻¹ : ℝ) • (1 + V (l + n + 1)))

section

variable {V : ℕ → H →L[ℝ] H} (hV : ∀ k x, ‖V k x‖ ≤ ‖x‖) (hsq : ∀ k x, V k x = V (k + 1) (V (k + 1) x))
  (hc : ∀ k l, Commute (V k) (V l))

include hV in
lemma norm_half_le (k : ℕ) (x : H) : ‖((2⁻¹ : ℝ) • (1 + V k) : H →L[ℝ] H) x‖ ≤ ‖x‖ := by
  have e : ((2⁻¹ : ℝ) • (1 + V k) : H →L[ℝ] H) x = (2⁻¹ : ℝ) • (x + V k x) := rfl
  rw [e, norm_smul]
  have h1 := norm_add_le x (V k x)
  have h2 := hV k x
  rw [Real.norm_of_nonneg (by norm_num)]
  linarith

include hV in
lemma norm_havg_le (l n : ℕ) (x : H) : ‖havg V l n x‖ ≤ ‖x‖ := by
  induction n generalizing x with
  | zero => simp [havg]
  | succ n ih =>
    show ‖havg V l n (((2⁻¹ : ℝ) • (1 + V (l + n + 1)) : H →L[ℝ] H) x)‖ ≤ _
    exact (ih _).trans (norm_half_le hV _ x)

include hsq in
/-- The difference quotient at the step `2^{-l}` is the average of the translates of the one at the
step `2^{-(l+n)}`. -/
lemma havg_hdq (l n : ℕ) (f : H) : havg V l n (hdq V (l + n) f) = hdq V l f := by
  induction n with
  | zero => simp [havg]
  | succ n ih =>
    have e : ((2⁻¹ : ℝ) • (1 + V (l + n + 1)) : H →L[ℝ] H) (hdq V (l + n + 1) f) = hdq V (l + n) f := by
      show (2⁻¹ : ℝ) • (hdq V (l + n + 1) f + V (l + n + 1) (hdq V (l + n + 1) f)) = _
      unfold hdq
      rw [map_smul, map_sub, hsq (l + n) f, ← smul_add, smul_smul, pow_succ]
      congr 1
      · ring
      · abel
    show havg V l n (((2⁻¹ : ℝ) • (1 + V (l + n + 1)) : H →L[ℝ] H) (hdq V (l + (n + 1)) f)) = _
    rw [show l + (n + 1) = l + n + 1 by ring, e, ih]

include hV in
lemma norm_havg_sub_le {C : ℝ} (l n : ℕ) {x : H} (hx : ∀ j, ‖V j x - x‖ ≤ C * (2⁻¹ : ℝ) ^ j) :
    ‖havg V l n x - x‖ ≤ C * ((2⁻¹ : ℝ) ^ l - (2⁻¹ : ℝ) ^ (l + n)) := by
  induction n with
  | zero => simp [havg]
  | succ n ih =>
    have e : havg V l (n + 1) x - x
        = havg V l n ((2⁻¹ : ℝ) • (V (l + n + 1) x - x)) + (havg V l n x - x) := by
      show havg V l n ((2⁻¹ : ℝ) • (x + V (l + n + 1) x)) - x = _
      have e2 : (2⁻¹ : ℝ) • (x + V (l + n + 1) x) = (2⁻¹ : ℝ) • (V (l + n + 1) x - x) + x := by
        module
      rw [e2, map_add]; abel
    rw [e]
    have h1 := norm_havg_le hV l n ((2⁻¹ : ℝ) • (V (l + n + 1) x - x))
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
    have h2 := hx (l + n + 1)
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (hx 0); simpa using this
    have h3 : 0 ≤ C * (2⁻¹ : ℝ) ^ (l + n + 1) := by positivity
    have h4 : (2⁻¹ : ℝ) ^ (l + n) = 2 * (2⁻¹ : ℝ) ^ (l + n + 1) := by rw [pow_succ]; ring
    rw [show l + (n + 1) = l + n + 1 by ring]
    refine (norm_add_le _ _).trans ((add_le_add h1 ih).trans ?_)
    rw [h4]
    nlinarith

lemma commute_havg {T : H →L[ℝ] H} (hT : ∀ j, Commute T (V j)) (l n : ℕ) : Commute T (havg V l n) := by
  induction n with
  | zero => exact Commute.one_right T
  | succ n ih => exact ih.mul_right (((Commute.one_right T).add_right (hT _)).smul_right _)

include hc in
lemma havg_comm (k p l n : ℕ) : Commute (havg V k p) (havg V l n) :=
  commute_havg (fun j => (commute_havg (fun i => hc j i) k p).symm) l n

include hV hsq in
lemma norm_hdq_mono (f : H) : Monotone fun k => ‖hdq V k f‖ := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h := havg_hdq hsq k 1 f
  rw [← h]
  exact norm_havg_le hV k 1 _

include hV hc in
lemma norm_hdq_shift {f : H} {M : ℝ} (hM : ∀ k, ‖V k f - f‖ ≤ M * (2⁻¹ : ℝ) ^ k) (k j : ℕ) :
    ‖V j (hdq V k f) - hdq V k f‖ ≤ (2 ^ k * (2 * M)) * (2⁻¹ : ℝ) ^ j := by
  have hcm : V j (V k f) = V k (V j f) := by
    have := hc j k
    exact congrArg (fun T : H →L[ℝ] H => T f) this.eq
  have e : V j (hdq V k f) - hdq V k f = (2 : ℝ) ^ k • (V k (V j f - f) - (V j f - f)) := by
    unfold hdq
    rw [map_smul, map_sub, map_sub, hcm, ← smul_sub]
    congr 1; abel
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 := hM j
  have h2 : ‖V k (V j f - f) - (V j f - f)‖ ≤ 2 * ‖V j f - f‖ := by
    refine (norm_sub_le _ _).trans ?_
    have := hV k (V j f - f)
    linarith
  calc _ ≤ 2 ^ k * (2 * (M * (2⁻¹ : ℝ) ^ j)) := by gcongr; linarith
    _ = _ := by ring

include hV hsq hc in
/-- The key lower bound. -/
lemma le_norm_hdq_add {f : H} {M : ℝ} (hM : ∀ k, ‖V k f - f‖ ≤ M * (2⁻¹ : ℝ) ^ k) (k p n : ℕ) :
    2 * ‖hdq V k f‖ - 2 ^ k * (2 * M) * (2⁻¹ : ℝ) ^ (k + p)
      ≤ ‖hdq V (k + p) f + hdq V (k + p + n) f‖ := by
  set l := k + p
  set A := havg V l n
  set B := havg V k p
  have hM0 : 0 ≤ M := by have := (norm_nonneg _).trans (hM 0); simpa using this
  have h1 : A (hdq V (l + n) f) = hdq V l f := havg_hdq hsq l n f
  have h2 : B (hdq V l f) = hdq V k f := havg_hdq hsq k p f
  have h3 : B (A (hdq V l f)) = A (hdq V k f) := by
    rw [← h2]
    exact congrArg (fun T : H →L[ℝ] H => T (hdq V l f)) (havg_comm hc k p l n).eq
  have h4 : B (A (hdq V l f + hdq V (l + n) f)) = A (hdq V k f) + hdq V k f := by
    rw [map_add, map_add, h1, h2, h3]
  have h5 : ‖A (hdq V k f) + hdq V k f‖ ≤ ‖hdq V l f + hdq V (l + n) f‖ := by
    rw [← h4]; exact (norm_havg_le hV k p _).trans (norm_havg_le hV l n _)
  have h6 := norm_havg_sub_le hV l n (norm_hdq_shift hV hc hM k)
  have h7 : 2 * ‖hdq V k f‖ - ‖A (hdq V k f) - hdq V k f‖ ≤ ‖A (hdq V k f) + hdq V k f‖ := by
    have e : (2 : ℝ) • hdq V k f
        = (A (hdq V k f) + hdq V k f) - (A (hdq V k f) - hdq V k f) := by module
    have h8 := norm_sub_le (A (hdq V k f) + hdq V k f) (A (hdq V k f) - hdq V k f)
    rw [← e, norm_smul, Real.norm_of_nonneg (by norm_num)] at h8
    linarith
  have h9 : 0 ≤ 2 ^ k * (2 * M) * (2⁻¹ : ℝ) ^ (l + n) := by positivity
  have h10 : ‖A (hdq V k f) - hdq V k f‖ ≤ 2 ^ k * (2 * M) * (2⁻¹ : ℝ) ^ l := by
    refine h6.trans ?_
    rw [mul_sub]; linarith
  linarith

include hV hsq hc in
/-- **Strong convergence of the difference quotients.** -/
theorem cauchySeq_hdq {f : H} {M : ℝ} (hM : ∀ k, ‖V k f - f‖ ≤ M * (2⁻¹ : ℝ) ^ k) :
    CauchySeq fun k => hdq V k f := by
  have hM0 : 0 ≤ M := by have := (norm_nonneg _).trans (hM 0); simpa using this
  have hbd : ∀ k, ‖hdq V k f‖ ≤ M := by
    intro k
    unfold hdq
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 2 ^ k * (M * (2⁻¹ : ℝ) ^ k) := by gcongr; exact hM k
      _ = M := by rw [inv_pow]; field_simp
  have hmono := norm_hdq_mono hV hsq f
  have hb : BddAbove (Set.range fun k => ‖hdq V k f‖) := ⟨M, by rintro _ ⟨k, rfl⟩; exact hbd k⟩
  set L := ⨆ k, ‖hdq V k f‖ with hL
  have hLe : ∀ k, ‖hdq V k f‖ ≤ L := fun k => le_ciSup hb k
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hLe 0)
  have hLt : Tendsto (fun k => ‖hdq V k f‖) atTop (𝓝 L) := tendsto_atTop_ciSup hmono hb
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  set δ : ℝ := ε ^ 2 / (24 * (L + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨k, hk⟩ := (hLt.eventually (lt_mem_nhds (by linarith : L - δ < L))).exists
  have hlim : Tendsto (fun p : ℕ => 2 ^ k * (2 * M) * (2⁻¹ : ℝ) ^ (k + p)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun p : ℕ => (2⁻¹ : ℝ) ^ (k + p)) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      simpa [add_comm] using (tendsto_add_atTop_iff_nat k).2 this
    simpa using h1.const_mul (2 ^ k * (2 * M))
  obtain ⟨p, hp⟩ := (hlim.eventually (gt_mem_nhds hδ0)).exists
  refine ⟨k + p, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 := le_norm_hdq_add hV hsq hc hM k p n
  have h2 : 2 * L - 3 * δ ≤ ‖hdq V (k + p) f + hdq V (k + p + n) f‖ := by linarith
  have h3 := parallelogram_law_with_norm ℝ (hdq V (k + p) f) (hdq V (k + p + n) f)
  have h4 := hLe (k + p)
  have h5 := hLe (k + p + n)
  rw [dist_eq_norm, norm_sub_rev]
  set a := ‖hdq V (k + p) f‖
  set b := ‖hdq V (k + p + n) f‖
  set c := ‖hdq V (k + p) f + hdq V (k + p + n) f‖
  set e := ‖hdq V (k + p) f - hdq V (k + p + n) f‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hc0 : 0 ≤ c := norm_nonneg _
  have he0 : 0 ≤ e := norm_nonneg _
  have h6 : e ^ 2 ≤ 12 * L * δ := by
    have h7 : a ^ 2 ≤ L ^ 2 := by gcongr
    have h8 : b ^ 2 ≤ L ^ 2 := by gcongr
    rcases le_total 0 (2 * L - 3 * δ) with h9 | h9
    · have h10 : (2 * L - 3 * δ) ^ 2 ≤ c ^ 2 := by gcongr
      nlinarith [sq_nonneg δ]
    · nlinarith [sq_nonneg c]
  have h7 : 12 * L * δ < ε ^ 2 := by
    rw [hδ]
    rw [show 12 * L * (ε ^ 2 / (24 * (L + 1))) = ε ^ 2 * (L / (2 * (L + 1))) by field_simp; ring]
    have : L / (2 * (L + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith [sq_pos_of_pos hε]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt h6 h7)

include hV hc in
/-- The limit of the difference quotients is continuous under the translations. -/
theorem tendsto_shift_limit {f g : H} {M : ℝ} (hM : ∀ k, ‖V k f - f‖ ≤ M * (2⁻¹ : ℝ) ^ k)
    (hg : Tendsto (fun k => hdq V k f) atTop (𝓝 g)) : Tendsto (fun k => ‖V k g - g‖) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨l, hl⟩ := (Metric.tendsto_atTop.1 hg (ε / 4) (by positivity))
  have h1 := hl l le_rfl
  rw [dist_eq_norm] at h1
  have hlim : Tendsto (fun j : ℕ => (2 ^ l * (2 * M)) * (2⁻¹ : ℝ) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 ^ l * (2 * M))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_zero_right, norm_norm]
  have h2 := norm_hdq_shift hV hc hM l k
  have h3 := hN k hk
  have e : V k g - g = (V k (hdq V l f) - hdq V l f) + (hdq V l f - g) - V k (hdq V l f - g) := by
    rw [map_sub]; abel
  rw [e]
  have h4 := hV k (hdq V l f - g)
  have h5 := norm_sub_le ((V k (hdq V l f) - hdq V l f) + (hdq V l f - g)) (V k (hdq V l f - g))
  have h6 := norm_add_le (V k (hdq V l f) - hdq V l f) (hdq V l f - g)
  linarith

end

end GCOT
