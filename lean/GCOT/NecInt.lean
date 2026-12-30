import Mathlib

/-!
# The integrals for the mutual interaction of the tubes
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

/-! ### The double integral -/

lemma three_prod_le (x y z : ℝ≥0∞) : x * y * z ≤ (x * y) ^ (3 / 2 : ℝ) + (x * z) ^ (3 / 2 : ℝ) + (y * z) ^ (3 / 2 : ℝ) := by
  set m := max (x * y) (max (x * z) (y * z)) with hm
  have h1 : x * y * z ≤ m ^ (3 / 2 : ℝ) := by
    have h2 : (x * y * z) ^ (2 : ℝ) ≤ m ^ (3 : ℝ) := by
      calc (x * y * z) ^ (2 : ℝ) = (x * y) * (x * z) * (y * z) := by rw [ENNReal.rpow_two]; ring
        _ ≤ m * m * m := mul_le_mul' (mul_le_mul' (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))) ((le_max_right _ _).trans (le_max_right _ _))
        _ = m ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; ring
    have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h3
    norm_num at h3 ⊢
    exact h3
  refine h1.trans ?_
  rcases max_choice (x * y) (max (x * z) (y * z)) with h | h
  · rw [hm, h, add_assoc]; exact le_self_add
  · rw [hm, h]
    rcases max_choice (x * z) (y * z) with h | h
    · rw [h]; exact le_add_right le_add_self
    · rw [h]; exact le_add_self

/-- The power of a distance. -/
noncomputable def pw (p t : ℝ) : ℝ≥0∞ := ENNReal.ofReal |t| ^ (-p)

lemma measurable_pw (p : ℝ) : Measurable (pw p) := (measurable_id.abs.ennreal_ofReal).pow_const _

lemma pw_of_pos {p t : ℝ} (ht : 0 < t) : pw p t = ENNReal.ofReal (t ^ (-p)) := by
  unfold pw; rw [abs_of_pos ht, ENNReal.ofReal_rpow_of_pos ht]

lemma pw_mul (p q t : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) : pw p t * pw q t = pw (p + q) t := by
  unfold pw
  rw [show -(p + q) = -p + -q by ring]
  by_cases h0 : ENNReal.ofReal |t| = 0
  · rw [h0]
    rcases hp.eq_or_lt with h | h
    · rw [← h]; simp
    rcases hq.eq_or_lt with h' | h'
    · rw [← h']; simp
    rw [ENNReal.zero_rpow_of_neg (by linarith), ENNReal.zero_rpow_of_neg (by linarith), ENNReal.zero_rpow_of_neg (by linarith), ENNReal.top_mul_top]
  · rw [ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top]

lemma pw_rpow (p q t : ℝ) : pw p t ^ q = pw (p * q) t := by unfold pw; rw [← ENNReal.rpow_mul, neg_mul]

lemma pw_int {p : ℝ} (hp : p < 1) : ∫⁻ t in Ioo (0 : ℝ) 1, pw p t ≠ ∞ := by
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ (-p)) volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun t => ENNReal.ofReal (t ^ (-p))) fun t ht => pw_of_pos ht.1]
  exact h1.lintegral_lt_top.ne

lemma pw_int2 {p : ℝ} (hp : p < 1) : ∫⁻ t in Ioo (-1 : ℝ) 1, pw p t ≠ ∞ := by
  have h1 : Ioo (-1 : ℝ) 1 ⊆ (Neg.neg ⁻¹' Ioo (0 : ℝ) 1 ∪ {0}) ∪ Ioo 0 1 := fun t ht => by
    rcases lt_trichotomy t 0 with h | h | h
    · exact Or.inl (Or.inl ⟨by show 0 < -t; linarith, by show -t < 1; linarith [ht.1]⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨h, ht.2⟩
  refine ne_top_of_le_ne_top ?_ ((lintegral_mono_set h1).trans ((lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)))
  have h2 : ∫⁻ t in Neg.neg ⁻¹' Ioo (0 : ℝ) 1, pw p t = ∫⁻ t in Ioo (0 : ℝ) 1, pw p t := by
    have h3 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage (s := Ioo (0 : ℝ) 1) measurableSet_Ioo (measurable_pw p)
    rw [← h3]
    refine lintegral_congr fun t => ?_
    unfold pw; rw [abs_neg]
  rw [h2]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨pw_int hp, ?_⟩, pw_int hp⟩
  rw [lintegral_singleton]; simp

/-- The translated integrals. -/
lemma pw_shift {p : ℝ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : ∫⁻ s in Ioo (0 : ℝ) 1, pw p (r - s) ≤ ∫⁻ t in Ioo (-1 : ℝ) 1, pw p t := by
  have h1 : Ioo (0 : ℝ) 1 ⊆ (fun s => r - s) ⁻¹' Ioo (-1 : ℝ) 1 := fun s hs => ⟨by show -1 < r - s; linarith [hr.1, hs.2], by show r - s < 1; linarith [hr.2, hs.1]⟩
  refine (lintegral_mono_set h1).trans (le_of_eq ?_)
  exact ((volume : Measure ℝ).measurePreserving_sub_left r).setLIntegral_comp_preimage measurableSet_Ioo (measurable_pw p)

/-- The double integral for the mutual interaction. -/
noncomputable def mutI : ℝ≥0∞ := ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) 1, pw (1 / 2) (r - s) * pw (1 / 2) r * pw (1 / 2) s

theorem mutI_ne_top : mutI ≠ ∞ := by
  have hp : (3 / 4 : ℝ) < 1 := by norm_num
  set K₁ := ∫⁻ t in Ioo (0 : ℝ) 1, pw (3 / 4) t with hK₁
  set K₂ := ∫⁻ t in Ioo (-1 : ℝ) 1, pw (3 / 4) t with hK₂
  have h1 : K₁ ≠ ∞ := pw_int hp
  have h2 : K₂ ≠ ∞ := pw_int2 hp
  have hm := measurable_pw (3 / 4)
  have hms : ∀ r : ℝ, Measurable fun s : ℝ => pw (3 / 4) (r - s) := fun r => hm.comp (measurable_const.sub measurable_id)
  have e : ∀ u v : ℝ, (pw (1 / 2) u * pw (1 / 2) v) ^ (3 / 2 : ℝ) = pw (3 / 4) u * pw (3 / 4) v := fun u v => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), pw_rpow, pw_rpow]; norm_num
  have hm2 : Measurable (Function.uncurry fun r s : ℝ => pw (3 / 4) (r - s) * pw (3 / 4) s) :=
    (hm.comp (measurable_fst.sub measurable_snd)).mul (hm.comp measurable_snd)
  have hJ : ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) 1, pw (3 / 4) (r - s) * pw (3 / 4) s ≤ K₂ * K₁ := by
    rw [lintegral_lintegral_swap hm2.aemeasurable]
    calc _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, K₂ * pw (3 / 4) s := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
          rw [lintegral_mul_const _ (show Measurable fun r : ℝ => pw (3 / 4) (r - s) from hm.comp (measurable_id.sub measurable_const))]
          gcongr
          refine le_trans (le_of_eq ?_) (pw_shift hs)
          refine lintegral_congr fun r => ?_
          unfold pw; rw [abs_sub_comm]
      _ = _ := lintegral_const_mul _ hm
  have hle : mutI ≤ ∫⁻ r in Ioo (0 : ℝ) 1, (K₂ * pw (3 / 4) r + (∫⁻ s in Ioo (0 : ℝ) 1, pw (3 / 4) (r - s) * pw (3 / 4) s) + pw (3 / 4) r * K₁) := by
    unfold mutI
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
    calc _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, (pw (3 / 4) (r - s) * pw (3 / 4) r + pw (3 / 4) (r - s) * pw (3 / 4) s + pw (3 / 4) r * pw (3 / 4) s) := by
          refine lintegral_mono fun s => ?_
          refine (three_prod_le _ _ _).trans (le_of_eq ?_)
          rw [e, e, e]
      _ = (∫⁻ s in Ioo (0 : ℝ) 1, pw (3 / 4) (r - s)) * pw (3 / 4) r + (∫⁻ s in Ioo (0 : ℝ) 1, pw (3 / 4) (r - s) * pw (3 / 4) s) + pw (3 / 4) r * K₁ := by
          have hm4 : Measurable fun s : ℝ => pw (3 / 4) (r - s) * pw (3 / 4) s := (hms r).mul hm
          rw [lintegral_add_right _ (hm.const_mul _), lintegral_add_right _ hm4, lintegral_mul_const _ (hms r), lintegral_const_mul _ hm]
      _ ≤ _ := by gcongr; exact pw_shift hr
  refine ne_top_of_le_ne_top ?_ hle
  have hm3 : Measurable fun r : ℝ => ∫⁻ s in Ioo (0 : ℝ) 1, pw (3 / 4) (r - s) * pw (3 / 4) s := hm2.lintegral_prod_right'
  have hm5 : Measurable fun r : ℝ => pw (3 / 4) r * K₁ := hm.mul_const _
  rw [lintegral_add_right _ hm5, lintegral_add_right _ hm3, lintegral_const_mul _ hm, lintegral_mul_const _ hm]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top h2 h1, ne_top_of_le_ne_top (ENNReal.mul_ne_top h2 h1) hJ⟩, ENNReal.mul_ne_top h1 h1⟩

/-! ### The sum over the pairs -/

lemma sum_inv_sqrt (L : ℕ) : ∑ m ∈ Finset.range L, 1 / √((m : ℝ) + 1) ≤ 2 * √L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have h0 : 0 < √((L : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h1 : √((L : ℝ) + 1) ^ 2 = L + 1 := Real.sq_sqrt (by positivity)
    have h2 : √(L : ℝ) ^ 2 = L := Real.sq_sqrt (by positivity)
    have h3 : 1 / √((L : ℝ) + 1) ≤ 2 * √((L : ℝ) + 1) - 2 * √(L : ℝ) := by
      rw [div_le_iff₀ h0]
      nlinarith [sq_nonneg (√((L : ℝ) + 1) - √(L : ℝ))]
    push_cast
    linarith

/-- The sum over the pairs of directions. -/
theorem sum_pairs (L : ℕ) : ∑ i : Fin L, ∑ j ∈ Finset.Ioi i, pw (1 / 2) (((j : ℝ) - i) / L) ≤ ENNReal.ofReal (2 * L ^ 2) := by
  rcases Nat.eq_zero_or_pos L with h0 | hL
  · subst h0; simp
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : ∀ i : Fin L, ∑ j ∈ Finset.Ioi i, pw (1 / 2) (((j : ℝ) - i) / L) ≤ ENNReal.ofReal (2 * L) := fun i => by
    have h2 : ∑ j ∈ Finset.Ioi i, pw (1 / 2) (((j : ℝ) - i) / L) ≤ ∑ m ∈ Finset.range L, pw (1 / 2) (((m : ℝ) + 1) / L) := by
      refine Finset.sum_le_sum_of_injOn (fun j : Fin L => (j : ℕ) - i - 1) ?_ ?_ ?_ fun _ _ _ => zero_le
      · intro j hj k hk hjk
        have hj0 : i < j := by simpa using hj
        have hk0 : i < k := by simpa using hk
        have hj' : (i : ℕ) < j := hj0
        have hk' : (i : ℕ) < k := hk0
        dsimp only at hjk
        exact Fin.ext (by omega)
      · intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
        have : (j : ℕ) < L := j.2
        exact Finset.mem_range.2 (by omega)
      · intro j hj
        have hj0 : i < j := by simpa using hj
        have hj' : (i : ℕ) < j := hj0
        refine le_of_eq ?_
        congr 2
        have : (((j : ℕ) - i - 1 : ℕ) : ℝ) = (j : ℝ) - i - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_sub hj'.le]; simp
        rw [this]; ring
    refine h2.trans ?_
    have h3 : ∀ m ∈ Finset.range L, pw (1 / 2) (((m : ℝ) + 1) / L) = ENNReal.ofReal (√L * (1 / √((m : ℝ) + 1))) := fun m _ => by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [pw_of_pos (by positivity), Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div hm.le, inv_div]
      congr 1; ring
    rw [Finset.sum_congr rfl h3, ← ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity, ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    calc √(L : ℝ) * ∑ m ∈ Finset.range L, 1 / √((m : ℝ) + 1) ≤ √(L : ℝ) * (2 * √L) := by gcongr; exact sum_inv_sqrt L
      _ = 2 * L := by rw [mul_left_comm, Real.mul_self_sqrt hL'.le]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hL'.le]
  congr 1; ring

end GCOT
