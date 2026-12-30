import GCOT.ExcUpper

/-!
# Interaction cost after independent removal

The linear term is the interaction seen by the removed particles. Symmetry of
the ordered pair measure identifies the contributions of the two coordinates.
The quadratic remainder is bounded by the original interaction times `(t M)²`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GCOT
variable {d q : ℕ} {s : Stat}

lemma GC.pairS_swap (Γ : GC d q s) {F : X d × X d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p.swap ∂Γ.pairS = ∫⁻ p, F p ∂Γ.pairS := by
  have hswap : Measurable fun p => F (Prod.swap p) := hF.comp measurable_swap
  unfold pairS
  rw [lintegral_sum_measure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [(Γ n).lintegral_pair hswap, (Γ n).lintegral_pair hF]
  congr 1
  ext1 z
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun k => Finset.univ.erase k)
    (by simp [ne_comm])]
  rfl

lemma GC.two_mul_cost_eq_pairS (Γ : GC d q s) {w : X d → ℝ≥0∞}
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) :
    2 * Γ.cost w = ∫⁻ p, w (p.1 - p.2) ∂Γ.pairS := by
  unfold cost pairS
  rw [lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => (Γ n).two_mul_cost_eq_pair hw hwe

private lemma removal_coefficient {a b t M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M)
    (ht : 0 ≤ t) (htM : t * M ≤ 1) :
    ENNReal.ofReal (1 - t * a) * ENNReal.ofReal (1 - t * b) +
      ENNReal.ofReal t * (ENNReal.ofReal a + ENNReal.ofReal b) ≤
      1 + ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (M ^ 2) := by
  have h1 := sub_nonneg.2 ((mul_le_mul_of_nonneg_left haM ht).trans htM)
  have h2 := sub_nonneg.2 ((mul_le_mul_of_nonneg_left hbM ht).trans htM)
  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_mul ht,
    ← ENNReal.ofReal_add (mul_nonneg h1 h2) (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : a * b ≤ M ^ 2 := by rw [sq]; exact mul_le_mul haM hbM hb (ha.trans haM)
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]

lemma GC.removal_cost (Γ : GC d q s) {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {η : X d → ℝ} (hm : Measurable η) (hp : ∀ x, 0 ≤ η x)
    {M t : ℝ} (hM : ∀ x, η x ≤ M) (ht : 0 ≤ t) (htM : t * M ≤ 1) :
    2⁻¹ * (∫⁻ p, ENNReal.ofReal (1-t*η p.1) * ENNReal.ofReal (1-t*η p.2) * w (p.1 - p.2) ∂Γ.pairS)
      + ENNReal.ofReal t * (∫⁻ p, ENNReal.ofReal (η p.1) * w (p.1 - p.2) ∂Γ.pairS)
      ≤ Γ.cost w + ENNReal.ofReal (t^2) * (ENNReal.ofReal (M^2) * Γ.cost w) := by
  let F := fun p : X d × X d =>
    ENNReal.ofReal (1-t*η p.1) * ENNReal.ofReal (1-t*η p.2) * w (p.1 - p.2)
  let G := fun p : X d × X d => ENNReal.ofReal (η p.1) * w (p.1 - p.2)
  have hf : Measurable F := by unfold F; fun_prop
  have hg : Measurable G := by unfold G; fun_prop
  have h : (∫⁻ p, F p ∂Γ.pairS) + ENNReal.ofReal t *
      ((∫⁻ p, G p ∂Γ.pairS) + ∫⁻ p, G p.swap ∂Γ.pairS) ≤
      (1 + ENNReal.ofReal (t^2) * ENNReal.ofReal (M^2)) * ∫⁻ p, w (p.1 - p.2) ∂Γ.pairS := by
    rw [← lintegral_add_left hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left hf, ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun p => ?_
    simp only [F, G, Prod.fst_swap, Prod.snd_swap]
    rw [← hwe (p.2 - p.1), neg_sub, ← add_mul, ← mul_assoc (ENNReal.ofReal t), ← add_mul]
    exact mul_le_mul_left (removal_coefficient (hp _) (hp _) (hM _) (hM _) ht htM) _
  rw [Γ.pairS_swap hg, ← Γ.two_mul_cost_eq_pairS hw hwe] at h
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).1
  rw [mul_add, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  change (∫⁻ p, F p ∂Γ.pairS) + 2 * (ENNReal.ofReal t * ∫⁻ p, G p ∂Γ.pairS) ≤ _
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> ring

end GCOT
