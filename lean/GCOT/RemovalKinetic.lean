import GCOT.ExcUpper
import GCOT.Stability

/-!
# Kinetic energy under mass removal

Polarize the term ∇f · ∇(η f) to keep all integrals nonnegative, then
estimate the remainder using the Lipschitz bound on √(1 − t η).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT.Removal
noncomputable section

variable {d : ℕ} {f η : X d → ℝ} {M t : ℝ} {L : ℝ≥0}

def cut (η : X d → ℝ) (t : ℝ) (x : X d) := √(1-t*η x)

lemma cut_sq (hM : ∀ x, η x ≤ M) (ht : 0 ≤ t) (htM : t*M ≤ 1/2) (x : X d) :
    cut η t x ^ 2 = 1-t*η x :=
  Real.sq_sqrt (by linarith [mul_le_mul_of_nonneg_left (hM x) ht])

lemma cut_le (hp : ∀ x, 0 ≤ η x) (ht : 0 ≤ t) (x : X d) : |cut η t x| ≤ 1 := by
  rw [cut, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left zero_le_one]
  linarith [mul_nonneg ht (hp x)]

lemma cut_lip (hL : LipschitzWith L η) (hM : ∀ x, η x ≤ M) (ht : 0 ≤ t) (htM : t*M ≤ 1/2) :
    LipschitzWith (t.toNNReal * L) (cut η t) := by
  have h (x : X d) : 1/2 ≤ 1-t*η x := by linarith [mul_le_mul_of_nonneg_left (hM x) ht]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  refine (abs_sqrt_sub_le (h x) (h y)).trans ?_
  rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg ht, ← Real.dist_eq,
    dist_comm (η y)]
  rw [NNReal.coe_mul, Real.coe_toNNReal t ht]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) ht

private lemma balance {f df a da b db t L : ℝ} (hs : a^2 = 1-t*b)
    (hd : da*a + a*da = 0 - t*db) (hl : |da| ≤ t*L) :
    (da*f+a*df)^2 + t/2 * (df + (db*f+b*df))^2 ≤
      df^2 + t/2 * (df^2 + (db*f+b*df)^2) + t^2 * (L^2*f^2) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs, mul_pow] at h1
  linear_combination df^2 * hs + df*f * hd + f^2 * h1

lemma kinetic_one (i : Fin d) (hr : (trFlow d (coord i)).Reg f)
    (hL : LipschitzWith L η) (hp : ∀ x, 0 ≤ η x) (hM : ∀ x, η x ≤ M)
    (ht : 0 ≤ t) (htM : t*M ≤ 1/2) :
    let τ := trFlow d (coord i)
    τ.energy (fun x => cut η t x * f x) +
      ENNReal.ofReal (t/2) * τ.energy (fun x => f x + η x * f x) ≤
      τ.energy f + ENNReal.ofReal (t/2) * (τ.energy f + τ.energy (fun x => η x * f x)) +
        ENNReal.ofReal (t^2) * (ENNReal.ofReal ((L : ℝ)^2) * ∫⁻ x, ‖f x‖ₑ ^ 2) := by
  intro τ
  have ha := cut_lip hL hM ht htM
  have hv : τ.Reg (fun x => cut η t x * f x) :=
    hr.smul_bl ha.continuous.measurable (cut_le hp ht) (bl_shift ha i)
  have hg : τ.Reg (fun x => η x * f x) :=
    hr.smul_bl hL.continuous.measurable (fun x => (abs_of_nonneg (hp x)).trans_le (hM x)) (bl_shift hL i)
  have hm (g : X d → ℝ) := (Flow.measurable_deriv (τ := τ) g).eNorm.pow_const 2
  change τ.Reg f at hr
  rw [← hv.lintegral_deriv, ← (hr.add hg).lintegral_deriv, ← hg.lintegral_deriv, ← hr.lintegral_deriv,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (hm _),
    ← lintegral_add_left (hm f), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (hm f), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left ((hm f).fun_add (((hm f).fun_add (hm _)).const_mul _))]
  refine lintegral_mono_ae ?_
  filter_upwards [hr.deriv_add hg, hr.deriv_smul (G := cut η t) hv, hr.deriv_smul (G := η) hg,
    ae_hasDerivAt_shift ha i, ae_hasDerivAt_shift hL i] with x hs hd hg' h1 h2
  let da := lineDeriv ℝ (cut η t) x (coord i)
  let db := lineDeriv ℝ η x (coord i)
  have he : da * cut η t x + cut η t x * da = 0 - t * db := by
    have hu : (fun y => cut η t (τ.act y x) * cut η t (τ.act y x)) =
        (fun y => 1 - t * η (τ.act y x)) := funext fun y => by rw [← sq, cut_sq hM ht htM]
    have hb := h1.mul h1
    change HasDerivAt (fun y => cut η t (τ.act y x) * cut η t (τ.act y x))
      (da * cut η t (τ.act 0 x) + cut η t (τ.act 0 x) * da) 0 at hb
    rw [hu, τ.act_zero] at hb
    exact hb.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (h2.const_mul t))
  have hl : |da| ≤ t*L := by
    have h := norm_lineDeriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) (v := coord i) ha
    rw [Real.norm_eq_abs] at h
    rw [NNReal.coe_mul, Real.coe_toNNReal t ht] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (norm_coord_le i))
  have h3 : τ.deriv (fun x => cut η t x * f x) x = da * f x + cut η t x * τ.deriv f x := hd _ h1
  have h4 : τ.deriv (fun x => η x * f x) x = db * f x + η x * τ.deriv f x := hg' _ h2
  rw [hs,h3,h4]
  have h := ENNReal.ofReal_le_ofReal (balance (f := f x) (df := τ.deriv f x)
    (cut_sq hM ht htM x) he hl)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_mul (sq_nonneg t), ENNReal.ofReal_mul (sq_nonneg (L : ℝ))] at h
  simpa only [Flow.enorm_real_sq] using h

lemma kinetic (hr : ∀ i, (trFlow d (coord i)).Reg f)
    (hL : LipschitzWith L η) (hp : ∀ x, 0 ≤ η x) (hM : ∀ x, η x ≤ M)
    (ht : 0 ≤ t) (htM : t*M ≤ 1/2) :
    weiz (fun x => cut η t x * f x) + ENNReal.ofReal (t/2) * weiz (fun x => f x + η x * f x) ≤
      weiz f + ENNReal.ofReal (t/2) * (weiz f + weiz (fun x => η x * f x)) +
      ENNReal.ofReal (t^2) * (d * (ENNReal.ofReal ((L : ℝ)^2) * ∫⁻ x, ‖f x‖ₑ ^ 2)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => kinetic_one i (hr i) hL hp hM ht htM
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simpa only [weiz, mul_left_comm (d : ℝ≥0∞)] using h

end
end GCOT.Removal
