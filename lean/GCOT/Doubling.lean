import GCOT.Radial

/-!
# The support for asymptotically doubling costs

Part (ii) of `thm:support_asymp_doubling`: for an asymptotically doubling cost `w` with
`inf_t t² m(2t) > 0`, every minimizer has finitely many particles, with an explicit bound.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d : ℕ}

/-- `w` is **asymptotically doubling**: `m(2t) ≥ C M(t)` for `t ≥ R`. -/
structure AsympDoubling (w : X d → ℝ≥0∞) (C R : ℝ) : Prop where
  pos : 0 < C
  nonneg : 0 ≤ R
  bound : ∀ t, R ≤ t → ENNReal.ofReal C * supW w t ≤ infW w (2 * t)

lemma infW_le_supW [NeZero d] (w : X d → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) : infW w t ≤ supW w t := by
  have h1 : ‖t • (coord (0 : Fin d) : X d)‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht]; simp
  exact (infW_le w h1.le).trans (le_supW w h1.ge)

lemma AsympDoubling.pow [NeZero d] {w : X d → ℝ≥0∞} {C R : ℝ} (h : AsympDoubling w C R) (k : ℕ)
    {t : ℝ} (ht : R ≤ t) : ENNReal.ofReal (C ^ (k + 1)) * supW w t ≤ infW w (2 ^ (k + 1) * t) := by
  have ht0 := h.nonneg.trans ht
  induction k with
  | zero => simpa using h.bound t ht
  | succ k ih =>
    have h1 : R ≤ 2 ^ (k + 1) * t := by
      have : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    calc ENNReal.ofReal (C ^ (k + 1 + 1)) * supW w t
        = ENNReal.ofReal C * (ENNReal.ofReal (C ^ (k + 1)) * supW w t) := by
          rw [pow_succ, mul_comm (C ^ (k + 1)), ENNReal.ofReal_mul h.pos.le, mul_assoc]
      _ ≤ ENNReal.ofReal C * infW w (2 ^ (k + 1) * t) := by gcongr
      _ ≤ ENNReal.ofReal C * supW w (2 ^ (k + 1) * t) := by
          gcongr; exact infW_le_supW w (by positivity)
      _ ≤ infW w (2 * (2 ^ (k + 1) * t)) := h.bound _ h1
      _ = _ := by congr 1; ring

/-- The function `1/√m(2s)`, frozen for `s ≤ R₀`. -/
noncomputable def gw (w : X d → ℝ≥0∞) (R₀ s : ℝ) : ℝ := √((infW w (2 * max s R₀)).toReal)⁻¹

/-- The assumptions of the theorem on the cost and on the lengths `r` and `R₀`. -/
structure LongRange (w : X d → ℝ≥0∞) (C R r R₀ Λ : ℝ) : Prop where
  doub : AsympDoubling w C R
  r_pos : 0 < r
  sup_fin : supW w r ≠ ∞
  R0_R : 16 * R ≤ R₀
  R0_r : 4 * r ≤ R₀
  lam_pos : 0 < Λ
  lam : ∀ t, 2 * R₀ ≤ t → ENNReal.ofReal Λ ≤ ENNReal.ofReal (t ^ 2) * infW w (2 * t)

namespace LongRange

variable [NeZero d] {w : X d → ℝ≥0∞} {C R r R₀ Λ : ℝ}

lemma R0_pos (h : LongRange w C R r R₀ Λ) : 0 < R₀ := by linarith [h.r_pos, h.R0_r]

lemma inf_fin (h : LongRange w C R r R₀ Λ) {t : ℝ} (ht : r ≤ t) : infW w t ≠ ∞ :=
  ne_top_of_le_ne_top h.sup_fin ((infW_anti w ht).trans (infW_le_supW w h.r_pos.le))

lemma inf_ne_zero (h : LongRange w C R r R₀ Λ) (t : ℝ) : infW w t ≠ 0 := by
  set T := max t (4 * R₀) with hT
  have h1 := h.lam (T / 2) (by have := le_max_right t (4 * R₀); linarith)
  rw [mul_div_cancel₀ T (two_ne_zero)] at h1
  have h2 : infW w T ≠ 0 := by
    intro h0
    rw [h0, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
    linarith [h.lam_pos]
  intro h0
  exact h2 (le_antisymm ((infW_anti w (le_max_left t (4 * R₀))).trans h0.le) bot_le)

lemma toReal_pos (h : LongRange w C R r R₀ Λ) {t : ℝ} (ht : r ≤ t) : 0 < (infW w t).toReal :=
  ENNReal.toReal_pos (h.inf_ne_zero t) (h.inf_fin ht)

lemma C_le_one (h : LongRange w C R r R₀ Λ) : C ≤ 1 := by
  set t := max r R with ht
  have h1 := h.doub.bound t (le_max_right _ _)
  have hr : r ≤ t := le_max_left _ _
  have hS : supW w t ≠ ∞ := ne_top_of_le_ne_top h.sup_fin (supW_anti w hr)
  have hr0 := h.r_pos
  have h2 : ENNReal.ofReal C * supW w t ≤ 1 * supW w t := by
    rw [one_mul]
    exact h1.trans ((infW_anti w (by linarith)).trans (infW_le_supW w (by linarith)))
  have h3 : supW w t ≠ 0 := fun h0 => h.inf_ne_zero t
    (le_antisymm ((infW_le_supW w (by linarith)).trans h0.le) bot_le)
  have h4 := (ENNReal.mul_le_mul_iff_left h3 hS).1 h2
  rwa [ENNReal.ofReal_le_one] at h4

lemma gw_arg (h : LongRange w C R r R₀ Λ) (s : ℝ) : r ≤ 2 * max s R₀ := by
  have := le_max_right s R₀
  linarith [h.r_pos, h.R0_r]

lemma gw_sq (s : ℝ) :
    gw w R₀ s ^ 2 = (infW w (2 * max s R₀)).toReal⁻¹ :=
  Real.sq_sqrt (inv_nonneg.2 ENNReal.toReal_nonneg)

lemma gw_nonneg (s : ℝ) : 0 ≤ gw w R₀ s := Real.sqrt_nonneg _

lemma gw_mono (h : LongRange w C R r R₀ Λ) : Monotone (gw w R₀) := by
  intro s s' hs
  unfold gw
  refine Real.sqrt_le_sqrt (inv_anti₀ (h.toReal_pos (h.gw_arg s')) ?_)
  refine ENNReal.toReal_mono (h.inf_fin (h.gw_arg s)) (infW_anti w ?_)
  have := max_le_max hs (le_refl R₀)
  linarith

lemma gw_mul (h : LongRange w C R r R₀ Λ) {s : ℝ} (hs : R₀ ≤ s) :
    ENNReal.ofReal (gw w R₀ s ^ 2) * infW w (2 * s) = 1 := by
  rw [gw_sq, max_eq_left hs]
  have h1 : r ≤ 2 * s := by linarith [h.r_pos, h.R0_r]
  rw [ENNReal.ofReal_inv_of_pos (h.toReal_pos h1), ENNReal.ofReal_toReal (h.inf_fin h1)]
  exact ENNReal.inv_mul_cancel (h.inf_ne_zero _) (h.inf_fin h1)

/-! ### The lower bound on the interaction -/

lemma pair_lower (h : LongRange w C R r R₀ Λ) {L : ℝ} {x y : X d} (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ ‖x‖) :
    1 ≤ ENNReal.ofReal (etaL (gw w R₀) R₀ L x ^ 2) * w (x - y) := by
  have e : clamp R₀ L ‖x‖ = max R₀ ‖x‖ := by unfold clamp; rw [min_eq_left hx]
  have h1 := le_etaL (L := L) h.gw_mono gw_nonneg h.R0_pos x
  rw [e] at h1
  rw [← h.gw_mul (le_max_left R₀ ‖x‖)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (gw_nonneg _) h1 2)) (infW_le w ?_)
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ 2 * max R₀ ‖x‖ := by linarith [le_max_right R₀ ‖x‖]

/-- The number of particles in the ball `B_L`. -/
noncomputable def nBall {N : ℕ} (L : ℝ) (x : Fin N → X d) : ℕ :=
  (Finset.univ.filter fun i => ‖x i‖ ≤ L).card

lemma sum_lower (h : LongRange w C R r R₀ Λ) (hwe : ∀ x, w (-x) = w x) {N : ℕ} (L : ℝ)
    (x : Fin N → X d) :
    ((nBall L x * (nBall L x - 1) : ℕ) : ℝ≥0∞)
      ≤ 2 * ∑ i, ENNReal.ofReal (etaL (gw w R₀) R₀ L (x i) ^ 2) * selfP w i x := by
  set T := Finset.univ.filter fun i => ‖x i‖ ≤ L with hT
  set η : Fin N → ℝ≥0∞ := fun i => ENNReal.ofReal (etaL (gw w R₀) R₀ L (x i) ^ 2) with hη
  have hmem : ∀ i, i ∈ T → ‖x i‖ ≤ L := fun i hi => (Finset.mem_filter.1 hi).2
  have h1 : ∀ i ∈ T, ∀ j ∈ T, 1 ≤ η i * w (x i - x j) + η j * w (x i - x j) := by
    intro i hi j hj
    rcases le_total ‖x j‖ ‖x i‖ with hij | hij
    · exact (h.pair_lower (hmem i hi) hij).trans le_self_add
    · have := h.pair_lower (hmem j hj) hij
      rw [← hwe (x j - x i), neg_sub] at this
      exact this.trans le_add_self
  have h2 : ∑ i ∈ T, ∑ j ∈ T.erase i, η j * w (x i - x j)
      = ∑ i ∈ T, ∑ j ∈ T.erase i, η i * w (x i - x j) := by
    have e : ∀ F : Fin N → Fin N → ℝ≥0∞, ∑ i ∈ T, ∑ j ∈ T.erase i, F i j
        = ∑ i ∈ T, ∑ j ∈ T, if j ≠ i then F i j else 0 := fun F => by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp [and_comm]
    rw [e, e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_left hij, ite_eq_left (Ne.symm hij), ← hwe (x j - x i), neg_sub]
  calc ((nBall L x * (nBall L x - 1) : ℕ) : ℝ≥0∞) = ∑ i ∈ T, ∑ _j ∈ T.erase i, (1 : ℝ≥0∞) := by
        rw [Finset.sum_congr rfl fun i hi => by
          rw [Finset.sum_const, Finset.card_erase_of_mem hi]]
        simp [nBall, ← hT]
    _ ≤ ∑ i ∈ T, ∑ j ∈ T.erase i, (η i * w (x i - x j) + η j * w (x i - x j)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          h1 i hi j (Finset.mem_of_mem_erase hj)
    _ = 2 * ∑ i ∈ T, ∑ j ∈ T.erase i, η i * w (x i - x j) := by
        simp_rw [Finset.sum_add_distrib]; rw [h2, two_mul]
    _ ≤ 2 * ∑ i, η i * selfP w i x := by
        gcongr
        refine (Finset.sum_le_sum fun i _ => ?_).trans
          (Finset.sum_le_sum_of_subset (Finset.subset_univ T))
        rw [← Finset.mul_sum]
        gcongr
        exact Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ (Finset.subset_univ _))

/-! ### The variable length -/

/-- `ℓ(x) = r + (|x| - R₀)₊/16`. -/
noncomputable def ellV (r R₀ : ℝ) (x : X d) : ℝ := r + max (‖x‖ - R₀) 0 / 16

lemma le_ellV (r R₀ : ℝ) (x : X d) : r ≤ ellV r R₀ x := by
  unfold ellV; linarith [le_max_right (‖x‖ - R₀) 0]

lemma lip_ellV (r R₀ : ℝ) : LipschitzWith (1 / 16 : ℝ≥0) (ellV (d := d) r R₀) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have e : ((1 / 16 : ℝ≥0) : ℝ) = 1 / 16 := by norm_num
  rw [e, Real.dist_eq]
  unfold ellV
  have h1 : |max (‖x‖ - R₀) 0 - max (‖y‖ - R₀) 0| ≤ |(‖x‖ - R₀) - (‖y‖ - R₀)| :=
    abs_max_sub_max_le_abs _ _ _
  have h2 : |(‖x‖ - R₀) - (‖y‖ - R₀)| ≤ dist x y := by
    rw [show (‖x‖ - R₀) - (‖y‖ - R₀) = ‖x‖ - ‖y‖ by ring, dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  rw [show r + max (‖x‖ - R₀) 0 / 16 - (r + max (‖y‖ - R₀) 0 / 16)
    = (max (‖x‖ - R₀) 0 - max (‖y‖ - R₀) 0) / 16 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 16)]
  linarith

lemma ellV_ge (h : LongRange w C R r R₀ Λ) {x : X d} (hx : 2 * R₀ ≤ ‖x‖) : ‖x‖ / 32 ≤ ellV r R₀ x := by
  unfold ellV
  linarith [le_max_left (‖x‖ - R₀) 0, h.r_pos]

/-! ### The upper bound -/

/-- The constant `A₂` of the paper, for bosons. -/
noncomputable def A2 (w : X d → ℝ≥0∞) (C r R₀ Λ : ℝ) : ℝ :=
  max (5 / (C ^ 2 * r ^ 2 * (infW w (8 * R₀)).toReal)) (4098 / (C ^ 3 * Λ))

/-- The constant `A₁` of the paper. -/
noncomputable def A1 (w : X d → ℝ≥0∞) (C r R₀ : ℝ) : ℝ≥0∞ :=
  max (ENNReal.ofReal (1 / C ^ 7)) (supW w r / infW w (8 * R₀))

/-- The square of the bound on the gradient of the weight. -/
noncomputable def gradB (w : X d → ℝ≥0∞) (R₀ L : ℝ) (x : X d) : ℝ :=
  if R₀ < ‖x‖ then (2 * gw w R₀ (2 * clamp R₀ L ‖x‖) / ‖x‖) ^ 2 else 0

lemma near_bound (h : LongRange w C R r R₀ Λ) {L : ℝ} {x : X d}
    (hx : ‖x‖ ≤ 2 * R₀) : gw w R₀ (2 * clamp R₀ L ‖x‖) ^ 2 ≤ (infW w (8 * R₀)).toReal⁻¹ := by
  have hR := h.R0_pos
  have h1 : clamp R₀ L ‖x‖ ≤ 2 * R₀ :=
    max_le (by linarith) ((min_le_left _ _).trans hx)
  have h2 : gw w R₀ (2 * clamp R₀ L ‖x‖) ≤ gw w R₀ (4 * R₀) := h.gw_mono (by linarith)
  calc _ ≤ gw w R₀ (4 * R₀) ^ 2 := pow_le_pow_left₀ (gw_nonneg _) h2 2
    _ = _ := by rw [gw_sq, max_eq_left (by linarith)]; congr 3; ring

lemma far_bound (h : LongRange w C R r R₀ Λ) {L : ℝ} {x : X d}
    (hx : 2 * R₀ < ‖x‖) : gw w R₀ (2 * clamp R₀ L ‖x‖) ^ 2 ≤ (infW w (4 * ‖x‖)).toReal⁻¹ := by
  have hR := h.R0_pos
  have h1 : clamp R₀ L ‖x‖ ≤ ‖x‖ := max_le (by linarith) (min_le_left _ _)
  have h2 : gw w R₀ (2 * clamp R₀ L ‖x‖) ≤ gw w R₀ (2 * ‖x‖) := h.gw_mono (by linarith)
  calc _ ≤ gw w R₀ (2 * ‖x‖) ^ 2 := pow_le_pow_left₀ (gw_nonneg _) h2 2
    _ = _ := by rw [gw_sq, max_eq_left (by linarith)]; congr 3; ring

/-- `1/m(4t) ≤ t²/(CΛ)` for `t ≥ 2R₀`. -/
lemma inv_inf_le (h : LongRange w C R r R₀ Λ) {t : ℝ} (ht : 2 * R₀ ≤ t) :
    (infW w (4 * t)).toReal⁻¹ ≤ t ^ 2 / (C * Λ) := by
  have hR := h.R0_pos
  have hC := h.doub.pos
  have hΛ := h.lam_pos
  have h1 : r ≤ 4 * t := by linarith [h.R0_r, h.r_pos]
  have h2 : r ≤ 2 * t := by linarith [h.R0_r, h.r_pos]
  have hp := h.toReal_pos h1
  have a1 := h.lam t ht
  have a2 : ENNReal.ofReal C * infW w (2 * t) ≤ infW w (4 * t) := by
    have := h.doub.bound (2 * t) (by linarith [h.R0_R, h.doub.nonneg])
    rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at this
    exact (mul_le_mul_right (infW_le_supW w (by linarith)) _).trans this
  have b1 : Λ ≤ t ^ 2 * (infW w (2 * t)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.inf_fin h2)) a1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hΛ.le, ENNReal.toReal_ofReal (sq_nonneg _)] at this
  have b2 : C * (infW w (2 * t)).toReal ≤ (infW w (4 * t)).toReal := by
    have := ENNReal.toReal_mono (h.inf_fin h1) a2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at this
  rw [inv_le_comm₀ hp (by have : 0 < t := by linarith
                          positivity), inv_div, div_le_iff₀ (by have : 0 < t := by linarith
                                                                positivity)]
  calc C * Λ ≤ C * (t ^ 2 * (infW w (2 * t)).toReal) := by gcongr
    _ = (C * (infW w (2 * t)).toReal) * t ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- The two kinetic terms. -/
lemma kin_bound (h : LongRange w C R r R₀ Λ) {L : ℝ} (x : X d) :
    etaL (gw w R₀) R₀ L x ^ 2 / ellV r R₀ x ^ 2 ≤ A2 w C r R₀ Λ / 2 ∧
    (1 + (1 + 4 * (1 / 16)) ^ 2) * (etaL (gw w R₀) R₀ L x ^ 2 / ellV r R₀ x ^ 2)
      + gradB w R₀ L x / 2 ≤ A2 w C r R₀ Λ := by
  have hR := h.R0_pos
  have hr := h.r_pos
  have hC := h.doub.pos
  have hC1 := h.C_le_one
  have hΛ := h.lam_pos
  have hℓ : 0 < ellV r R₀ x := hr.trans_le (le_ellV r R₀ x)
  have hη := etaL_nonneg (L := L) h.gw_mono gw_nonneg hR x
  have hη1 : etaL (gw w R₀) R₀ L x ^ 2 ≤ gw w R₀ (2 * clamp R₀ L ‖x‖) ^ 2 :=
    pow_le_pow_left₀ hη (etaL_le h.gw_mono gw_nonneg hR x) 2
  set Q := etaL (gw w R₀) R₀ L x ^ 2 / ellV r R₀ x ^ 2 with hQ
  rcases le_or_gt ‖x‖ (2 * R₀) with hx | hx
  · -- close to the origin
    set I := (infW w (8 * R₀)).toReal with hI
    have hI0 : 0 < I := h.toReal_pos (by linarith [h.R0_r])
    have h1 := h.near_bound (L := L) hx
    have q1 : Q ≤ 1 / (r ^ 2 * I) := by
      rw [hQ]
      calc _ ≤ I⁻¹ / r ^ 2 := by
            gcongr
            · exact hη1.trans h1
            · exact le_ellV r R₀ x
        _ = _ := by field_simp
    have q2 : gradB w R₀ L x ≤ 1 / 4 * (1 / (r ^ 2 * I)) := by
      unfold gradB
      split_ifs with hx'
      · rw [div_pow, mul_pow]
        calc _ ≤ 2 ^ 2 * I⁻¹ / (4 * r) ^ 2 := by
              gcongr
              exact h.R0_r.trans hx'.le
          _ = _ := by field_simp; norm_num
      · positivity
    have q3 : 5 * (1 / (r ^ 2 * I)) ≤ A2 w C r R₀ Λ := by
      refine le_trans ?_ (le_max_left _ _)
      rw [mul_one_div]
      have : C ^ 2 * r ^ 2 * I ≤ r ^ 2 * I := by
        have : C ^ 2 ≤ 1 := pow_le_one₀ hC.le hC1
        nlinarith [mul_pos (pow_pos hr 2) hI0]
      gcongr
    have q0 : 0 < 1 / (r ^ 2 * I) := by positivity
    constructor <;> nlinarith
  · -- far from the origin
    have hx0 : 0 < ‖x‖ := by linarith
    have h1 := (h.far_bound (L := L) hx).trans (h.inv_inf_le hx.le)
    have q1 : Q ≤ 1024 * (1 / (C * Λ)) := by
      rw [hQ]
      calc _ ≤ ‖x‖ ^ 2 / (C * Λ) / (‖x‖ / 32) ^ 2 := by
            gcongr
            · exact hη1.trans h1
            · exact h.ellV_ge hx.le
        _ = _ := by field_simp; norm_num
    have q2 : gradB w R₀ L x ≤ 4 * (1 / (C * Λ)) := by
      unfold gradB
      rw [ite_eq_left (by linarith), div_pow, mul_pow]
      calc _ ≤ 2 ^ 2 * (‖x‖ ^ 2 / (C * Λ)) / ‖x‖ ^ 2 := by gcongr
        _ = _ := by field_simp; norm_num
    have q3 : 4098 * (1 / (C * Λ)) ≤ A2 w C r R₀ Λ := by
      refine le_trans ?_ (le_max_right _ _)
      rw [mul_one_div]
      have : C ^ 3 * Λ ≤ C * Λ := by
        have : C ^ 3 ≤ C := by
          calc C ^ 3 = C ^ 2 * C := by ring
            _ ≤ 1 * C := by gcongr; exact pow_le_one₀ hC.le hC1
            _ = C := one_mul C
        gcongr
      gcongr
    have q0 : 0 < 1 / (C * Λ) := by positivity
    constructor <;> nlinarith

/-- The interaction term. -/
lemma pot_bound (h : LongRange w C R r R₀ Λ) {L : ℝ} (x : X d) :
    ENNReal.ofReal (etaL (gw w R₀) R₀ L x ^ 2) * supW w (ellV r R₀ x) ≤ A1 w C r R₀ := by
  have hR := h.R0_pos
  have hr := h.r_pos
  have hC := h.doub.pos
  have hη := etaL_nonneg (L := L) h.gw_mono gw_nonneg hR x
  have hη1 : etaL (gw w R₀) R₀ L x ^ 2 ≤ gw w R₀ (2 * clamp R₀ L ‖x‖) ^ 2 :=
    pow_le_pow_left₀ hη (etaL_le h.gw_mono gw_nonneg hR x) 2
  rcases le_or_gt ‖x‖ (2 * R₀) with hx | hx
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : r ≤ 8 * R₀ := by linarith [h.R0_r]
    rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_toReal (h.inf_fin h1),
      ← ENNReal.ofReal_inv_of_pos (h.toReal_pos h1)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hη1.trans (h.near_bound hx)))
      (supW_anti w (le_ellV r R₀ x))
  · refine le_trans ?_ (le_max_left _ _)
    have h1 : r ≤ 4 * ‖x‖ := by linarith [h.R0_r]
    have h2 := h.doub.pow 6 (t := ‖x‖ / 32) (by linarith [h.R0_R, h.doub.nonneg])
    rw [show (2 : ℝ) ^ (6 + 1) * (‖x‖ / 32) = 4 * ‖x‖ by ring] at h2
    have hne := h.inf_ne_zero (4 * ‖x‖)
    have hfi := h.inf_fin h1
    calc _ ≤ (infW w (4 * ‖x‖))⁻¹ * supW w (‖x‖ / 32) := by
          refine mul_le_mul' ?_ (supW_anti w (h.ellV_ge hx.le))
          have := ENNReal.ofReal_le_ofReal (hη1.trans (h.far_bound (L := L) hx))
          rwa [ENNReal.ofReal_inv_of_pos (h.toReal_pos h1), ENNReal.ofReal_toReal hfi] at this
      _ = ENNReal.ofReal (1 / C ^ 7) * ((infW w (4 * ‖x‖))⁻¹ *
            (ENNReal.ofReal (C ^ (6 + 1)) * supW w (‖x‖ / 32))) := by
          have e : ENNReal.ofReal (1 / C ^ 7) * ENNReal.ofReal (C ^ (6 + 1)) = 1 := by
            rw [← ENNReal.ofReal_mul (by positivity), one_div,
              inv_mul_cancel₀ (pow_pos hC 7).ne', ENNReal.ofReal_one]
          calc _ = 1 * ((infW w (4 * ‖x‖))⁻¹ * supW w (‖x‖ / 32)) := by rw [one_mul]
            _ = _ := by rw [← e]; ring
      _ ≤ ENNReal.ofReal (1 / C ^ 7) * ((infW w (4 * ‖x‖))⁻¹ * infW w (4 * ‖x‖)) := by gcongr
      _ = _ := by rw [ENNReal.inv_mul_cancel hne hfi, mul_one]

end LongRange

end GCOT
