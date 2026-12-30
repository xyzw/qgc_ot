import GCOT.NecGeom
import GCOT.Hardy

/-!
# The mutual interaction of the tubes
-/

open MeasureTheory Filter Topology Set Laplacian InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d : ℕ} [NeZero d]

/-- A point of the tube is close to its axis. -/
lemma axis_dist {w : ℝ} (hw : 0 < w) {u : X d} (hu : ∀ k, k ≠ 0 → |u k| < w) : ‖u - u 0 • coord 0‖ ≤ d * w := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hk1 : ∀ k : Fin d, ‖(u - u 0 • (coord 0 : X d)) k‖ ^ 2 ≤ w ^ 2 := fun k => by
    have h0 : (u - u 0 • (coord 0 : X d)) k = u k - u 0 * (if k = 0 then 1 else 0) := by
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; simp
    rw [h0]
    by_cases hk : k = 0
    · rw [hk, ite_eq_left rfl, mul_one, sub_self, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg w
    · rw [ite_eq_right hk, mul_zero, sub_zero, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu k hk).le 2
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) hw.le, ?_⟩
  calc ∑ k, ‖(u - u 0 • (coord 0 : X d)) k‖ ^ 2 ≤ ∑ _k : Fin d, w ^ 2 := Finset.sum_le_sum fun k _ => hk1 k
    _ = d * w ^ 2 := by simp
    _ ≤ (d * w) ^ 2 := by nlinarith [sq_nonneg w, mul_nonneg (by linarith : (0 : ℝ) ≤ d) (sq_nonneg w)]

/-- The rotated tubes. -/
structure Tubes (d : ℕ) [NeZero d] (a w K ℓ : ℝ) (L : ℕ) (b g : X d → ℝ) (i1 : Fin d) (R : Fin L → X d ≃ₗᵢ[ℝ] X d) : Prop where
  U : UTube d a w K b g
  ha : 0 < a
  ha1 : a ≤ 1
  hw : 0 < w
  hℓ : 0 < ℓ
  hdw : d * w ≤ a / (8 * L)
  h01 : i1 ≠ 0
  hR : ∀ i : Fin L, R i (dirE i1 ((i : ℝ) / L)) = coord 0

namespace Tubes

variable {a w K ℓ : ℝ} {L : ℕ} {b g : X d → ℝ} {i1 : Fin d} {R : Fin L → X d ≃ₗᵢ[ℝ] X d} (T : Tubes d a w K ℓ L b g i1 R)
include T

lemma near_axis {i : Fin L} {x : X d} (hx : b (sim (R i) ℓ x) ≠ 0) : ‖x - (ℓ * sim (R i) ℓ x 0) • dirE i1 ((i : ℝ) / L)‖ ≤ ℓ * (a / (8 * L)) := by
  have hℓ := T.hℓ
  set u := sim (R i) ℓ x with hu
  have h1 : R i x = ℓ • u := by rw [hu, sim_apply, smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul]
  have h2 : ‖x - (ℓ * u 0) • dirE i1 ((i : ℝ) / L)‖ = ℓ * ‖u - u 0 • coord 0‖ := by
    rw [← (R i).norm_map, map_sub, map_smul, T.hR i, h1, mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hℓ.le]
  rw [h2]
  exact mul_le_mul_of_nonneg_left ((axis_dist T.hw ((T.U.supp u).1 hx).2).trans T.hdw) hℓ.le

lemma norm_bounds {i : Fin L} {x : X d} (hx : b (sim (R i) ℓ x) ≠ 0) :
    a < sim (R i) ℓ x 0 ∧ sim (R i) ℓ x 0 < 1 ∧ ℓ * sim (R i) ℓ x 0 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * (ℓ * sim (R i) ℓ x 0) := by
  have hℓ := T.hℓ
  have ha := T.ha
  obtain ⟨⟨h1, h2⟩, h3⟩ := (T.U.supp _).1 hx
  set u := sim (R i) ℓ x with hu
  have h4 : ‖x‖ = ℓ * ‖u‖ := norm_sim (R i) hℓ x
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne')
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h4]
    refine mul_le_mul_of_nonneg_left ?_ hℓ.le
    have := EuclideanSpace.norm_eq u
    have h5 : |u 0| ≤ ‖u‖ := by simpa using PiLp.norm_apply_le u 0
    exact (le_abs_self _).trans h5
  · have h5 := T.near_axis hx
    have h6 : ‖(ℓ * u 0) • dirE i1 ((i : ℝ) / L)‖ = ℓ * u 0 := by
      rw [norm_smul, dirE_norm i1 T.h01, mul_one, Real.norm_of_nonneg (mul_pos hℓ (ha.trans h1)).le]
    have h7 := norm_sub_norm_le x ((ℓ * u 0) • dirE i1 ((i : ℝ) / L))
    rw [h6] at h7
    have h8 : a / (8 * L) ≤ u 0 := by
      refine le_trans ?_ h1.le
      rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith

/-- The separation of the tubes. -/
lemma sep {i j : Fin L} (hij : i ≠ j) {x y : X d} (hx : b (sim (R i) ℓ x) ≠ 0) (hy : b (sim (R j) ℓ y) ≠ 0) :
    0 < ‖x - y‖ ∧ ℓ / 2 * √(|sim (R i) ℓ x 0 - sim (R j) ℓ y 0| * √(sim (R i) ℓ x 0 * sim (R j) ℓ y 0) * |(i : ℝ) / L - (j : ℝ) / L|) ≤ ‖x - y‖ := by
  have hℓ := T.hℓ
  have ha := T.ha
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne')
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨r1, -, -, -⟩ := T.norm_bounds hx
  obtain ⟨s1, -, -, -⟩ := T.norm_bounds hy
  have n1 := T.near_axis hx
  have n2 := T.near_axis hy
  set r := sim (R i) ℓ x 0 with hr
  set s := sim (R j) ℓ y 0 with hs
  set θ := (i : ℝ) / L with hθ
  set θ' := (j : ℝ) / L with hθ'
  have hdiff : θ - θ' = ((i : ℝ) - j) / L := by rw [hθ, hθ']; ring
  have hij1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have h1 : (i : ℤ) - j ≠ 0 := fun h => hij (Fin.ext (by omega))
    exact_mod_cast Int.one_le_abs h1
  have hij2 : |(i : ℝ) - j| ≤ L := by
    have h1 : (i : ℝ) < L := by exact_mod_cast i.2
    have h2 : (j : ℝ) < L := by exact_mod_cast j.2
    have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  have hab : |θ - θ'| = |(i : ℝ) - j| / L := by rw [hdiff, abs_div, abs_of_pos hL0]
  have hθ1 : |θ - θ'| ≤ 1 := by rw [hab, div_le_one hL0]; exact hij2
  have hθ2 : 1 / L ≤ |θ - θ'| := by rw [hab]; gcongr
  have hr0 : 0 < r := ha.trans r1
  have hs0 : 0 < s := ha.trans s1
  obtain ⟨d1, d2⟩ := ray_dist i1 T.h01 (θ := θ) (θ' := θ') hr0 hs0 hθ1
  set D := ‖r • dirE i1 θ - s • dirE i1 θ'‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have hD1 : a / (2 * L) ≤ D := by
    refine (pow_le_pow_iff_left₀ (by positivity) hD0 two_ne_zero).1 (le_trans ?_ d2)
    have h1 : (1 / L : ℝ) ^ 2 ≤ (θ - θ') ^ 2 := by rw [← sq_abs (θ - θ')]; exact pow_le_pow_left₀ (by positivity) hθ2 2
    have h2 : a * a ≤ r * s := mul_le_mul r1.le s1.le ha.le hr0.le
    have h3 : (a / (2 * L)) ^ 2 = a * a * (1 / L) ^ 2 / 4 := by field_simp; ring
    rw [h3]
    have h4 := mul_le_mul h2 h1 (sq_nonneg _) (by positivity)
    linarith
  have key : ℓ / 2 * D ≤ ‖x - y‖ := by
    have h1 : (ℓ * r) • dirE i1 θ - (ℓ * s) • dirE i1 θ' = ℓ • (r • dirE i1 θ - s • dirE i1 θ') := by rw [smul_sub, smul_smul, smul_smul]
    have h2 : ‖(ℓ * r) • dirE i1 θ - (ℓ * s) • dirE i1 θ'‖ = ℓ * D := by rw [h1, norm_smul, Real.norm_of_nonneg hℓ.le]
    have h3 : (ℓ * r) • dirE i1 θ - (ℓ * s) • dirE i1 θ' = (x - y) - (x - (ℓ * r) • dirE i1 θ) + (y - (ℓ * s) • dirE i1 θ') := by abel
    have h4 : ℓ * D ≤ ‖x - y‖ + ℓ * (a / (8 * L)) + ℓ * (a / (8 * L)) := by
      rw [← h2, h3]
      exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl n1)) n2)
    have h5 : a / (8 * L) = a / (2 * L) / 4 := by field_simp; ring
    rw [h5] at h4
    nlinarith
  have hD2 : 0 < D := lt_of_lt_of_le (by positivity) hD1
  refine ⟨lt_of_lt_of_le (by positivity) key, le_trans ?_ key⟩
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact Real.sqrt_le_iff.2 ⟨hD0, d1⟩

/-- The normalized functions on the tubes. -/
noncomputable def _root_.GCOT.tubB (ℓ : ℝ) (b : X d → ℝ) (R : Fin L → X d ≃ₗᵢ[ℝ] X d) (i : Fin L) (x : X d) : ℝ := √((ℓ ^ d)⁻¹) * b (sim (R i) ℓ x)

omit T [NeZero d] in
lemma _root_.GCOT.tubB_sq {ℓ : ℝ} (hℓ : 0 < ℓ) (b : X d → ℝ) (R : Fin L → X d ≃ₗᵢ[ℝ] X d) (i : Fin L) (x : X d) :
    ‖tubB ℓ b R i x‖ₑ ^ 2 = ENNReal.ofReal (b (sim (R i) ℓ x) ^ 2) * ENNReal.ofReal ((ℓ ^ d)⁻¹) := by
  unfold tubB
  rw [Flow.enorm_real_sq, mul_pow, Real.sq_sqrt (by positivity), mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]

lemma tubB_ne (i : Fin L) (x : X d) : tubB ℓ b R i x ≠ 0 ↔ b (sim (R i) ℓ x) ≠ 0 := by
  have hℓ := T.hℓ
  have : √((ℓ ^ d)⁻¹) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  exact mul_ne_zero_iff.trans (and_iff_right this)

/-- Integrals over the tubes. -/
lemma lintegral_tub (i : Fin L) {F : X d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (sim (R i) ℓ x) * ‖tubB ℓ b R i x‖ₑ ^ 2 = ∫⁻ u, F u * ENNReal.ofReal (b u ^ 2) := by
  have hbm := T.U.hb.continuous.measurable
  rw [← lintegral_sim (R i) T.hℓ (F := fun u => F u * ENNReal.ofReal (b u ^ 2)) (hF.mul (hbm.pow_const 2).ennreal_ofReal)]
  refine lintegral_congr fun x => ?_
  rw [tubB_sq T.hℓ, mul_assoc]

/-- The kernel for the interaction of two tubes. -/
noncomputable def _root_.GCOT.tubK (ℓ θ r s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2 / ℓ) * pw (1 / 2) θ * (pw (1 / 2) (r - s) * pw (1 / 4) r * pw (1 / 4) s)

lemma coul_le {i j : Fin L} (hij : i ≠ j) {x y : X d} (hx : b (sim (R i) ℓ x) ≠ 0) (hy : b (sim (R j) ℓ y) ≠ 0) :
    coul (x - y) ≤ tubK ℓ ((i : ℝ) / L - (j : ℝ) / L) (sim (R i) ℓ x 0) (sim (R j) ℓ y 0) := by
  have hℓ := T.hℓ
  obtain ⟨h0, h1⟩ := T.sep hij hx hy
  have hr0 := T.ha.trans (T.norm_bounds hx).1
  have hs0 := T.ha.trans (T.norm_bounds hy).1
  set r := sim (R i) ℓ x 0 with hr
  set s := sim (R j) ℓ y 0 with hs
  set θ := (i : ℝ) / L - (j : ℝ) / L with hθ
  have hP : 0 ≤ |r - s| * √(r * s) * |θ| := by positivity
  have e1 : ENNReal.ofReal (ℓ / 2 * √(|r - s| * √(r * s) * |θ|)) = ENNReal.ofReal (ℓ / 2) * ENNReal.ofReal (|r - s| * √(r * s) * |θ|) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_mul (by positivity), Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hP (by norm_num)]
  have e2 : (ENNReal.ofReal (ℓ / 2))⁻¹ = ENNReal.ofReal (2 / ℓ) := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  have e3 : ENNReal.ofReal (|r - s| * √(r * s) * |θ|) ^ (-(1 / 2) : ℝ) = pw (1 / 2) (r - s) * (pw (1 / 4) r * pw (1 / 4) s) * pw (1 / 2) θ := by
    unfold pw
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _), ENNReal.mul_rpow_of_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    congr 2
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.rpow_mul, ENNReal.ofReal_mul hr0.le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, abs_of_pos hr0, abs_of_pos hs0]
    norm_num
  calc coul (x - y) = (ENNReal.ofReal ‖x - y‖)⁻¹ := by unfold coul; rw [ofReal_norm]
    _ ≤ (ENNReal.ofReal (ℓ / 2 * √(|r - s| * √(r * s) * |θ|)))⁻¹ := ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal h1)
    _ = ENNReal.ofReal (2 / ℓ) * ENNReal.ofReal (|r - s| * √(r * s) * |θ|) ^ (-(1 / 2) : ℝ) := by
        rw [e1, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top), e2, ← ENNReal.rpow_neg]
    _ = tubK ℓ θ r s := by rw [e3]; unfold tubK; ring

omit T in
lemma _root_.GCOT.measurable_tubK (ℓ θ : ℝ) : Measurable (Function.uncurry fun r s : ℝ => tubK ℓ θ r s) := by
  have hm2 := measurable_pw (1 / 2)
  have hm4 := measurable_pw (1 / 4)
  unfold tubK
  exact measurable_const.mul (((hm2.comp (measurable_fst.sub measurable_snd)).mul (hm4.comp measurable_fst)).mul (hm4.comp measurable_snd))

omit T in
lemma _root_.GCOT.measurable_tubK_right (ℓ θ r : ℝ) : Measurable (tubK ℓ θ r) := by
  have hm2 := measurable_pw (1 / 2)
  have hm4 := measurable_pw (1 / 4)
  unfold tubK
  have h1 : Measurable fun s : ℝ => pw (1 / 2) (r - s) := hm2.comp (measurable_const.sub measurable_id)
  exact ((h1.mul_const _).mul hm4).const_mul _

/-- The kernel integrated over one tube. -/
noncomputable def _root_.GCOT.tubG (ℓ θ r : ℝ) : ℝ≥0∞ := 4 * ∫⁻ s in Ioo (0 : ℝ) 1, tubK ℓ θ r s * ENNReal.ofReal (s ^ (-1 / 4 : ℝ))

omit T in
lemma _root_.GCOT.measurable_tubG (ℓ θ : ℝ) : Measurable (tubG ℓ θ) := by
  have h1 : Measurable (Function.uncurry fun r s : ℝ => tubK ℓ θ r s * ENNReal.ofReal (s ^ (-1 / 4 : ℝ))) :=
    (measurable_tubK ℓ θ).mul ((measurable_snd.pow_const _).ennreal_ofReal)
  exact (h1.lintegral_prod_right').const_mul 4

omit T in
lemma _root_.GCOT.tubG_eq (ℓ θ : ℝ) {r : ℝ} (hr : 0 < r) : tubG ℓ θ r * ENNReal.ofReal (r ^ (-1 / 4 : ℝ))
    = ENNReal.ofReal (2 / ℓ) * pw (1 / 2) θ * 4 * ∫⁻ s in Ioo (0 : ℝ) 1, pw (1 / 2) (r - s) * pw (1 / 2) r * pw (1 / 2) s := by
  have hm2 := measurable_pw (1 / 2)
  have e4 : ∀ t : ℝ, 0 < t → ENNReal.ofReal (t ^ (-1 / 4 : ℝ)) = pw (1 / 4) t := fun t ht => by rw [pw_of_pos ht]; norm_num
  have e5 : ∀ t : ℝ, pw (1 / 4) t * pw (1 / 4) t = pw (1 / 2) t := fun t => by rw [pw_mul _ _ _ (by norm_num) (by norm_num)]; norm_num
  have hms : Measurable fun s : ℝ => pw (1 / 2) (r - s) * pw (1 / 2) r * pw (1 / 2) s :=
    ((hm2.comp (measurable_const.sub measurable_id)).mul_const _).mul hm2
  have hKs : Measurable fun s : ℝ => tubK ℓ θ r s * ENNReal.ofReal (s ^ (-1 / 4 : ℝ)) :=
    (measurable_tubK_right ℓ θ r).mul (by fun_prop)
  have h1 : (∫⁻ s in Ioo (0 : ℝ) 1, tubK ℓ θ r s * ENNReal.ofReal (s ^ (-1 / 4 : ℝ))) * pw (1 / 4) r
      = ENNReal.ofReal (2 / ℓ) * pw (1 / 2) θ * ∫⁻ s in Ioo (0 : ℝ) 1, pw (1 / 2) (r - s) * pw (1 / 2) r * pw (1 / 2) s := by
    rw [← lintegral_const_mul _ hms, ← lintegral_mul_const _ hKs]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [e4 s hs.1, ← e5 r, ← e5 s]
    unfold tubK; ring
  unfold tubG
  rw [e4 r hr, mul_assoc 4, h1]; ring

omit T in
lemma _root_.GCOT.tubG_int (ℓ θ : ℝ) : 4 * ∫⁻ r in Ioo (0 : ℝ) 1, tubG ℓ θ r * ENNReal.ofReal (r ^ (-1 / 4 : ℝ))
    = ENNReal.ofReal (2 / ℓ) * pw (1 / 2) θ * (16 * mutI) := by
  have hm2 := measurable_pw (1 / 2)
  have h1 : Measurable (Function.uncurry fun r s : ℝ => pw (1 / 2) (r - s) * pw (1 / 2) r * pw (1 / 2) s) :=
    ((hm2.comp (measurable_fst.sub measurable_snd)).mul (hm2.comp measurable_fst)).mul (hm2.comp measurable_snd)
  have hmo : Measurable fun r : ℝ => ∫⁻ s in Ioo (0 : ℝ) 1, pw (1 / 2) (r - s) * pw (1 / 2) r * pw (1 / 2) s := h1.lintegral_prod_right'
  rw [setLIntegral_congr_fun measurableSet_Ioo fun r hr => tubG_eq ℓ θ hr.1, lintegral_const_mul _ hmo]
  unfold mutI; ring

/-- **The interaction of two tubes.** -/
theorem pair_le {i j : Fin L} (hij : i ≠ j) :
    ∫⁻ x, (∫⁻ y, coul (x - y) * ‖tubB ℓ b R j y‖ₑ ^ 2) * ‖tubB ℓ b R i x‖ₑ ^ 2
      ≤ ENNReal.ofReal (2 / ℓ) * pw (1 / 2) ((i : ℝ) / L - (j : ℝ) / L) * (16 * mutI) := by
  set θ := (i : ℝ) / L - (j : ℝ) / L with hθ
  have hKr : ∀ r, Measurable (tubK ℓ θ r) := measurable_tubK_right ℓ θ
  have hGm := measurable_tubG ℓ θ
  have hm0 : Measurable fun u : X d => u 0 := by fun_prop
  have hin : ∀ x, b (sim (R i) ℓ x) ≠ 0 → ∫⁻ y, coul (x - y) * ‖tubB ℓ b R j y‖ₑ ^ 2 ≤ tubG ℓ θ (sim (R i) ℓ x 0) := fun x hx => by
    calc ∫⁻ y, coul (x - y) * ‖tubB ℓ b R j y‖ₑ ^ 2 ≤ ∫⁻ y, tubK ℓ θ (sim (R i) ℓ x 0) (sim (R j) ℓ y 0) * ‖tubB ℓ b R j y‖ₑ ^ 2 := by
          refine lintegral_mono fun y => ?_
          by_cases hy : b (sim (R j) ℓ y) = 0
          · have h0 : tubB ℓ b R j y = 0 := by unfold tubB; rw [hy, mul_zero]
            rw [h0]; simp
          · exact mul_le_mul_left (T.coul_le hij hx hy) _
      _ = ∫⁻ u, tubK ℓ θ (sim (R i) ℓ x 0) (u 0) * ENNReal.ofReal (b u ^ 2) :=
          T.lintegral_tub j (F := fun u => tubK ℓ θ (sim (R i) ℓ x 0) (u 0)) ((hKr _).comp hm0)
      _ ≤ _ := T.U.upper (fun s => tubK ℓ θ (sim (R i) ℓ x 0) s) (hKr _)
  calc _ ≤ ∫⁻ x, tubG ℓ θ (sim (R i) ℓ x 0) * ‖tubB ℓ b R i x‖ₑ ^ 2 := by
        refine lintegral_mono fun x => ?_
        by_cases hx : b (sim (R i) ℓ x) = 0
        · have h0 : tubB ℓ b R i x = 0 := by unfold tubB; rw [hx, mul_zero]
          simp only [h0]; simp
        · exact mul_le_mul_left (hin x hx) _
    _ = ∫⁻ u, tubG ℓ θ (u 0) * ENNReal.ofReal (b u ^ 2) := T.lintegral_tub i (F := fun u => tubG ℓ θ (u 0)) (hGm.comp hm0)
    _ ≤ 4 * ∫⁻ r in Ioo (0 : ℝ) 1, tubG ℓ θ r * ENNReal.ofReal (r ^ (-1 / 4 : ℝ)) := T.U.upper _ hGm
    _ = _ := tubG_int ℓ θ

end Tubes

end GCOT
