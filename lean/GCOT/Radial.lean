import GCOT.DiagBound

/-!
# The radial weight

For a non-decreasing function `g ≥ 0` we use the regularization `E(t) = ∫_1^2 g(tu) du`, which
satisfies `g(t) ≤ E(t) ≤ g(2t)` and `0 ≤ E(T) - E(t) ≤ 2 (T-t) g(2T)/T`. The weight is
`η(x) = E(|x|)`, frozen for `|x| ≤ R₀` and for `|x| ≥ L`. (The paper regularizes `g²` instead of `g`.)
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### The regularization -/

/-- `E(t) = ∫_1^2 g(tu) du`. -/
noncomputable def regE (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (1 : ℝ)..2, g (t * u)

section reg

variable {g : ℝ → ℝ} (hg : Monotone g) (hg0 : ∀ t, 0 ≤ g t)
include hg

lemma regE_int {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => g (t * u)) volume (1 : ℝ) 2 :=
  Monotone.intervalIntegrable fun _ _ h => hg (mul_le_mul_of_nonneg_left h ht)

lemma regE_mono {t T : ℝ} (ht : 0 ≤ t) (h : t ≤ T) : regE g t ≤ regE g T := by
  refine intervalIntegral.integral_mono_on (by norm_num) (regE_int hg ht)
    (regE_int hg (ht.trans h)) fun u hu => hg ?_
  exact mul_le_mul_of_nonneg_right h (by linarith [hu.1])

lemma le_regE {t : ℝ} (ht : 0 ≤ t) : g t ≤ regE g t := by
  have h1 : ∫ _u in (1 : ℝ)..2, g t = g t := by
    rw [intervalIntegral.integral_const]; norm_num
  rw [← h1]
  refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
    (regE_int hg ht) fun u hu => hg ?_
  nlinarith [hu.1]

lemma regE_le {t : ℝ} (ht : 0 ≤ t) : regE g t ≤ g (2 * t) := by
  have h1 : ∫ _u in (1 : ℝ)..2, g (2 * t) = g (2 * t) := by
    rw [intervalIntegral.integral_const]; norm_num
  rw [← h1]
  refine intervalIntegral.integral_mono_on (by norm_num) (regE_int hg ht)
    intervalIntegrable_const fun u hu => hg ?_
  nlinarith [hu.2]

include hg0

lemma regE_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ regE g t := (hg0 t).trans (le_regE hg ht)

lemma regE_sub_le {t T : ℝ} (ht : 0 < t) (h : t ≤ T) :
    regE g T - regE g t ≤ 2 * (T - t) * g (2 * T) / T := by
  have hT : 0 < T := ht.trans_le h
  have e : ∀ a : ℝ, 0 < a → regE g a = a⁻¹ * ∫ x in a..(2 * a), g x := by
    intro a ha
    unfold regE
    rw [intervalIntegral.integral_comp_mul_left g ha.ne', mul_one, smul_eq_mul, mul_comm a 2]
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
  have h0 : 0 ≤ ∫ x in t..(2 * t), g x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => hg0 x
  have h1 : T⁻¹ * ∫ x in t..(2 * t), g x ≤ regE g t := by
    rw [e t ht]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ ht h) h0
  have h2 : (∫ x in T..(2 * T), g x) - ∫ x in t..(2 * t), g x
      = (∫ x in (2 * t)..(2 * T), g x) - ∫ x in t..T, g x := by
    have a1 := intervalIntegral.integral_add_adjacent_intervals (hi t T) (hi T (2 * T))
    have a2 := intervalIntegral.integral_add_adjacent_intervals (hi t (2 * t)) (hi (2 * t) (2 * T))
    linarith
  have h3 : 0 ≤ ∫ x in t..T, g x := intervalIntegral.integral_nonneg h fun x _ => hg0 x
  have h4 : ∫ x in (2 * t)..(2 * T), g x ≤ 2 * (T - t) * g (2 * T) := by
    calc _ ≤ ∫ _x in (2 * t)..(2 * T), g (2 * T) :=
          intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const
            fun x hx => hg hx.2
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc regE g T - regE g t
      ≤ T⁻¹ * (∫ x in T..(2 * T), g x) - T⁻¹ * (∫ x in t..(2 * t), g x) := by rw [← e T hT]; linarith
    _ = T⁻¹ * ((∫ x in T..(2 * T), g x) - ∫ x in t..(2 * t), g x) := by ring
    _ ≤ T⁻¹ * (2 * (T - t) * g (2 * T)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT.le); linarith
    _ = _ := by ring

end reg

/-! ### The weight -/

/-- `max(R₀, min(t, L))`. -/
noncomputable def clamp (R₀ L t : ℝ) : ℝ := max R₀ (min t L)

/-- The radial weight `η_L`. -/
noncomputable def etaL {d : ℕ} (g : ℝ → ℝ) (R₀ L : ℝ) (x : X d) : ℝ := regE g (clamp R₀ L ‖x‖)

section eta

variable {d : ℕ} {g : ℝ → ℝ} {R₀ L : ℝ}

lemma clamp_ge (t : ℝ) : R₀ ≤ clamp R₀ L t := le_max_left _ _

lemma clamp_le (hL : R₀ ≤ L) (t : ℝ) : clamp R₀ L t ≤ L := max_le hL (min_le_right _ _)

lemma clamp_mono {t T : ℝ} (h : t ≤ T) : clamp R₀ L t ≤ clamp R₀ L T :=
  max_le_max le_rfl (min_le_min h le_rfl)

/-- The relative increments of `clamp` are at most those of `t`. -/
lemma clamp_sub_div_le (hR : 0 < R₀) {t T : ℝ} (ht : 0 ≤ t) (h : t ≤ T) (hT : R₀ < T) :
    (clamp R₀ L T - clamp R₀ L t) / clamp R₀ L T ≤ (T - t) / T := by
  have hT0 : 0 < T := hR.trans hT
  have h1 : 0 < clamp R₀ L T := hR.trans_le (clamp_ge T)
  rw [div_le_div_iff₀ h1 hT0]
  have h2 : t * clamp R₀ L T ≤ T * clamp R₀ L t := by
    unfold clamp
    rcases le_total T L with a | a
    · rw [min_eq_left a, min_eq_left (h.trans a), max_eq_right hT.le]
      have := le_max_right R₀ t
      nlinarith
    · rw [min_eq_right a]
      rcases le_total t L with b | b
      · rw [min_eq_left b]
        rcases le_total R₀ L with c | c
        · rw [max_eq_right c]
          have h3 := le_max_right R₀ t
          have h4 := hR.le.trans c
          nlinarith
        · rw [max_eq_left c, max_eq_left (b.trans c)]; nlinarith
      · rw [min_eq_right b]; nlinarith [le_max_left R₀ L]
  nlinarith

variable (hg : Monotone g) (hg0 : ∀ t, 0 ≤ g t) (hR : 0 < R₀)
include hg hg0 hR

lemma etaL_nonneg (x : X d) : 0 ≤ etaL g R₀ L x :=
  regE_nonneg hg hg0 (hR.le.trans (clamp_ge _))

lemma etaL_le (x : X d) : etaL g R₀ L x ≤ g (2 * clamp R₀ L ‖x‖) :=
  regE_le hg (hR.le.trans (clamp_ge _))

lemma le_etaL (x : X d) : g (clamp R₀ L ‖x‖) ≤ etaL g R₀ L x :=
  le_regE hg (hR.le.trans (clamp_ge _))

lemma etaL_mono {x y : X d} (h : ‖x‖ ≤ ‖y‖) : etaL g R₀ L x ≤ etaL g R₀ L y :=
  regE_mono hg (hR.le.trans (clamp_ge _)) (clamp_mono h)

/-- The increments of the weight, seen from the point which is the farthest from the origin. -/
lemma etaL_sub_le {x y : X d} (hx : R₀ < ‖x‖) (h : ‖y‖ ≤ ‖x‖) :
    etaL g R₀ L x - etaL g R₀ L y ≤ 2 * g (2 * clamp R₀ L ‖x‖) / ‖x‖ * (‖x‖ - ‖y‖) := by
  have h1 := regE_sub_le hg hg0 (hR.trans_le (clamp_ge (L := L) ‖y‖)) (clamp_mono h)
  have h2 := clamp_sub_div_le (L := L) hR (norm_nonneg y) h hx
  have h3 := hg0 (2 * clamp R₀ L ‖x‖)
  calc _ ≤ _ := h1
    _ = 2 * g (2 * clamp R₀ L ‖x‖) * ((clamp R₀ L ‖x‖ - clamp R₀ L ‖y‖) / clamp R₀ L ‖x‖) := by ring
    _ ≤ 2 * g (2 * clamp R₀ L ‖x‖) * ((‖x‖ - ‖y‖) / ‖x‖) := by gcongr
    _ = _ := by ring

lemma bl_etaL (hL : R₀ ≤ L) : BL (etaL (d := d) g R₀ L) := by
  have hgL := hg0 (2 * L)
  have main : ∀ x y : X d, ‖y‖ ≤ ‖x‖ →
      |etaL g R₀ L x - etaL g R₀ L y| ≤ 2 * g (2 * L) / R₀ * dist x y := by
    intro x y h
    rw [abs_of_nonneg (sub_nonneg.2 (etaL_mono hg hg0 hR h))]
    have h4 : ‖x‖ - ‖y‖ ≤ dist x y := by rw [dist_eq_norm]; exact norm_sub_norm_le x y
    rcases le_or_gt ‖x‖ R₀ with hx | hx
    · have e : ∀ z : X d, ‖z‖ ≤ R₀ → etaL g R₀ L z = regE g R₀ := fun z hz => by
        unfold etaL clamp; rw [max_eq_left ((min_le_left _ _).trans hz)]
      rw [e x hx, e y (h.trans hx), sub_self]; positivity
    · refine (etaL_sub_le hg hg0 hR hx h).trans ?_
      have h5 : g (2 * clamp R₀ L ‖x‖) ≤ g (2 * L) := hg (by linarith [clamp_le hL ‖x‖])
      have h6 := hg0 (2 * clamp R₀ L ‖x‖)
      have h7 : 0 ≤ ‖x‖ - ‖y‖ := sub_nonneg.2 h
      gcongr
  refine ⟨⟨(2 * g (2 * L) / R₀).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, g (2 * L),
    fun x => ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    rcases le_total ‖y‖ ‖x‖ with h | h
    · exact main x y h
    · rw [abs_sub_comm, dist_comm]; exact main y x h
  · rw [abs_of_nonneg (etaL_nonneg hg hg0 hR x)]
    exact (etaL_le hg hg0 hR x).trans (hg (by linarith [clamp_le hL ‖x‖]))

/-- The gradient of the weight. -/
lemma gradSq_etaL_le {x : X d} (hd : DifferentiableAt ℝ (etaL g R₀ L) x) :
    gradSq (etaL g R₀ L) x
      ≤ ENNReal.ofReal (if R₀ < ‖x‖ then (2 * g (2 * clamp R₀ L ‖x‖) / ‖x‖) ^ 2 else 0) := by
  set Λ : ℝ := if R₀ < ‖x‖ then 2 * g (2 * clamp R₀ L ‖x‖) / ‖x‖ else 0 with hΛ
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛ]; split_ifs
    · have := hg0 (2 * clamp R₀ L ‖x‖); positivity
    · exact le_rfl
  have e0 : (if R₀ < ‖x‖ then (2 * g (2 * clamp R₀ L ‖x‖) / ‖x‖) ^ 2 else 0) = Λ ^ 2 := by
    rw [hΛ]; split_ifs <;> simp
  rw [e0]
  have hdn : DifferentiableAt ℝ (fun y => -etaL g R₀ L y) x := hd.neg
  have key := sum_sq_lineDeriv_le hdn (fun c : Fin d => (coord c : X d)) (Λ := Λ) fun r t ht => by
    set v : X d := ∑ c, r c • coord c with hv
    have hn : ‖v‖ = √(∑ c, r c ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      rw [hv, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single e]
      · simp
      · intro b _ hb; simp [hb.symm]
      · simp
    rw [← hn]
    have h0 : 0 ≤ t * (Λ * ‖v‖) := by positivity
    have e1 : -etaL g R₀ L (x + t • v) - -etaL g R₀ L x
        = etaL g R₀ L x - etaL g R₀ L (x + t • v) := by ring
    rw [e1]
    rcases le_total ‖x‖ ‖x + t • v‖ with h | h
    · linarith [etaL_mono (L := L) hg hg0 hR h]
    · by_cases hx : R₀ < ‖x‖
      · have hΛe : Λ = 2 * g (2 * clamp R₀ L ‖x‖) / ‖x‖ := by rw [hΛ, ite_eq_left hx]
        refine (etaL_sub_le hg hg0 hR hx h).trans ?_
        rw [← hΛe]
        have h1 : ‖x‖ - ‖x + t • v‖ ≤ t * ‖v‖ := by
          have := norm_sub_norm_le x (x + t • v)
          rwa [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le] at this
        calc _ ≤ Λ * (t * ‖v‖) := by gcongr
          _ = _ := by ring
      · have e2 : etaL g R₀ L x = regE g R₀ := by
          unfold etaL clamp; rw [max_eq_left ((min_le_left _ _).trans (not_lt.1 hx))]
        have e3 : regE g R₀ ≤ etaL g R₀ L (x + t • v) := regE_mono hg hR.le (clamp_ge _)
        linarith
  have h2 : gradSq (etaL g R₀ L) x
      = ENNReal.ofReal (∑ c : Fin d, (lineDeriv ℝ (fun y => -etaL g R₀ L y) x (coord c)) ^ 2) := by
    unfold gradSq
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h3 : lineDeriv ℝ (fun y => -etaL g R₀ L y) x (coord c)
        = -lineDeriv ℝ (etaL g R₀ L) x (coord c) := by
      unfold lineDeriv; rw [deriv.fun_neg]
    rw [h3, neg_sq, Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]
  rw [h2]
  exact ENNReal.ofReal_le_ofReal key

end eta

end GCOT
