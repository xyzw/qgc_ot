import GCOT.CothKernel

/-!
# The decomposition of the averaged kernel

`Φ_s(z) = 1/2 + ∫ e^{-t(α)|z|} dκ(α)` in `ℝ³` (`coul_mul_avgK`), and the estimate on
`∫ f(t(α)) dκ(α)` for a decreasing function `f` (`lintegral_uegM_le`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- The measure `2u du` on `(0,1] × ℕ`. -/
noncomputable def uegM : Measure (ℝ × ℕ) :=
  (((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity fun u => ENNReal.ofReal (2 * u)).prod
    Measure.count

instance : SFinite uegM := by unfold uegM; infer_instance

/-- The inverse length `t(u,j) = 2(j+1)u/s`. -/
noncomputable def uegT (s : ℝ) (α : ℝ × ℕ) : ℝ := (α.2 + 1) * (2 * (α.1 / s))

lemma measurable_uegT (s : ℝ) : Measurable (uegT s) := by unfold uegT; fun_prop

lemma lintegral_uegM {F : ℝ × ℕ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ α, F α ∂uegM = ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * u) * ∑' j, F (u, j) := by
  unfold uegM
  rw [lintegral_prod _ hF.aemeasurable]
  simp_rw [lintegral_count]
  have hm : Measurable fun u : ℝ => ∑' j, F (u, j) :=
    Measurable.tsum fun j => hF.comp measurable_prodMk_right
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
  rfl

lemma ae_uegM {p : ℝ → Prop} {s : ℝ} (hs : 0 < s) (h : ∀ t, 0 < t → p t) :
    ∀ᵐ α ∂uegM, p (uegT s α) := by
  have h1 : ∀ᵐ α ∂uegM, 0 < α.1 := by
    unfold uegM
    refine Measure.quasiMeasurePreserving_fst.ae (p := fun u : ℝ => 0 < u) ?_
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hu.1
  filter_upwards [h1] with α hα
  refine h _ ?_
  unfold uegT; positivity

/-- The kernel `H_s = Φ_s - 1/2`. -/
noncomputable def uegH (s : ℝ) (z : X 3) : ℝ≥0∞ := ∫⁻ α, expK (uegT s α) z ∂uegM

lemma measurable_expK_uegT (s : ℝ) :
    Measurable fun p : (ℝ × ℕ) × X 3 => expK (uegT s p.1) p.2 := by
  unfold expK
  have := measurable_uegT s
  fun_prop

lemma measurable_expK_left (s : ℝ) (z : X 3) : Measurable fun α : ℝ × ℕ => expK (uegT s α) z := by
  unfold expK
  exact (((measurable_uegT s).mul_const ‖z‖).neg.exp).ennreal_ofReal

lemma measurable_uegH (s : ℝ) : Measurable (uegH s) := by
  unfold uegH
  exact (measurable_expK_uegT s).lintegral_prod_left'

lemma lintegral_Ioc_id : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal u = 2⁻¹ := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le zero_le_one, integral_id,
      show ((1 : ℝ) ^ 2 - 0 ^ 2) / 2 = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · exact (continuous_id.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hu.1.le

lemma coul_mul_ofReal {z : X 3} (hz : z ≠ 0) : coul z * ENNReal.ofReal ‖z‖ = 1 := by
  unfold coul
  rw [ofReal_norm, ENNReal.inv_mul_cancel (by simpa using hz) (by simp)]

lemma phiE_series {s : ℝ} (hs : 0 < s) {z : X 3} (hn : 0 < ‖z‖) {u : ℝ} (hu0 : 0 < u) :
    ENNReal.ofReal s * phiE (u * ‖z‖ / s) = ENNReal.ofReal ‖z‖ * (ENNReal.ofReal u
        + ENNReal.ofReal (2 * u) * ∑' j : ℕ, expK (uegT s (u, j)) z) := by
  have hp : 0 < u * ‖z‖ / s := by positivity
  have e2 : ENNReal.ofReal (2 * u) = ENNReal.ofReal u * 2 := by
    rw [mul_comm, ENNReal.ofReal_mul hu0.le, ENNReal.ofReal_ofNat]
  have e3 : ENNReal.ofReal s * ENNReal.ofReal (u * ‖z‖ / s)
      = ENNReal.ofReal ‖z‖ * ENNReal.ofReal u := by
    rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul hn.le]
    congr 1; field_simp
  have e4 : ∀ j : ℕ, expK (uegT s (u, j)) z
      = ENNReal.ofReal (Real.exp (-((j + 1) * (2 * (u * ‖z‖ / s))))) := by
    intro j
    unfold expK uegT
    congr 2
    ring
  rw [phiE_eq hp.ne', abs_of_pos hp, ← mul_assoc, e3, e2, tsum_congr e4, mul_assoc]
  congr 1
  rw [mul_add, mul_one, mul_assoc]

/-- `Φ_s = 1/2 + H_s`. -/
theorem coul_mul_avgK {s : ℝ} (hs : 0 < s) {z : X 3} (hz : z ≠ 0) :
    coul z * avgK s z = 2⁻¹ + uegH s z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hF : Measurable fun α : ℝ × ℕ => expK (uegT s α) z := measurable_expK_left s z
  have hH : uegH s z
      = ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * u) * ∑' j : ℕ, expK (uegT s (u, j)) z :=
    lintegral_uegM hF
  have h1 : avgK s z = ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal ‖z‖ * (ENNReal.ofReal u
        + ENNReal.ofReal (2 * u) * ∑' j : ℕ, expK (uegT s (u, j)) z) :=
    setLIntegral_congr_fun measurableSet_Ioc fun u hu => phiE_series hs hn hu.1
  have e : avgK s z = ENNReal.ofReal ‖z‖ * (2⁻¹ + uegH s z) := by
    rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left ENNReal.measurable_ofReal, lintegral_Ioc_id, hH]
  rw [e, ← mul_assoc, coul_mul_ofReal hz, one_mul]

lemma uegH_le {s : ℝ} (hs : 0 < s) {z : X 3} (hz : z ≠ 0) :
    uegH s z ≤ ENNReal.ofReal s * coul z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : avgK s z ≤ ENNReal.ofReal ‖z‖ * 2⁻¹ + ENNReal.ofReal s := by
    unfold avgK
    have h2 : ∀ u ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal s * phiE (u * ‖z‖ / s)
        ≤ ENNReal.ofReal ‖z‖ * ENNReal.ofReal u + ENNReal.ofReal s := by
      intro u hu
      have hu0 : 0 < u := hu.1
      refine (mul_le_mul_right (phiE_le _) _).trans (le_of_eq ?_)
      rw [abs_of_pos (by positivity), mul_add, mul_one, ← ENNReal.ofReal_mul hs.le,
        ← ENNReal.ofReal_mul hn.le]
      congr 2; field_simp
    refine (setLIntegral_mono' measurableSet_Ioc h2).trans (le_of_eq ?_)
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
      lintegral_Ioc_id]
  have hc := coul_mul_ofReal hz
  have h3 : 2⁻¹ + uegH s z ≤ 2⁻¹ + ENNReal.ofReal s * coul z := by
    rw [← coul_mul_avgK hs hz]
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    rw [mul_add, ← mul_assoc, hc, one_mul, mul_comm (coul z) (ENNReal.ofReal s)]
  exact (ENNReal.add_le_add_iff_left (by simp)).1 h3

/-- A Riemann sum of a decreasing function is smaller than its integral. -/
lemma riemann_sum_le {f : ℝ → ℝ≥0∞} (hf : AntitoneOn f (Ioi 0)) {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal h * ∑' j : ℕ, f ((j + 1) * h) ≤ ∫⁻ t in Ioi (0 : ℝ), f t := by
  rw [← ENNReal.tsum_mul_left]
  have h1 : ∀ j : ℕ, ENNReal.ofReal h * f ((j + 1) * h)
      ≤ ∫⁻ t in Ioc ((j : ℝ) * h) ((j + 1) * h), f t := by
    intro j
    have e : ENNReal.ofReal h * f ((j + 1) * h)
        = ∫⁻ _ in Ioc ((j : ℝ) * h) ((j + 1) * h), f ((j + 1) * h) := by
      rw [setLIntegral_const, Real.volume_Ioc, mul_comm]
      congr 2; ring
    rw [e]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    have h0 : (0 : ℝ) < t := lt_of_le_of_lt (by positivity) ht.1
    exact hf h0 (lt_of_lt_of_le h0 ht.2) ht.2
  refine (tsum_le_tsum h1).trans ?_
  have hmono : Monotone fun j : ℕ => (j : ℝ) * h := fun a b hab => by
    have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    show (a : ℝ) * h ≤ b * h
    gcongr
  have hdisj := hmono.pairwise_disjoint_on_Ioc_succ
  have e2 : ∀ j : ℕ, Ioc ((j : ℝ) * h) ((j + 1) * h)
      = Ioc ((fun j : ℕ => (j : ℝ) * h) j) ((fun j : ℕ => (j : ℝ) * h) (Order.succ j)) := by
    intro j
    show _ = Ioc ((j : ℝ) * h) (((Order.succ j : ℕ) : ℝ) * h)
    rw [Nat.succ_eq_succ, Nat.cast_succ]
  simp_rw [e2]
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj]
  refine lintegral_mono_set (iUnion_subset fun j t ht => ?_)
  exact lt_of_le_of_lt (by positivity) ht.1

lemma lintegral_uegM_le {f : ℝ → ℝ≥0∞} (hfm : Measurable f) (hf : AntitoneOn f (Ioi 0)) {s : ℝ}
    (hs : 0 < s) : ∫⁻ α, f (uegT s α) ∂uegM ≤ ENNReal.ofReal s * ∫⁻ t in Ioi (0 : ℝ), f t := by
  rw [lintegral_uegM (F := fun α => f (uegT s α)) (hfm.comp (measurable_uegT s))]
  have h1 : ∀ u ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * u) * ∑' j : ℕ, f (uegT s (u, j))
      ≤ ENNReal.ofReal s * ∫⁻ t in Ioi (0 : ℝ), f t := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have h2 := riemann_sum_le hf (h := 2 * (u / s)) (by positivity)
    have e : ENNReal.ofReal (2 * u) = ENNReal.ofReal s * ENNReal.ofReal (2 * (u / s)) := by
      rw [← ENNReal.ofReal_mul hs.le]; congr 1; field_simp
    rw [e, mul_assoc]
    exact mul_le_mul_right h2 _
  refine (setLIntegral_mono' measurableSet_Ioc h1).trans (le_of_eq ?_)
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- The function `min(1, B/t³)`. -/
noncomputable def uegF (B t : ℝ) : ℝ≥0∞ := min 1 (ENNReal.ofReal (B / t ^ 3))

lemma measurable_uegF (B : ℝ) : Measurable (uegF B) := by unfold uegF; fun_prop

lemma antitoneOn_uegF {B : ℝ} (hB : 0 ≤ B) : AntitoneOn (uegF B) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  unfold uegF
  refine min_le_min le_rfl (ENNReal.ofReal_le_ofReal ?_)
  gcongr

/-- `∫₀^∞ min(1, B/t³) dt ≤ 3/2 B^{1/3}`, where `B = R³`. -/
lemma lintegral_uegF {R : ℝ} (hR : 0 < R) :
    ∫⁻ t in Ioi (0 : ℝ), uegF (R ^ 3) t ≤ ENNReal.ofReal (3 / 2 * R) := by
  have hU : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hR.le).symm
  rw [hU]
  refine (lintegral_union_le _ _ _).trans ?_
  have h1 : ∫⁻ t in Ioc (0 : ℝ) R, uegF (R ^ 3) t ≤ ENNReal.ofReal R := by
    calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) R, (1 : ℝ≥0∞) := lintegral_mono fun t => min_le_left _ _
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul]
  have h2 : ∫⁻ t in Ioi R, uegF (R ^ 3) t ≤ ENNReal.ofReal (R / 2) := by
    have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hR
    have hv := integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hR
    have e : ∀ t ∈ Ioi R, uegF (R ^ 3) t ≤ ENNReal.ofReal (R ^ 3) * ENNReal.ofReal (t ^ (-3 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := hR.trans ht
      refine (min_le_right _ _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg ht0.le, div_eq_mul_inv]
      congr 3
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine (setLIntegral_mono' measurableSet_Ioi e).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal hi,
      hv, ← ENNReal.ofReal_mul (by positivity)]
    · congr 1
      norm_num
      field_simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (hR.trans ht).le _
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hR.le (by positivity)]
  congr 1; ring

end GCOT
