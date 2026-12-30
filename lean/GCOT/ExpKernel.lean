import GCOT.CoulombPos

/-!
# The kernel `e^{-t|z|}`

It is a superposition of Gaussian functions, hence of positive type, also for point charges
(`config_pos`, `expK_superposition`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### The subordination formula -/

lemma lintegral_exp_neg_sq : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-u ^ 2)) = ENNReal.ofReal √Real.pi := by
  have h := integral_gaussian 1
  have hi := integrable_exp_neg_mul_sq (b := 1) one_pos
  simp only [neg_mul, one_mul, div_one] at h hi
  rw [← h, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)]

lemma lintegral_exp_neg_sq_Ioi :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u ^ 2)) = ENNReal.ofReal (√Real.pi / 2) := by
  have h := integral_gaussian_Ioi 1
  have hi := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi 0)
  simp only [neg_mul, one_mul, div_one] at h hi
  rw [← h, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)]

/-- The substitution of Cauchy and Schlömilch. -/
lemma lintegral_cauchy_schlomilch {b : ℝ} (hb : 0 < b) :
    ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(w - b / w) ^ 2)) = ENNReal.ofReal (√Real.pi / 2) := by
  set G : ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (Real.exp (-(w - b / w) ^ 2)) with hG
  set I := ∫⁻ w in Ioi (0 : ℝ), G w with hI
  -- the substitution `w ↦ w - b/w`
  have h1 : ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (1 + b / w ^ 2) * G w = ENNReal.ofReal √Real.pi := by
    have himg : (fun w : ℝ => w - b / w) '' Ioi 0 = univ := by
      refine eq_univ_of_forall fun u => ?_
      have hs : 0 ≤ u ^ 2 + 4 * b := by positivity
      have h2 : |u| < √(u ^ 2 + 4 * b) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      have h3 : 0 < u + √(u ^ 2 + 4 * b) := by linarith [neg_abs_le u]
      refine ⟨(u + √(u ^ 2 + 4 * b)) / 2, div_pos h3 two_pos, ?_⟩
      have h4 := Real.sq_sqrt hs
      field_simp
      nlinarith
    have hinj : InjOn (fun w : ℝ => w - b / w) (Ioi 0) := by
      intro v hv w hw h
      have hv' : 0 < v := hv
      have hw' : 0 < w := hw
      have h' : v - b / v = w - b / w := h
      have h2 : (v - w) * (1 + b / (v * w)) = 0 := by
        have : (v - w) * (1 + b / (v * w)) = (v - b / v) - (w - b / w) := by field_simp; ring
        rw [this, h', sub_self]
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · have : 0 < 1 + b / (v * w) := by positivity
        linarith
    have hd : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun w : ℝ => w - b / w) (1 + b / w ^ 2) (Ioi 0) w := by
      intro w hw
      have hw' : w ≠ 0 := ne_of_gt hw
      have := ((hasDerivAt_id w).sub ((hasDerivAt_inv hw').const_mul b)).hasDerivWithinAt (s := Ioi 0)
      refine (this.congr_deriv ?_).congr (fun x _ => ?_) ?_
      · ring
      · simp [div_eq_mul_inv]
      · simp [div_eq_mul_inv]
    have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj
      (fun u => ENNReal.ofReal (Real.exp (-u ^ 2)))
    rw [himg, Measure.restrict_univ, lintegral_exp_neg_sq] at h
    rw [h]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw' : (0 : ℝ) < w := hw
    show _ = ENNReal.ofReal |1 + b / w ^ 2| * _
    rw [abs_of_pos (by positivity)]
  -- the substitution `w ↦ b/w`
  have h2 : ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (b / w ^ 2) * G w = I := by
    have himg : (fun w : ℝ => b / w) '' Ioi 0 = Ioi 0 := by
      ext u
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact div_pos hb hw
      · intro hu
        have hu' : (0 : ℝ) < u := hu
        exact ⟨b / u, div_pos hb hu', by show b / (b / u) = u; field_simp⟩
    have hinj : InjOn (fun w : ℝ => b / w) (Ioi 0) := by
      intro v hv w hw h
      have hv' : 0 < v := hv
      have hw' : 0 < w := hw
      have h' : b / v = b / w := h
      rw [div_eq_div_iff hv'.ne' hw'.ne'] at h'
      exact (mul_left_cancel₀ hb.ne' h').symm
    have hd : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun w : ℝ => b / w) (-(b / w ^ 2)) (Ioi 0) w := by
      intro w hw
      have hw' : w ≠ 0 := ne_of_gt hw
      have := ((hasDerivAt_inv hw').const_mul b).hasDerivWithinAt (s := Ioi 0)
      refine (this.congr_deriv ?_).congr (fun x _ => ?_) ?_
      · ring
      · simp [div_eq_mul_inv]
      · simp [div_eq_mul_inv]
    have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj G
    rw [himg, ← hI] at h
    rw [h]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw' : (0 : ℝ) < w := hw
    show _ = ENNReal.ofReal |-(b / w ^ 2)| * G (b / w)
    rw [abs_neg, abs_of_pos (by positivity)]
    congr 1
    simp only [hG]
    congr 3
    have : b / (b / w) = w := by field_simp
    rw [this]; ring
  have hGm : Measurable G := by simp only [hG]; fun_prop
  have h3 : I + I = ENNReal.ofReal √Real.pi := by
    rw [← h1]
    nth_rewrite 2 [← h2]
    rw [hI, ← lintegral_add_left hGm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw' : (0 : ℝ) < w := hw
    show G w + _ * G w = _
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
  have h4 : ENNReal.ofReal (√Real.pi / 2) + ENNReal.ofReal (√Real.pi / 2) = ENNReal.ofReal √Real.pi := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  rw [← h4, ← two_mul, ← two_mul] at h3
  exact (ENNReal.mul_right_inj (by simp) (by simp)).1 h3

/-- The weight of the subordination formula. -/
noncomputable def subW (w : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2 / √Real.pi * Real.exp (-w ^ 2))

lemma measurable_subW : Measurable subW := by unfold subW; fun_prop

/-- **Subordination**: `e^{-c}` is a superposition of the functions `e^{-c²/(4w²)}`. -/
lemma exp_subordination {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ w in Ioi (0 : ℝ), subW w * ENNReal.ofReal (Real.exp (-(c ^ 2 / (4 * w ^ 2))))
      = ENNReal.ofReal (Real.exp (-c)) := by
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have key : ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(w - (c / 2) / w) ^ 2))
      = ENNReal.ofReal (√Real.pi / 2) := by
    rcases hc.eq_or_lt with rfl | hc'
    · simp only [zero_div, sub_zero]; exact lintegral_exp_neg_sq_Ioi
    · exact lintegral_cauchy_schlomilch (by positivity)
  have e : ∀ w ∈ Ioi (0 : ℝ), subW w * ENNReal.ofReal (Real.exp (-(c ^ 2 / (4 * w ^ 2))))
      = ENNReal.ofReal (2 / √Real.pi * Real.exp (-c))
        * ENNReal.ofReal (Real.exp (-(w - (c / 2) / w) ^ 2)) := by
    intro w hw
    have hw' : (0 : ℝ) < w := hw
    unfold subW
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 3
    field_simp
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, key,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-! ### Superpositions of Gaussian functions -/

variable {d : ℕ}

/-- The Gaussian function `e^{-2a|x-u|²}`. -/
noncomputable def gau (a : ℝ) (u x : X d) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(2 * a * ‖x - u‖ ^ 2)))

/-- The integral of `e^{-4a|v|²}`. -/
noncomputable def gauC (d : ℕ) (a : ℝ) : ℝ≥0∞ := ∫⁻ v : X d, gau (2 * a) 0 v

lemma gauC_ne_zero (a : ℝ) : gauC d a ≠ 0 := by
  unfold gauC
  have hm : Measurable fun v : X d => gau (2 * a) 0 v := by unfold gau; fun_prop
  rw [Ne, lintegral_eq_zero_iff hm]
  intro h
  have h1 : ∀ᵐ v : X d, False := by
    filter_upwards [h] with v hv
    have : gau (2 * a) 0 v ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    exact this hv
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h1
  exact NeZero.ne (volume : Measure (X d)) h1

lemma gauC_ne_top {a : ℝ} (ha : 0 < a) : gauC d a ≠ ∞ := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := X d) (b := 4 * a) (by positivity)
  have hi : Integrable fun v : X d => Real.exp (-(4 * a) * ‖v‖ ^ 2) := by
    by_contra h0
    rw [integral_undef h0] at h
    have : 0 < (Real.pi / (4 * a)) ^ (Module.finrank ℝ (X d) / 2 : ℝ) := by
      have := Real.pi_pos; positivity
    linarith
  have e : gauC d a = ∫⁻ v : X d, ENNReal.ofReal (Real.exp (-(4 * a) * ‖v‖ ^ 2)) := by
    unfold gauC gau
    refine lintegral_congr fun v => ?_
    congr 2; rw [sub_zero]; ring
  rw [e]
  exact hi.lintegral_lt_top.ne

lemma lintegral_gau_mul (a : ℝ) (x y : X d) :
    ∫⁻ u, gau a u x * gau a u y = gauC d a * ENNReal.ofReal (Real.exp (-(a * ‖x - y‖ ^ 2))) := by
  have e : ∀ u : X d, gau a u x * gau a u y
      = (fun v => gau (2 * a) 0 v * ENNReal.ofReal (Real.exp (-(a * ‖x - y‖ ^ 2))))
        (u + -((2 : ℝ)⁻¹ • (x + y))) := by
    intro u
    unfold gau
    show _ = ENNReal.ofReal _ * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    have h := parallelogram_law_with_norm ℝ (x - u) (y - u)
    have h1 : x - u + (y - u) = (-2 : ℝ) • (u + -((2 : ℝ)⁻¹ • (x + y)) - 0) := by module
    have h2 : x - u - (y - u) = x - y := by abel
    rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_neg, abs_two] at h
    linear_combination a * h
  have hm : Measurable fun v : X d =>
      gau (2 * a) 0 v * ENNReal.ofReal (Real.exp (-(a * ‖x - y‖ ^ 2))) := by
    unfold gau; fun_prop
  simp_rw [e]
  rw [lintegral_add_right_eq_self (fun v : X d =>
      gau (2 * a) 0 v * ENNReal.ofReal (Real.exp (-(a * ‖x - y‖ ^ 2)))),
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  rfl

/-- The kernel `e^{-t|z|}`. -/
noncomputable def expK (t : ℝ) (z : X d) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(t * ‖z‖)))

/-- The inverse width of the Gaussian functions in the decomposition of `e^{-t|z|}`. -/
noncomputable def subA (t w : ℝ) : ℝ := t ^ 2 / (4 * w ^ 2)

/-- The measure in the decomposition of `e^{-t|z|}`. -/
noncomputable def subM (d : ℕ) (t : ℝ) : Measure (ℝ × X d) :=
  (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
    fun w => subW w * (gauC d (subA t w))⁻¹).prod volume

instance (t : ℝ) : SFinite (subM d t) := by unfold subM; infer_instance

lemma measurable_gau (t : ℝ) :
    Measurable fun p : (ℝ × X d) × X d => gau (subA t p.1.1) p.1.2 p.2 := by
  unfold gau subA; fun_prop

lemma measurable_gauC (t : ℝ) : Measurable fun w : ℝ => gauC d (subA t w) := by
  unfold gauC
  have : Measurable fun p : ℝ × X d => gau (2 * subA t p.1) 0 p.2 := by unfold gau subA; fun_prop
  exact this.lintegral_prod_right'

theorem expK_superposition {t : ℝ} (ht : 0 < t) (x y : X d) :
    expK t (x - y) = ∫⁻ p, gau (subA t p.1) p.2 x * gau (subA t p.1) p.2 y ∂(subM d t) := by
  have hm : Measurable fun p : ℝ × X d => gau (subA t p.1) p.2 x * gau (subA t p.1) p.2 y := by
    unfold gau subA; fun_prop
  have hden : Measurable fun w : ℝ => subW w * (gauC d (subA t w))⁻¹ :=
    measurable_subW.mul (measurable_gauC t).inv
  unfold subM
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_gau_mul]
  have hm2 : Measurable fun w : ℝ => gauC d (subA t w)
      * ENNReal.ofReal (Real.exp (-(subA t w * ‖x - y‖ ^ 2))) :=
    (measurable_gauC t).mul (by unfold subA; fun_prop)
  rw [lintegral_withDensity_eq_lintegral_mul _ hden hm2]
  unfold expK
  rw [← exp_subordination (by positivity : 0 ≤ t * ‖x - y‖)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
  have hw' : (0 : ℝ) < w := hw
  have hA : 0 < subA t w := by unfold subA; positivity
  show _ = subW w * (gauC d (subA t w))⁻¹ * (gauC d (subA t w) * _)
  rw [mul_assoc, ← mul_assoc _ (gauC d (subA t w)), ENNReal.inv_mul_cancel (gauC_ne_zero _)
    (gauC_ne_top hA), one_mul]
  congr 4
  unfold subA
  field_simp

/-! ### Positivity for point charges -/

/-- Positivity for two systems of point charges, with the diagonal terms. -/
theorem config_pos {T : Type*} [MeasurableSpace T] (κ : Measure T) {φ : T → X d → ℝ≥0∞}
    (hφ : ∀ x, Measurable fun t => φ t x) {K : X d → X d → ℝ≥0∞}
    (h : ∀ x y, K x y = ∫⁻ t, φ t x * φ t y ∂κ) {n m : ℕ} (x : Fin n → X d) (y : Fin m → X d) :
    2 * ∑ i, ∑ j, K (x i) (y j) ≤ ∑ i, ∑ j, K (x i) (x j) + ∑ i, ∑ j, K (y i) (y j) := by
  have key : ∀ {n m : ℕ} (x : Fin n → X d) (y : Fin m → X d), ∑ i, ∑ j, K (x i) (y j)
      = ∫⁻ t, (∑ i, φ t (x i)) * ∑ j, φ t (y j) ∂κ := by
    intro n m x y
    simp_rw [h, Finset.sum_mul_sum]
    rw [lintegral_finsetSum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ => (hφ (x i)).fun_mul (hφ (y j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_finsetSum _ fun j _ => (hφ (x i)).fun_mul (hφ (y j))]
  have hm : ∀ {n : ℕ} (x : Fin n → X d), Measurable fun t => ∑ i, φ t (x i) := fun x =>
    Finset.measurable_fun_sum _ fun i _ => hφ (x i)
  rw [key, key, key, ← lintegral_const_mul' _ _ (by simp), ← lintegral_add_left ((hm x).fun_mul (hm x))]
  exact lintegral_mono fun t => ENNReal.two_mul_mul_le _ _

lemma expK_config_pos {t : ℝ} (ht : 0 < t) {n m : ℕ} (x : Fin n → X d) (y : Fin m → X d) :
    2 * ∑ i, ∑ j, expK t (x i - y j)
      ≤ ∑ i, ∑ j, expK t (x i - x j) + ∑ i, ∑ j, expK t (y i - y j) :=
  config_pos (subM d t) (φ := fun p x => gau (subA t p.1) p.2 x)
    (fun x => by unfold gau subA; fun_prop) (K := fun x y => expK t (x - y))
    (expK_superposition ht) x y

/-! ### The integral of `e^{-t|z|}` in `ℝ³` -/

lemma lintegral_expK {t : ℝ} (ht : 0 < t) :
    ∫⁻ z : X 3, expK t z = ENNReal.ofReal (8 * Real.pi / t ^ 3) := by
  have h1 := integral_fun_norm_addHaar (volume : Measure (X 3)) (fun r : ℝ => Real.exp (-(t * r)))
  have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := t) (by norm_num) ht
  have e1 : ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (X 3) - 1) • Real.exp (-(t * r))
      = ∫ r in Ioi (0 : ℝ), r ^ ((3 : ℝ) - 1) * Real.exp (-(t * r)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : (0 : ℝ) < r := hr
    have e : (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) := by norm_num
    show r ^ (Module.finrank ℝ (X 3) - 1) • Real.exp (-(t * r)) = r ^ ((3 : ℝ) - 1) * _
    rw [e, Real.rpow_natCast, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  have hG : Real.Gamma 3 = 2 := by
    have h := Real.Gamma_nat_eq_factorial 2
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, h]
    norm_num [Nat.factorial]
  have hv : (volume : Measure (X 3)).real (ball 0 1) = 4 * Real.pi / 3 := by
    have hpi := Real.pi_pos
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [e1, h2, hG, hv, finrank_euclideanSpace, Fintype.card_fin] at h1
  have h3 : ∫ z : X 3, Real.exp (-(t * ‖z‖)) = 8 * Real.pi / t ^ 3 := by
    rw [h1]
    have e : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [show ((1 / t : ℝ) ^ (3 : ℝ)) = (1 / t) ^ 3 by rw [e, Real.rpow_natCast]]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have hi : Integrable fun z : X 3 => Real.exp (-(t * ‖z‖)) := by
    by_contra h0
    rw [integral_undef h0] at h3
    have := Real.pi_pos
    have : 0 < 8 * Real.pi / t ^ 3 := by positivity
    linarith
  unfold expK
  rw [← h3, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)]

end GCOT
