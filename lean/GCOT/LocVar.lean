import GCOT.LocScale

/-!
# Localization functions at a variable scale

`Φ(x, z) = a s(x)^{-d/2} (1 - |x-z|/s(x))₊` with `s = ℓ/3`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- The tent function `(1 - ρ/s)₊`. -/
noncomputable def tentR (ρ s : ℝ) : ℝ := max 0 (1 - ρ / s)

lemma tentR_nonneg (ρ s : ℝ) : 0 ≤ tentR ρ s := le_max_left _ _

lemma tentR_le_one {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s) : tentR ρ s ≤ 1 := by
  unfold tentR
  have : 0 ≤ ρ / s := by positivity
  exact max_le zero_le_one (by linarith)

lemma tentR_of_le {ρ s : ℝ} (hs : 0 < s) (h : s ≤ ρ) : tentR ρ s = 0 := by
  unfold tentR
  have : 1 ≤ ρ / s := by rwa [le_div_iff₀ hs, one_mul]
  exact max_eq_left (by linarith)

lemma tentR_sub_le {ρ ρ' s s' : ℝ} (hρ' : 0 ≤ ρ') (hs : 0 < s) (hs' : 0 < s') :
    tentR ρ s - tentR ρ' s' ≤ (|ρ - ρ'| + 2 * |s - s'|) / s := by
  have hR : 0 ≤ (|ρ - ρ'| + 2 * |s - s'|) / s := by positivity
  rcases le_total s ρ with h | h
  · rw [tentR_of_le hs h]
    linarith [tentR_nonneg ρ' s']
  have e1 : tentR ρ s = (s - ρ) / s := by
    unfold tentR
    rw [max_eq_right]
    · field_simp
    · rw [sub_nonneg, div_le_one hs]; exact h
  have a1 := abs_le.1 (le_refl |ρ - ρ'|)
  have a2 := abs_le.1 (le_refl |s - s'|)
  rcases le_total s' ρ' with h' | h'
  · rw [e1, tentR_of_le hs' h', sub_zero]
    gcongr
    linarith [abs_nonneg (s - s')]
  · have e2 : tentR ρ' s' = (s' - ρ') / s' := by
      unfold tentR
      rw [max_eq_right]
      · field_simp
      · rw [sub_nonneg, div_le_one hs']; exact h'
    have h3 : (s' - ρ') / s' * (s' - s) ≤ |s - s'| := by
      have h4 : 0 ≤ (s' - ρ') / s' := div_nonneg (by linarith) hs'.le
      have h5 : (s' - ρ') / s' ≤ 1 := by rw [div_le_one hs']; linarith
      calc _ ≤ (s' - ρ') / s' * |s - s'| := by
            refine mul_le_mul_of_nonneg_left ?_ h4; linarith
        _ ≤ 1 * |s - s'| := by gcongr
        _ = _ := one_mul _
    have e3 : tentR ρ s - tentR ρ' s'
        = ((s - ρ) - (s' - ρ') + (s' - ρ') / s' * (s' - s)) / s := by
      rw [e1, e2]; field_simp; ring
    rw [e3]
    exact div_le_div_of_nonneg_right (by linarith) hs.le

lemma abs_tentR_sub_le {ρ ρ' s s' m : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (hm : 0 < m) (hs : m ≤ s)
    (hs' : m ≤ s') : |tentR ρ s - tentR ρ' s'| ≤ (|ρ - ρ'| + 2 * |s - s'|) / m := by
  have h1 := tentR_sub_le (ρ := ρ) hρ' (hm.trans_le hs) (hm.trans_le hs')
  have h2 := tentR_sub_le (ρ := ρ') hρ (hm.trans_le hs') (hm.trans_le hs)
  rw [abs_sub_comm ρ' ρ, abs_sub_comm s' s] at h2
  have h3 : (|ρ - ρ'| + 2 * |s - s'|) / s ≤ (|ρ - ρ'| + 2 * |s - s'|) / m := by gcongr
  have h4 : (|ρ - ρ'| + 2 * |s - s'|) / s' ≤ (|ρ - ρ'| + 2 * |s - s'|) / m := by gcongr
  rw [abs_le]
  constructor <;> linarith

variable {d : ℕ}

/-- The tent function on `ℝ^d`. -/
noncomputable def tent (v : X d) : ℝ := tentR ‖v‖ 1

lemma lipschitz_tent : LipschitzWith 1 (tent (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun v v' => ?_
  have := abs_tentR_sub_le (norm_nonneg v) (norm_nonneg v') one_pos le_rfl le_rfl
  rw [Real.dist_eq]
  refine this.trans ?_
  simp only [sub_self, abs_zero, mul_zero, add_zero, div_one, NNReal.coe_one, one_mul]
  rw [dist_eq_norm]; exact abs_norm_sub_norm_le v v'

lemma tent_supp {v : X d} (h : 1 ≤ ‖v‖) : tent v = 0 := tentR_of_le one_pos h

/-- `∫ (1-|v|)₊² dv`. -/
noncomputable def tentI (d : ℕ) : ℝ≥0∞ := ∫⁻ v : X d, ENNReal.ofReal (tent v ^ 2)

lemma measurable_tent_sq : Measurable fun v : X d => ENNReal.ofReal (tent v ^ 2) :=
  (lipschitz_tent.continuous.measurable.pow_const 2).ennreal_ofReal

lemma tentI_ne_top : tentI d ≠ ∞ := by
  have h : ∀ v : X d, ENNReal.ofReal (tent v ^ 2) ≤ (Metric.closedBall (0 : X d) 1).indicator 1 v := by
    intro v
    by_cases hv : ‖v‖ ≤ 1
    · rw [Set.indicator_of_mem (by simpa using hv)]
      have h1 := tentR_le_one (norm_nonneg v) one_pos
      have h0 := tentR_nonneg ‖v‖ 1
      rw [Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ h0 h1)
    · rw [tent_supp (not_le.1 hv).le]; simp
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h)
  rw [lintegral_indicator_one measurableSet_closedBall]
  exact measure_closedBall_lt_top.ne

lemma tentI_ne_zero : tentI d ≠ 0 := by
  intro h0
  unfold tentI at h0
  rw [lintegral_eq_zero_iff measurable_tent_sq] at h0
  have h1 : volume (Metric.ball (0 : X d) 1) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0] with v hv hmem
    have h2 : ‖v‖ < 1 := by simpa using hmem
    have h3 : 0 < tent v := by
      unfold tent tentR; rw [div_one]; exact lt_max_of_lt_right (by linarith)
    have : ENNReal.ofReal (tent v ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    exact this hv
  exact (Metric.measure_ball_pos volume (0 : X d) one_pos).ne' h1

/-- The normalization constant of the tent function. -/
noncomputable def tentA (d : ℕ) : ℝ := (√(tentI d).toReal)⁻¹

lemma tentA_sq : ENNReal.ofReal (tentA d ^ 2) * tentI d = 1 := by
  have h : 0 < (tentI d).toReal := ENNReal.toReal_pos tentI_ne_zero tentI_ne_top
  unfold tentA
  rw [inv_pow, Real.sq_sqrt h.le, ENNReal.ofReal_inv_of_pos h, ENNReal.ofReal_toReal tentI_ne_top,
    ENNReal.inv_mul_cancel tentI_ne_zero tentI_ne_top]

lemma dirBall_tent : DirBall fun v : X d => tentA d * tent v := by
  refine ⟨⟨_, (((BL.const (tentA d)).mul ⟨⟨1, lipschitz_tent⟩, 1, fun v => ?_⟩).1).choose_spec⟩,
    fun v hv => by rw [tent_supp hv, mul_zero], ?_⟩
  · exact (abs_of_nonneg (tentR_nonneg ‖v‖ 1)).trans_le (tentR_le_one (norm_nonneg v) one_pos)
  · simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg (tentA d))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact tentA_sq

instance : Nonempty {χ : X d → ℝ // DirBall χ} := ⟨⟨_, dirBall_tent⟩⟩

lemma lam1_ne_top : lam1 d ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (iInf_le _ ⟨_, dirBall_tent⟩)
  obtain ⟨L, hL⟩ := (dirBall_tent (d := d)).lip
  have h0 : ∀ᵐ v : X d, gradSq (fun v : X d => tentA d * tent v) v
      ≤ (Metric.closedBall (0 : X d) 1).indicator (fun _ => ((d : ℝ≥0∞) * (L : ℝ≥0∞) ^ 2)) v := by
    refine Eventually.of_forall fun v => ?_
    unfold gradSq
    by_cases hv : ‖v‖ ≤ 1
    · rw [Set.indicator_of_mem (by simpa using hv)]
      calc _ ≤ ∑ _c : Fin d, (L : ℝ≥0∞) ^ 2 := Finset.sum_le_sum fun c _ => by
            have h1 := norm_lineDeriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := v) (v := coord c) hL
            have h2 : ‖(coord c : X d)‖ = 1 := by simp
            rw [h2, mul_one] at h1
            gcongr
            rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal h1
        _ = _ := by simp
    · rw [Set.indicator_of_notMem (by simpa using hv)]
      refine le_of_eq (Finset.sum_eq_zero fun c _ => ?_)
      have h1 : (fun v : X d => tentA d * tent v) =ᶠ[𝓝 v] fun _ => 0 := by
        have h2 : ∀ᶠ v' in 𝓝 v, 1 < ‖v'‖ :=
          (continuous_norm.tendsto v).eventually (lt_mem_nhds (not_le.1 hv))
        filter_upwards [h2] with v' hv'
        rw [tent_supp hv'.le, mul_zero]
      rw [h1.lineDeriv_eq]
      simp [lineDeriv]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae h0)
  rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
  have := measure_closedBall_lt_top (μ := (volume : Measure (X d))) (x := 0) (r := 1)
  finiteness

/-! ### The variable scale -/

/-- `s(x)^{-1/2}`. -/
noncomputable def gS (s : X d → ℝ) (x : X d) : ℝ := (√(s x))⁻¹

/-- The localization functions at the variable scale `s`. -/
noncomputable def locV (s : X d → ℝ) (x z : X d) : ℝ :=
  tentA d * (gS s x ^ d * tentR ‖x - z‖ (s x))

section var

variable {s : X d → ℝ} {m : ℝ} {L : ℝ≥0}

lemma gS_sq (hs : ∀ x, 0 < s x) (x : X d) : gS s x ^ 2 = (s x)⁻¹ := by
  unfold gS; rw [inv_pow, Real.sq_sqrt (hs x).le]

lemma bl_gS (hm : 0 < m) (hms : ∀ x, m ≤ s x) (hL : LipschitzWith L s) : BL (gS s) := by
  have hsm : 0 < √m := Real.sqrt_pos.2 hm
  have hle : ∀ x, √m ≤ √(s x) := fun x => Real.sqrt_le_sqrt (hms x)
  refine ⟨⟨(L / (2 * √m * m)).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, (√m)⁻¹,
    fun x => ?_⟩
  · have hp := hsm.trans_le (hle x)
    have hq := hsm.trans_le (hle y)
    have h1 := hL.dist_le_mul x y
    rw [Real.dist_eq] at h1 ⊢
    rw [Real.coe_toNNReal _ (by positivity)]
    unfold gS
    have e1 := Real.sq_sqrt (hm.le.trans (hms x))
    have e2 := Real.sq_sqrt (hm.le.trans (hms y))
    set p := √(s x)
    set r := √(s y)
    have e3 : p⁻¹ - r⁻¹ = (r - p) / (p * r) := by field_simp
    have e4 : |r - p| * (2 * √m) ≤ |s x - s y| := by
      calc |r - p| * (2 * √m) ≤ |r - p| * (r + p) := by gcongr; linarith [hle x, hle y]
        _ = |(r - p) * (r + p)| := by rw [abs_mul, abs_of_pos (by linarith : 0 < r + p)]
        _ = |s x - s y| := by
            rw [show (r - p) * (r + p) = -(s x - s y) by linear_combination e2 - e1, abs_neg]
    have e5 : m ≤ p * r := by
      calc m = √m * √m := (Real.mul_self_sqrt hm.le).symm
        _ ≤ p * r := mul_le_mul (hle x) (hle y) hsm.le hp.le
    rw [e3, abs_div, abs_of_pos (mul_pos hp hq), div_le_iff₀ (mul_pos hp hq)]
    have e6 : |r - p| ≤ L * dist x y / (2 * √m) := by
      rw [le_div_iff₀ (by positivity)]; exact e4.trans h1
    calc |r - p| ≤ L * dist x y / (2 * √m) := e6
      _ = L / (2 * √m * m) * dist x y * m := by field_simp
      _ ≤ _ := by gcongr
  · unfold gS
    rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ hsm (hle x)

lemma bl_tentR (hm : 0 < m) (hms : ∀ x, m ≤ s x) (hL : LipschitzWith L s) :
    BL fun p : X d × X d => tentR ‖p.1 - p.2‖ (s p.1) := by
  refine ⟨⟨((2 + 2 * L) / m).toNNReal, LipschitzWith.of_dist_le_mul fun p p' => ?_⟩, 1,
    fun p => ?_⟩
  · rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    refine (abs_tentR_sub_le (norm_nonneg _) (norm_nonneg _) hm (hms p.1) (hms p'.1)).trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hm.le
    have h1 := hL.dist_le_mul p.1 p'.1
    rw [Real.dist_eq] at h1
    have h2 : dist p.1 p'.1 ≤ dist p p' := le_max_left _ _
    have h3 : dist p.2 p'.2 ≤ dist p p' := le_max_right _ _
    have h4 : |‖p.1 - p.2‖ - ‖p'.1 - p'.2‖| ≤ dist p.1 p'.1 + dist p.2 p'.2 := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [dist_eq_norm, dist_eq_norm, show p.1 - p.2 - (p'.1 - p'.2)
        = (p.1 - p'.1) - (p.2 - p'.2) by abel]
      exact norm_sub_le _ _
    have h5 : (L : ℝ) * dist p.1 p'.1 ≤ L * dist p p' := by gcongr
    linarith
  · rw [abs_of_nonneg (tentR_nonneg _ _)]
    exact tentR_le_one (norm_nonneg _) (hm.trans_le (hms _))

lemma bl_locV (hm : 0 < m) (hms : ∀ x, m ≤ s x) (hL : LipschitzWith L s) :
    BL fun p : X d × X d => locV s p.1 p.2 :=
  ((((bl_gS hm hms hL).comp LipschitzWith.prod_fst).pow d).mul (bl_tentR hm hms hL)).const_mul _

lemma locV_ne_zero (hs : ∀ x, 0 < s x) {x z : X d} (h : locV s x z ≠ 0) : dist x z < s x := by
  by_contra hcon
  refine h ?_
  unfold locV
  rw [tentR_of_le (hs x) (by rw [← dist_eq_norm]; exact not_lt.1 hcon), mul_zero, mul_zero]

lemma tentR_rescale (hs : ∀ x, 0 < s x) (x z : X d) :
    tentR ‖x - z‖ (s x) = tent ((s x)⁻¹ • (x - z)) := by
  unfold tent tentR
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (hs x).le, div_one, div_eq_inv_mul]

lemma gS_pow_sq (hs : ∀ x, 0 < s x) (x : X d) : (gS s x ^ d) ^ 2 * s x ^ d = 1 := by
  rw [← pow_mul, mul_comm d 2, pow_mul, gS_sq hs, ← mul_pow, inv_mul_cancel₀ (hs x).ne', one_pow]

lemma norm_locV (hs : ∀ x, 0 < s x) (x : X d) : ∫⁻ z, ENNReal.ofReal (locV s x z ^ 2) = 1 := by
  have e : ∀ z, ENNReal.ofReal (locV s x z ^ 2) = ENNReal.ofReal (tentA d ^ 2 * (gS s x ^ d) ^ 2)
      * ENNReal.ofReal (tent ((s x)⁻¹ • (x - z)) ^ 2) := by
    intro z
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold locV
    rw [tentR_rescale hs]; ring
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_rescale_sub (hs x) x
    measurable_tent_sq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
    gS_pow_sq hs, mul_one]
  exact tentA_sq

/-- The constant for `thm:transfer_fermions` in dimension `d`, for a Lipschitz constant at most `1/16`.
The explicit constant in dimension three is in `PaperLocalizationVariable`. -/
noncomputable def cF (d : ℕ) : ℝ≥0∞ :=
  d * ENNReal.ofReal (9 * (tentA d * (d + 3)) ^ 2) * volume (Metric.closedBall (0 : X d) 1)

lemma cF_ne_top : cF d ≠ ∞ := by
  unfold cF
  have := measure_closedBall_lt_top (μ := (volume : Measure (X d))) (x := 0) (r := 1)
  finiteness

/-- The derivatives of the localization functions. -/
lemma lineDeriv_locV_le (hm : 0 < m) (hms : ∀ x, m ≤ s x)
    (hL : LipschitzWith (1 / 48 : ℝ≥0) s) (c : Fin d) :
    ∀ᵐ x, ∀ᵐ z, |lineDeriv ℝ (fun x => locV s x z) x (coord c)|
      ≤ (Metric.closedBall x (s x)).indicator
        (fun _ => tentA d * (d + 3) * gS s x ^ d * (s x)⁻¹) z := by
  have hs : ∀ x, 0 < s x := fun x => hm.trans_le (hms x)
  have hA : 0 ≤ tentA d := by unfold tentA; positivity
  obtain ⟨LT, hLT⟩ := (bl_tentR hm hms hL).1
  have h1 := hLT.ae_lineDifferentiableAt (μ := (volume : Measure (X d)).prod volume) (coord c, 0)
  filter_upwards [Measure.ae_ae_of_ae_prod h1, hL.ae_lineDifferentiableAt (μ := volume) (coord c)]
    with x hx hsx
  filter_upwards [hx] with z hz
  have hz : LineDifferentiableAt ℝ (fun x => tentR ‖x - z‖ (s x)) x (coord c) := by
    unfold LineDifferentiableAt at hz ⊢
    simpa using hz
  have hvn : ‖(coord c : X d)‖ = 1 := by simp
  have hsp := hs x
  have hgp : 0 < gS s x := by unfold gS; have := Real.sqrt_pos.2 hsp; positivity
  by_cases hzs : z ∈ Metric.closedBall x (s x)
  · rw [Set.indicator_of_mem hzs]
    set s' := lineDeriv ℝ s x (coord c) with hs'
    set T' := lineDeriv ℝ (fun x => tentR ‖x - z‖ (s x)) x (coord c) with hT'
    have ds : HasDerivAt (fun t : ℝ => s (x + t • coord c)) s' 0 := hsx.hasLineDerivAt
    have dT : HasDerivAt (fun t : ℝ => tentR ‖x + t • coord c - z‖ (s (x + t • coord c))) T' 0 :=
      hz.hasLineDerivAt
    have hs'le : |s'| ≤ 1 / 48 := by
      have := norm_lineDeriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) (v := coord c) hL
      rw [hvn, mul_one] at this
      simpa using this
    -- the derivative of the tent function
    have hT'le : |T'| ≤ 3 * (s x)⁻¹ := by
      refine dT.le_of_lip' (by positivity) ?_
      have h2 : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ s x := by
        have : ∀ᶠ t : ℝ in 𝓝 0, |t| < s x := by
          have h3 : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 |(0 : ℝ)|) := continuous_abs.tendsto 0
          rw [abs_zero] at h3
          exact h3.eventually (gt_mem_nhds hsp)
        exact this.mono fun t ht => ht.le
      filter_upwards [h2] with t ht
      have h3 : |s (x + t • coord c) - s x| ≤ 1 / 48 * |t| := by
        have := hL.norm_sub_le (x + t • coord c) x
        rw [add_sub_cancel_left, norm_smul, hvn, mul_one] at this
        simpa using this
      have h4 : s x / 2 ≤ s (x + t • coord c) := by
        have := (abs_le.1 h3).1; linarith
      have h5 := abs_tentR_sub_le (ρ := ‖x + t • coord c - z‖) (ρ' := ‖x - z‖) (norm_nonneg _)
        (norm_nonneg _) (by positivity : 0 < s x / 2) h4
        (by linarith : s x / 2 ≤ s x)
      have h6 : |‖x + t • coord c - z‖ - ‖x - z‖| ≤ |t| := by
        refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
        rw [show x + t • coord c - z - (x - z) = t • coord c by abel, norm_smul, hvn, mul_one]; rfl
      simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs]
      refine h5.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have e : 3 * (s x)⁻¹ * |t| * (s x / 2) = 3 / 2 * |t| := by field_simp
      rw [e]
      linarith [abs_nonneg t]
    -- the derivative of the weight
    have hsq : √(s (x + (0 : ℝ) • coord c)) ≠ 0 := by
      rw [zero_smul, add_zero]; exact (Real.sqrt_pos.2 hsp).ne'
    have dg : HasDerivAt (fun t : ℝ => gS s (x + t • coord c)) (-(s' / 2) * gS s x ^ 3) 0 := by
      have h2 := (ds.sqrt (by simpa using hsp.ne')).fun_inv hsq
      refine h2.congr_deriv ?_
      unfold gS
      have := (Real.sqrt_pos.2 hsp).ne'
      simp only [zero_smul, add_zero]
      field_simp
    have dgp := dg.fun_pow d
    have dΦ := ((dgp.fun_mul dT).const_mul (tentA d))
    simp only [zero_smul, add_zero] at dΦ
    have hder : lineDeriv ℝ (fun x => locV s x z) x (coord c) = _ := HasLineDerivAt.lineDeriv
      (f := fun x => locV s x z) (x := x) (v := coord c) dΦ
    rw [hder]
    have hT1 : |tentR ‖x - z‖ (s x)| ≤ 1 := by
      rw [abs_of_nonneg (tentR_nonneg _ _)]; exact tentR_le_one (norm_nonneg _) hsp
    have hg2 := gS_sq hs x
    have b1 : |(d : ℝ) * gS s x ^ (d - 1) * (-(s' / 2) * gS s x ^ 3)| ≤ d * gS s x ^ d * (s x)⁻¹ := by
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have e : (d : ℝ) * gS s x ^ (d - 1) * (-(s' / 2) * gS s x ^ 3)
            = -(s' / 2) * (d * gS s x ^ d * (s x)⁻¹) := by
          rw [← hg2]
          have : gS s x ^ d = gS s x ^ (d - 1) * gS s x := by
            rw [← pow_succ, Nat.sub_add_cancel hd0]
          rw [this]; ring
        rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ d * gS s x ^ d * (s x)⁻¹)]
        refine mul_le_of_le_one_left (by positivity) ?_
        rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
    rw [abs_mul, abs_of_nonneg hA]
    calc _ ≤ tentA d * (d * gS s x ^ d * (s x)⁻¹ * 1 + gS s x ^ d * (3 * (s x)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hA
          rw [abs_mul _ (tentR _ _), abs_mul (gS s x ^ d)]
          refine add_le_add (mul_le_mul b1 hT1 (abs_nonneg _) (by positivity)) ?_
          rw [abs_of_pos (by positivity : 0 < gS s x ^ d)]
          exact mul_le_mul_of_nonneg_left hT'le (by positivity)
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hzs]
    have h0 : s x < ‖x - z‖ := by
      rw [← dist_eq_norm, dist_comm]; simpa using hzs
    have h2 : (fun x => locV s x z) =ᶠ[𝓝 x] fun _ => 0 := by
      have h3 : ∀ᶠ y in 𝓝 x, s y < ‖y - z‖ :=
        (hL.continuous.tendsto x).eventually_lt
          ((continuous_id.sub continuous_const).norm.tendsto x) h0
      filter_upwards [h3] with y hy
      by_contra hcon
      have := locV_ne_zero hs hcon
      rw [dist_eq_norm] at this
      exact absurd hy (not_lt.2 this.le)
    rw [h2.lineDeriv_eq]
    simp [lineDeriv]

/-- The localization functions at the variable scale `ℓ/3`. -/
theorem locFam_var {ℓ : X d → ℝ} (hℓ : LipschitzWith (1 / 16 : ℝ≥0) ℓ) (hm : 0 < m)
    (hmℓ : ∀ x, m ≤ ℓ x) : LocFam ℓ (cF d) (locV fun x => ℓ x / 3) := by
  set s : X d → ℝ := fun x => ℓ x / 3 with hsd
  have hL : LipschitzWith (1 / 48 : ℝ≥0) s := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := hℓ.dist_le_mul x y
    rw [Real.dist_eq] at this ⊢
    simp only [hsd]
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have e1 : ((1 / 48 : ℝ≥0) : ℝ) = 1 / 48 := by norm_num
    have e2 : ((1 / 16 : ℝ≥0) : ℝ) = 1 / 16 := by norm_num
    rw [e1]; rw [e2] at this; linarith
  have hm3 : 0 < m / 3 := by positivity
  have hms : ∀ x, m / 3 ≤ s x := fun x => by simp only [hsd]; linarith [hmℓ x]
  have hs : ∀ x, 0 < s x := fun x => hm3.trans_le (hms x)
  have hLs : ∀ x y, |s x - s y| ≤ 1 / 48 * dist x y := by
    intro x y
    have := hL.dist_le_mul x y
    rw [Real.dist_eq] at this
    simpa using this
  refine ⟨bl_locV hm3 hms hL, fun x₀ => ⟨s x₀ + 2, fun x z hx hxz => ?_⟩, norm_locV hs,
    fun x y z hx hy => ?_, ?_⟩
  · have h1 := locV_ne_zero hs hxz
    have h2 := (abs_le.1 (hLs x x₀)).2
    calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle _ _ _
      _ ≤ s x₀ + 2 := by rw [dist_comm z x]; linarith
  · have h1 := locV_ne_zero hs hx
    have h2 := locV_ne_zero hs hy
    have h3 := (abs_le.1 (hLs x y)).1
    have h4 : dist x y ≤ dist x z + dist y z := dist_triangle_right _ _ _
    have h5 : ℓ x = 3 * s x := by simp only [hsd]; ring
    have h6 := hs x
    rw [h5]; linarith
  · have hall := ae_all_iff.2 fun c : Fin d => lineDeriv_locV_le hm3 hms hL c
    filter_upwards [hall] with x hx
    have hgp : 0 ≤ gS s x := by unfold gS; positivity
    have h1 : ∀ c : Fin d, ∫⁻ z, ‖lineDeriv ℝ (fun x => locV s x z) x (coord c)‖ₑ ^ 2
        ≤ ENNReal.ofReal (9 * (tentA d * (d + 3)) ^ 2) * volume (Metric.closedBall (0 : X d) 1)
          * ENNReal.ofReal (1 / ℓ x ^ 2) := by
      intro c
      set B := tentA d * (d + 3) * gS s x ^ d * (s x)⁻¹ with hB
      calc _ ≤ ∫⁻ z, (Metric.closedBall x (s x)).indicator (fun _ => ENNReal.ofReal (B ^ 2)) z := by
            refine lintegral_mono_ae ?_
            filter_upwards [hx c] with z hz
            rw [enorm_real_sq]
            by_cases hzs : z ∈ Metric.closedBall x (s x)
            · rw [Set.indicator_of_mem hzs] at hz ⊢
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
            · rw [Set.indicator_of_notMem hzs] at hz ⊢
              rw [abs_nonpos_iff.1 hz]; simp
        _ = ENNReal.ofReal (B ^ 2) * volume (Metric.closedBall x (s x)) := by
            rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
        _ = _ := by
            rw [Measure.addHaar_closedBall' volume x (hs x).le, finrank_euclideanSpace,
              Fintype.card_fin, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), mul_right_comm,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            have e1 := gS_pow_sq hs x
            have e2 : ℓ x = 3 * s x := by simp only [hsd]; ring
            have e3 := (hs x).ne'
            rw [hB, e2]
            calc _ = (tentA d * (d + 3)) ^ 2 * (s x)⁻¹ ^ 2 * ((gS s x ^ d) ^ 2 * s x ^ d) := by ring
              _ = _ := by rw [e1]; field_simp; norm_num
    calc _ ≤ ∑ _c : Fin d, ENNReal.ofReal (9 * (tentA d * (d + 3)) ^ 2)
          * volume (Metric.closedBall (0 : X d) 1) * ENNReal.ofReal (1 / ℓ x ^ 2) :=
          Finset.sum_le_sum fun c _ => h1 c
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          unfold cF; ring

end var

/-! ### The transfer inequality for fermions -/

/-- **One-particle transfer for fermions** (`thm:transfer_fermions`), for a Lipschitz function `ℓ`
with a Lipschitz constant at most `1/16` and `inf ℓ > 0`. -/
theorem transferBound_fermion {q : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) {ℓ : X d → ℝ} {m : ℝ}
    (hℓ : LipschitzWith (1 / 16 : ℝ≥0) ℓ) (hm : 0 < m) (hmℓ : ∀ x, m ≤ ℓ x) :
    Γ.TransferBound ħ w ℓ (cF d) := (locFam_var hℓ hm hmℓ).transferBound hw hwe h

/-- **One-particle transfer for fermions** (`thm:transfer_fermions`), for a constant `ℓ = r`, with
the constant `4 λ₁(B₁)`. -/
theorem transferBound_fermion_const {q : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) {r : ℝ} (hr : 0 < r) :
    Γ.TransferBound ħ w (fun _ => r) (4 * lam1 d) := by
  intro N K u hu he hv
  have key : ∀ χ : {χ : X d → ℝ // DirBall χ}, _ := fun χ =>
    (locFam_const χ.2 hr).transferBound hw hwe h N K u hu he hv
  have hum : ∀ i, Measurable fun x => ENNReal.ofReal (u i x ^ 2 / r ^ 2) := fun i =>
    (((hu i).continuous.measurable.pow_const 2).div_const _).ennreal_ofReal
  have hgm : ∀ i, Measurable (gradSqP (u i)) := fun i => measurable_gradSqP (hu i).continuous
  have hsplit : ∀ b : ℝ≥0∞, ∑ i, ∫⁻ x, gradSqP (u i) x
      + b * ENNReal.ofReal (u i x ^ 2 / r ^ 2) ∂(Γ.jlaw N K)
      = ∑ i, ∫⁻ x, gradSqP (u i) x ∂(Γ.jlaw N K)
        + b * ∑ i, ∫⁻ x, ENNReal.ofReal (u i x ^ 2 / r ^ 2) ∂(Γ.jlaw N K) := by
    intro b
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_add_left (hgm i), lintegral_const_mul _ (hum i)]
  simp only [hsplit] at key ⊢
  set Y := ∑ i, ∫⁻ x, ENNReal.ofReal (u i x ^ 2 / r ^ 2) ∂(Γ.jlaw N K) with hY
  have hYfin : Y ≠ ∞ := by
    refine ENNReal.sum_ne_top.2 fun i _ => ?_
    obtain ⟨M, hM⟩ := (hu i).2
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => ENNReal.ofReal (M ^ 2 / r ^ 2))
      fun x => ENNReal.ofReal_le_ofReal ?_)
    · rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · gcongr ?_ / _
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  have e1 : 4 * lam1 d * Y = ⨅ χ : {χ : X d → ℝ // DirBall χ}, 4 * (∫⁻ v, gradSq χ.1 v) * Y := by
    unfold lam1
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
    rcases eq_or_ne Y 0 with h0 | h0
    · simp [h0]
    · rw [ENNReal.iInf_mul_of_ne h0 hYfin]
  rw [e1, ENNReal.add_iInf, ENNReal.mul_iInf' (by simp) (fun _ => inferInstance), ENNReal.add_iInf]
  exact le_iInf key

end GCOT
