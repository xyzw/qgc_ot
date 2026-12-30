import GCOT.PosType
import GCOT.Hardy
import GCOT.Sphere

/-!
# The Coulomb potential is of positive type

We use the decomposition of Fefferman and de la Llave: up to a constant `1/|x-y|` is equal to
`∫₀^∞ |B_r(x) ∩ B_r(y)| r^{-d-2} dr`, which is a superposition of the products
`1_{B_r(z)}(x) 1_{B_r(z)}(y)`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Pointwise

set_option linter.unusedSectionVars false

namespace GCOT

variable {d : ℕ}

lemma ENNReal.two_mul_mul_le (a b : ℝ≥0∞) : 2 * (a * b) ≤ a * a + b * b := by
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]

/-- A superposition of products is of positive type. -/
theorem posType_of_superposition {T : Type*} [MeasurableSpace T] (κ : Measure T) [SFinite κ]
    {φ : T → X d → ℝ≥0∞} (hφ : Measurable fun p : T × X d => φ p.1 p.2) {w : X d → ℝ≥0∞}
    (h : ∀ x, ∀ᵐ y, w (x - y) = ∫⁻ t, φ t x * φ t y ∂κ) : PosType w := by
  have key : ∀ g h : X d → ℝ≥0∞, Measurable g → Measurable h →
      mutD w g h = ∫⁻ t, (∫⁻ x, φ t x * g x) * (∫⁻ y, φ t y * h y) ∂κ := by
    intro g h' hg hh
    have m1 : ∀ x, Measurable fun t => φ t x := fun x => hφ.comp measurable_prodMk_right
    have m2 : ∀ t, Measurable fun x => φ t x := fun t => hφ.comp measurable_prodMk_left
    have e1 : ∀ x, ∫⁻ y, w (x - y) * (g x * h' y)
        = ∫⁻ t, (φ t x * g x) * (∫⁻ y, φ t y * h' y) ∂κ := by
      intro x
      have hj : Measurable fun p : X d × T => (φ p.2 x * g x) * (φ p.2 p.1 * h' p.1) := by
        have a1 : Measurable fun p : X d × T => φ p.2 x := (m1 x).comp measurable_snd
        have a2 : Measurable fun p : X d × T => φ p.2 p.1 :=
          hφ.comp (measurable_snd.prodMk measurable_fst)
        exact (a1.mul_const _).mul (a2.mul (hh.comp measurable_fst))
      calc _ = ∫⁻ y, ∫⁻ t, (φ t x * g x) * (φ t y * h' y) ∂κ := by
            refine lintegral_congr_ae ?_
            filter_upwards [h x] with y hy
            have m3 : Measurable fun t => φ t x * φ t y := (m1 x).mul (m1 y)
            rw [hy, ← lintegral_mul_const _ m3]
            exact lintegral_congr fun t => by ring
        _ = ∫⁻ t, (∫⁻ y, (φ t x * g x) * (φ t y * h' y)) ∂κ :=
            lintegral_lintegral_swap hj.aemeasurable
        _ = _ := lintegral_congr fun t => by
            have m3 : Measurable fun y => φ t y * h' y := (m2 t).mul hh
            rw [lintegral_const_mul _ m3]
    unfold mutD
    simp_rw [e1]
    have hI : Measurable fun t => ∫⁻ y, φ t y * h' y := by
      have : Measurable fun p : T × X d => φ p.1 p.2 * h' p.2 := hφ.mul (hh.comp measurable_snd)
      exact this.lintegral_prod_right'
    have hj : Measurable fun p : X d × T => (φ p.2 p.1 * g p.1) * ∫⁻ y, φ p.2 y * h' y := by
      have a2 : Measurable fun p : X d × T => φ p.2 p.1 :=
        hφ.comp (measurable_snd.prodMk measurable_fst)
      exact (a2.mul (hg.comp measurable_fst)).mul (hI.comp measurable_snd)
    rw [lintegral_lintegral_swap hj.aemeasurable]
    refine lintegral_congr fun t => ?_
    have m3 : Measurable fun x => φ t x * g x := (m2 t).mul hg
    rw [lintegral_mul_const _ m3]
  intro g h' hg hh
  have hA : ∀ g : X d → ℝ≥0∞, Measurable g → Measurable fun t => ∫⁻ x, φ t x * g x := by
    intro g hg
    have : Measurable fun p : T × X d => φ p.1 p.2 * g p.2 := hφ.mul (hg.comp measurable_snd)
    exact this.lintegral_prod_right'
  have hm : Measurable fun t => (∫⁻ x, φ t x * g x) * ∫⁻ x, φ t x * g x := (hA g hg).mul (hA g hg)
  rw [key g h' hg hh, key g g hg hg, key h' h' hh hh, ← lintegral_const_mul' _ _ (by simp),
    ← lintegral_add_left hm]
  exact lintegral_mono fun t => ENNReal.two_mul_mul_le _ _

/-! ### The Fefferman-de la Llave decomposition -/

/-- The volume of the intersection of two balls of radius `r`. -/
noncomputable def lens (u : X d) (r : ℝ) : ℝ≥0∞ := volume (ball (0 : X d) r ∩ ball u r)

/-- The weight `r^{-d-2}`. -/
noncomputable def wgt (d : ℕ) (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (r ^ (d + 2))⁻¹

/-- The function `∫₀^∞ |B_r(0) ∩ B_r(u)| r^{-d-2} dr`. -/
noncomputable def lensI (u : X d) : ℝ≥0∞ := ∫⁻ r in Ioi 0, wgt d r * lens u r

lemma lens_isometry (U : X d ≃ₗᵢ[ℝ] X d) (u : X d) (r : ℝ) : lens (U u) r = lens u r := by
  unfold lens
  have h1 : U ⁻¹' (ball 0 r ∩ ball (U u) r) = ball 0 r ∩ ball u r := by
    ext x; simp [dist_eq_norm]
  rw [← h1]
  exact (U.measurePreserving.measure_preimage
    (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet).symm

lemma lens_smul {l : ℝ} (hl : 0 < l) (u : X d) (r : ℝ) :
    lens (l • u) (l * r) = ENNReal.ofReal (l ^ d) * lens u r := by
  unfold lens
  have h1 : ball (0 : X d) (l * r) ∩ ball (l • u) (l * r) = l • (ball 0 r ∩ ball u r) := by
    rw [Set.smul_set_inter₀ hl.ne', smul_ball hl.ne', smul_ball hl.ne', smul_zero, Real.norm_eq_abs,
      abs_of_pos hl]
  rw [h1, Measure.addHaar_smul, finrank_euclideanSpace, Fintype.card_fin,
    abs_of_pos (by positivity)]

lemma lensI_isometry (U : X d ≃ₗᵢ[ℝ] X d) (u : X d) : lensI (U u) = lensI u := by
  unfold lensI; simp_rw [lens_isometry]

lemma measurable_wgt : Measurable (wgt d) := by unfold wgt; fun_prop

lemma measurable_lens (u : X d) : Measurable (lens u) := by
  have hmono : Monotone (lens u) := fun r s h =>
    measure_mono (inter_subset_inter (ball_subset_ball h) (ball_subset_ball h))
  exact hmono.measurable

lemma lensI_smul {l : ℝ} (hl : 0 < l) (u : X d) :
    lensI (l • u) = ENNReal.ofReal l⁻¹ * lensI u := by
  unfold lensI
  have hF : Measurable ((Ioi (0 : ℝ)).indicator fun r => wgt d r * lens (l • u) r) :=
    (measurable_wgt.mul (measurable_lens _)).indicator measurableSet_Ioi
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have h2 := Real.map_volume_mul_left hl.ne'
  have h3 : ∫⁻ r, (Ioi (0 : ℝ)).indicator (fun r => wgt d r * lens (l • u) r) (l * r)
      = ENNReal.ofReal l⁻¹ * ∫⁻ r, (Ioi (0 : ℝ)).indicator (fun r => wgt d r * lens (l • u) r) r := by
    rw [← lintegral_map hF (measurable_const_mul l), h2, lintegral_smul_measure, smul_eq_mul,
      abs_of_pos (inv_pos.2 hl)]
  have h4 : ∀ r, (Ioi (0 : ℝ)).indicator (fun r => wgt d r * lens (l • u) r) (l * r)
      = ENNReal.ofReal (l⁻¹ ^ 2) * (Ioi (0 : ℝ)).indicator (fun r => wgt d r * lens u r) r := by
    intro r
    by_cases hr : 0 < r
    · have hr' : 0 < l * r := mul_pos hl hr
      rw [indicator_of_mem (by exact hr'), indicator_of_mem (by exact hr), lens_smul hl]
      unfold wgt
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
      ring
    · have hr' : ¬ 0 < l * r := by
        rw [mul_pos_iff_of_pos_left hl]; exact hr
      rw [indicator_of_notMem (by exact hr'), indicator_of_notMem (by exact hr), mul_zero]
  simp_rw [h4] at h3
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h3
  set I := ∫⁻ r, (Ioi (0 : ℝ)).indicator (fun r => wgt d r * lens u r) r
  set I' := ∫⁻ r, (Ioi (0 : ℝ)).indicator (fun r => wgt d r * lens (l • u) r) r
  have h5 : ENNReal.ofReal l * ENNReal.ofReal l⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hl.le, mul_inv_cancel₀ hl.ne', ENNReal.ofReal_one]
  calc I' = (ENNReal.ofReal l * ENNReal.ofReal l⁻¹) * I' := by rw [h5, one_mul]
    _ = ENNReal.ofReal l * (ENNReal.ofReal l⁻¹ * I') := by rw [mul_assoc]
    _ = ENNReal.ofReal l * (ENNReal.ofReal (l⁻¹ ^ 2) * I) := by rw [h3]
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hl.le]; congr 2; field_simp

variable [NeZero d]

/-- A unit vector. -/
noncomputable def e0 (d : ℕ) [NeZero d] : X d := EuclideanSpace.single (0 : Fin d) (1 : ℝ)

lemma norm_e0 : ‖e0 d‖ = 1 := by simp [e0]

lemma lensI_eq {u : X d} (hu : u ≠ 0) : lensI u = lensI (e0 d) * coul u := by
  have h1 : lensI u = lensI (‖u‖ • e0 d) := by
    have h : ‖u‖ = ‖‖u‖ • e0 d‖ := by rw [norm_smul, norm_e0]; simp
    have := lensI_isometry (Submodule.reflection (ℝ ∙ (u - ‖u‖ • e0 d))ᗮ) u
    rw [Submodule.reflection_sub h] at this
    exact this.symm
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  rw [h1, lensI_smul hn, mul_comm]
  congr 1
  unfold coul
  rw [ENNReal.ofReal_inv_of_pos hn, ofReal_norm]

lemma lensI_e0_ne_top : lensI (e0 d) ≠ ∞ := by
  have h1 : ∀ r : ℝ, r ∈ Ioi (0 : ℝ) → wgt d r * lens (e0 d) r
      ≤ (Ioi (1 / 2 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ (-2 : ℝ))
        * volume (ball (0 : X d) 1)) r := by
    intro r hr
    have hr' : 0 < r := hr
    by_cases h : 1 / 2 < r
    · rw [indicator_of_mem (by exact h)]
      have h2 : lens (e0 d) r ≤ ENNReal.ofReal (r ^ d) * volume (ball (0 : X d) 1) := by
        refine (measure_mono inter_subset_left).trans (le_of_eq ?_)
        rw [Measure.addHaar_ball _ _ hr'.le, finrank_euclideanSpace, Fintype.card_fin]
      refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
      unfold wgt
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [Real.rpow_neg hr'.le, pow_add, Real.rpow_two]; field_simp
    · have h2 : lens (e0 d) r = 0 := by
        unfold lens
        have : ball (0 : X d) r ∩ ball (e0 d) r = ∅ := by
          refine Set.disjoint_iff_inter_eq_empty.1 (ball_disjoint_ball ?_)
          rw [dist_zero_left, norm_e0]; linarith
        rw [this, measure_empty]
      rw [h2, mul_zero]; exact bot_le
  have h2 : lensI (e0 d) ≤ ∫⁻ r in Ioi (1 / 2 : ℝ), ENNReal.ofReal (r ^ (-2 : ℝ))
      * volume (ball (0 : X d) 1) := by
    unfold lensI
    refine (setLIntegral_mono' measurableSet_Ioi h1).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    exact lintegral_indicator measurableSet_Ioi _
  refine ne_top_of_le_ne_top ?_ h2
  rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne]
  refine ENNReal.mul_ne_top ?_ measure_ball_lt_top.ne
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1 / 2)
  exact hi.lintegral_lt_top.ne

lemma lensI_e0_ne_zero : lensI (e0 d) ≠ 0 := by
  intro h0
  unfold lensI at h0
  have hm : Measurable fun r => wgt d r * lens (e0 d) r := measurable_wgt.mul (measurable_lens _)
  rw [setLIntegral_eq_zero_iff measurableSet_Ioi hm] at h0
  have h1 : ∀ r : ℝ, 1 < r → wgt d r * lens (e0 d) r ≠ 0 := by
    intro r hr
    have hr0 : 0 < r := by linarith
    refine mul_ne_zero ?_ ?_
    · unfold wgt
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    · refine (IsOpen.measure_pos (μ := (volume : Measure (X d))) (isOpen_ball.inter isOpen_ball)
        ⟨0, ?_, ?_⟩).ne'
      · exact mem_ball_self hr0
      · rw [mem_ball, dist_zero_left, norm_e0]; exact hr
  have h2 : ∀ᵐ r : ℝ, ¬ (1 < r) := by
    filter_upwards [h0] with r hr h
    exact h1 r h (hr (by show (0 : ℝ) < r; linarith))
  have h3 : volume (Ioi (1 : ℝ)) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    exact h2
  simp at h3

/-- The indicator function of the ball `B_r(z)`, `t = (r, z)`. -/
noncomputable def ballI (t : ℝ × X d) (x : X d) : ℝ≥0∞ := (ball t.2 t.1).indicator (fun _ => 1) x

lemma measurable_ballI : Measurable fun p : (ℝ × X d) × X d => ballI p.1 p.2 := by
  have hS : MeasurableSet {p : (ℝ × X d) × X d | dist p.2 p.1.2 < p.1.1} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have : (fun p : (ℝ × X d) × X d => ballI p.1 p.2)
      = {p : (ℝ × X d) × X d | dist p.2 p.1.2 < p.1.1}.indicator fun _ => 1 := by
    classical
    ext1 p; unfold ballI; rw [indicator_apply, indicator_apply]; rfl
  rw [this]
  exact measurable_const.indicator hS

lemma measurable_ballI_left (x : X d) : Measurable fun t : ℝ × X d => ballI t x := by
  have h0 : Measurable fun t : ℝ × X d => (t, x) := by fun_prop
  have h : Measurable ((fun p : (ℝ × X d) × X d => ballI p.1 p.2) ∘ fun t : ℝ × X d => (t, x)) :=
    Measurable.comp (measurable_ballI (d := d)) h0
  exact h

lemma lintegral_ballI (x y : X d) (r : ℝ) :
    ∫⁻ z, ballI (r, z) x * ballI (r, z) y = lens (x - y) r := by
  have h2 : ∀ z, ballI (r, z) x * ballI (r, z) y
      = ((fun z => z + -y) ⁻¹' (ball (0 : X d) r ∩ ball (x - y) r)).indicator (fun _ => 1) z := by
    intro z
    classical
    simp only [ballI, indicator_apply, mem_ball, mem_preimage, mem_inter_iff, dist_eq_norm, sub_zero]
    have e1 : ‖z + -y‖ = ‖y - z‖ := by rw [← norm_neg]; congr 1; abel
    have e2 : ‖z + -y - (x - y)‖ = ‖x - z‖ := by rw [← norm_neg]; congr 1; abel
    rw [e1, e2]
    by_cases h3 : ‖x - z‖ < r <;> by_cases h4 : ‖y - z‖ < r <;> simp [h3, h4]
  simp_rw [h2]
  have hms : MeasurableSet (ball (0 : X d) r ∩ ball (x - y) r) :=
    measurableSet_ball.inter measurableSet_ball
  rw [lintegral_indicator ((measurable_add_const (-y)) hms)]
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
  exact measure_preimage_add_right volume (-y) _

/-- The measure `r^{-d-2} dr dz` on the set of balls. -/
noncomputable def ballM (d : ℕ) : Measure (ℝ × X d) :=
  (((volume : Measure ℝ).restrict (Ioi 0)).withDensity (wgt d)).prod volume

instance : SFinite (ballM d) := by unfold ballM; infer_instance

lemma lintegral_ballM (x y : X d) :
    ∫⁻ t, ballI t x * ballI t y ∂(ballM d) = lensI (x - y) := by
  have hprod : Measurable fun t : ℝ × X d => ballI t x * ballI t y :=
    (measurable_ballI_left x).fun_mul (measurable_ballI_left y)
  have h1 : ∀ (μ : Measure ℝ) [SFinite μ], ∫⁻ t, ballI t x * ballI t y
      ∂(μ.prod (volume : Measure (X d))) = ∫⁻ r, lens (x - y) r ∂μ := by
    intro μ _
    have h2 := lintegral_prod (μ := μ) (ν := (volume : Measure (X d))) _ hprod.aemeasurable
    simp_rw [lintegral_ballI] at h2
    exact h2
  unfold ballM
  rw [h1]
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_wgt (measurable_lens _)]
  rfl

/-- **The Coulomb potential is of positive type.** -/
theorem posType_coul : PosType (coul (d := d)) := by
  refine posType_of_superposition (d := d) (φ := ballI) ((lensI (e0 d))⁻¹ • ballM d)
    (measurable_ballI (d := d))
    fun x => ?_
  have hne : ∀ᵐ y : X d, y ≠ x := by
    have : Nonempty (Fin d) := ⟨0⟩
    exact compl_mem_ae_iff.2 (measure_singleton x)
  filter_upwards [hne] with y hy
  have hu : x - y ≠ 0 := sub_ne_zero.2 hy.symm
  have h1 : ∫⁻ t, ballI t x * ballI t y ∂((lensI (e0 d))⁻¹ • ballM d)
      = (lensI (e0 d))⁻¹ * lensI (x - y) := by
    rw [lintegral_smul_measure, lintegral_ballM]; rfl
  have h2 : (lensI (e0 d))⁻¹ * (lensI (e0 d) * coul (x - y)) = coul (x - y) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel lensI_e0_ne_zero lensI_e0_ne_top, one_mul]
  exact h2.symm.trans ((congrArg (fun a => (lensI (e0 d))⁻¹ * a) (lensI_eq hu).symm).trans h1.symm)

end GCOT
