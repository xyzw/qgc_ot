import GCOT.Sphere

/-!
# A coordinate of a uniform point on the unit sphere of `ℝ³` is uniform

This is the theorem of Archimedes, in the form `lintegral_sph_three`: the average of
`F |⟨ν, z⟩|` over the directions `ν ∈ S²` is `∫₀¹ F(u|z|) du`. In particular `c₃ = 1/2`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Pointwise

set_option linter.unusedSectionVars false

namespace GCOT

/-- The point of `ℝ³` with first coordinate `t` and the two others given by `y`. -/
noncomputable def vec3 (p : ℝ × X 2) : X 3 :=
  WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    (p.1, WithLp.ofLp p.2))

lemma measurePreserving_vec3 : MeasurePreserving vec3 := by
  have h1 : MeasurePreserving (fun p : ℝ × X 2 => (p.1, WithLp.ofLp p.2))
      ((volume : Measure ℝ).prod (volume : Measure (X 2)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  exact (PiLp.volume_preserving_toLp (Fin 3)).comp (h2.comp h1)

lemma vec3_zero (p : ℝ × X 2) : vec3 p 0 = p.1 := by
  simp [vec3, MeasurableEquiv.piFinSuccAbove]

lemma norm_vec3 (p : ℝ × X 2) : ‖vec3 p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [vec3, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- The part of the unit ball which is close to the plane `x₀ = 0`. -/
def cone3 (a : ℝ) : Set (X 3) := {x | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ |x 0| ≤ a * ‖x‖}

lemma measurableSet_cone3 (a : ℝ) : MeasurableSet (cone3 a) := by
  unfold cone3
  have h1 : MeasurableSet {x : X 3 | 0 < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have h2 : MeasurableSet {x : X 3 | ‖x‖ < 1} := measurableSet_lt measurable_norm measurable_const
  have h3 : MeasurableSet {x : X 3 | |x 0| ≤ a * ‖x‖} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

lemma volume_slice {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {t : ℝ} (ht : t ≠ 0) :
    volume {y : X 2 | vec3 (t, y) ∈ cone3 a}
      = ENNReal.ofReal (Real.pi * (1 - t ^ 2 / a ^ 2)) := by
  have ht2 : 0 < t ^ 2 := by positivity
  have hb0 : 0 ≤ t ^ 2 * (1 / a ^ 2 - 1) := by
    have : 1 ≤ 1 / a ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have : 0 ≤ 1 / a ^ 2 - 1 := by linarith
    positivity
  have hset : {y : X 2 | vec3 (t, y) ∈ cone3 a}
      = ball 0 (√(1 - t ^ 2)) \ ball 0 (√(t ^ 2 * (1 / a ^ 2 - 1))) := by
    ext y
    have hn := norm_vec3 (t, y)
    have hpos : 0 < ‖vec3 (t, y)‖ := by
      by_contra h
      have h0 : ‖vec3 (t, y)‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
      rw [h0] at hn
      nlinarith [sq_nonneg ‖y‖]
    simp only [cone3, Set.mem_ofPred_eq, Set.mem_sdiff, mem_ball, dist_zero_right, vec3_zero, not_lt]
    have e1 : ‖vec3 (t, y)‖ < 1 ↔ ‖y‖ < √(1 - t ^ 2) := by
      rw [Real.lt_sqrt (norm_nonneg _), ← sq_lt_one_iff₀ (norm_nonneg _), hn]
      constructor <;> intro h <;> linarith
    have e2 : |t| ≤ a * ‖vec3 (t, y)‖ ↔ √(t ^ 2 * (1 / a ^ 2 - 1)) ≤ ‖y‖ := by
      rw [Real.sqrt_le_left (norm_nonneg _), ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs,
        mul_pow, hn]
      have e3 : t ^ 2 * (1 / a ^ 2 - 1) = t ^ 2 / a ^ 2 - t ^ 2 := by ring
      rw [e3, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      constructor <;> intro h <;> linarith
    rw [e1, e2]
    tauto
  rw [hset]
  have hv : ∀ c : ℝ, 0 ≤ c → volume (ball (0 : X 2) (√c)) = ENNReal.ofReal (Real.pi * c) := by
    intro c hc
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt hc, ENNReal.ofReal_mul Real.pi_pos.le, mul_comm]
  have e4 : (1 - t ^ 2) - t ^ 2 * (1 / a ^ 2 - 1) = 1 - t ^ 2 / a ^ 2 := by ring
  by_cases h : t ^ 2 * (1 / a ^ 2 - 1) ≤ 1 - t ^ 2
  · rw [measure_sdiff (ball_subset_ball (Real.sqrt_le_sqrt h)) measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, hv _ (hb0.trans h), hv _ hb0, ← ENNReal.ofReal_sub _ (by positivity),
      ← mul_sub, e4]
  · rw [not_le] at h
    have h1 : ball (0 : X 2) (√(1 - t ^ 2)) \ ball 0 (√(t ^ 2 * (1 / a ^ 2 - 1))) = ∅ :=
      sdiff_eq_empty.2 (ball_subset_ball (Real.sqrt_le_sqrt h.le))
    rw [h1, measure_empty, eq_comm, ENNReal.ofReal_eq_zero]
    refine mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ?_
    linarith

lemma volume_cone3 {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    volume (cone3 a) = ENNReal.ofReal (4 * Real.pi / 3 * a) := by
  rw [← measurePreserving_vec3.measure_preimage (measurableSet_cone3 a).nullMeasurableSet,
    Measure.volume_eq_prod,
    Measure.prod_apply (measurePreserving_vec3.measurable (measurableSet_cone3 a))]
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  have h1 : ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' (vec3 ⁻¹' cone3 a))
      = ∫⁻ t : ℝ, ENNReal.ofReal (Real.pi * (1 - t ^ 2 / a ^ 2)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with t ht using volume_slice ha ha1 ht
  rw [h1]
  have h2 : ∀ t : ℝ, ENNReal.ofReal (Real.pi * (1 - t ^ 2 / a ^ 2))
      = (Ioc (-a) a).indicator (fun t => ENNReal.ofReal (Real.pi * (1 - t ^ 2 / a ^ 2))) t := by
    intro t
    by_cases ht : t ∈ Ioc (-a) a
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, ENNReal.ofReal_eq_zero]
      refine mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ?_
      rw [sub_nonpos, le_div_iff₀ (by positivity), one_mul, sq_le_sq, abs_of_pos ha]
      rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with ht | ht
      · rw [abs_of_nonpos (by linarith)]; linarith
      · exact ht.le.trans (le_abs_self t)
  rw [lintegral_congr h2, lintegral_indicator measurableSet_Ioc]
  have hc : Continuous fun t : ℝ => Real.pi * (1 - t ^ 2 / a ^ 2) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc)]
  · congr 1
    have hd : ∀ t ∈ uIcc (-a) a, HasDerivAt (fun t : ℝ => Real.pi * (t - t ^ 3 / (3 * a ^ 2)))
        (Real.pi * (1 - t ^ 2 / a ^ 2)) t := by
      intro t _
      have h3 := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const (3 * a ^ 2))).const_mul
        Real.pi)
      refine h3.congr_deriv ?_
      push_cast
      field_simp
    rw [← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    field_simp
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine mul_nonneg Real.pi_pos.le ?_
    rw [sub_nonneg, div_le_one (by positivity), sq_le_sq, abs_of_pos ha, abs_le]
    exact ⟨ht.1.le, ht.2⟩

lemma smul_cap (a : ℝ) :
    Ioo (0 : ℝ) 1 • ((↑) '' {ν : sphere (0 : X 3) 1 | |(ν : X 3) 0| ≤ a}) = cone3 a := by
  ext x
  rw [Set.mem_smul]
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨ν, hν, rfl⟩, rfl⟩
    have hn : ‖r • (ν : X 3)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hn]; exact hr0
    · rw [hn]; exact hr1
    · rw [hn, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr0, mul_comm]
      exact mul_le_mul_of_nonneg_right hν hr0.le
  · rintro ⟨h0, h1, h2⟩
    refine ⟨‖x‖, ⟨h0, h1⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, ?_, rfl⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · show |(‖x‖⁻¹ • x) 0| ≤ a
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm, inv_mul_le_iff₀ h0, mul_comm]
      exact h2
    · rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

lemma measurableSet_cap (a : ℝ) :
    MeasurableSet {ν : sphere (0 : X 3) 1 | |(ν : X 3) 0| ≤ a} :=
  measurableSet_le (by fun_prop) measurable_const

lemma sph_cap {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    sph 3 {ν : sphere (0 : X 3) 1 | |(ν : X 3) 0| ≤ a} = ENNReal.ofReal (4 * Real.pi * a) := by
  unfold sph
  rw [Measure.toSphere_apply' _ (measurableSet_cap a), smul_cap, volume_cone3 ha ha1,
    finrank_euclideanSpace, Fintype.card_fin]
  have : ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [this, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

lemma abs_coord_le_one (ν : sphere (0 : X 3) 1) : |(ν : X 3) 0| ≤ 1 := by
  have h := EuclideanSpace.norm_sq_eq (ν : X 3)
  have h1 : ‖(ν : X 3)‖ = 1 := by simp
  rw [h1, Fin.sum_univ_succ] at h
  have h2 : 0 ≤ ∑ i : Fin 2, ‖(ν : X 3) i.succ‖ ^ 2 := by positivity
  rw [← Real.norm_eq_abs]
  nlinarith [norm_nonneg ((ν : X 3) 0)]

lemma sph_three_univ : sph 3 univ = ENNReal.ofReal (4 * Real.pi) := by
  have h : {ν : sphere (0 : X 3) 1 | |(ν : X 3) 0| ≤ 1} = univ :=
    eq_univ_of_forall abs_coord_le_one
  rw [← h, sph_cap one_pos le_rfl, mul_one]

lemma map_coord : (sph 3).map (fun ν : sphere (0 : X 3) 1 => |(ν : X 3) 0|)
    = ENNReal.ofReal (4 * Real.pi) • (volume : Measure ℝ).restrict (Ioc 0 1) := by
  have hm : Measurable fun ν : sphere (0 : X 3) 1 => |(ν : X 3) 0| := by fun_prop
  have hpi := Real.pi_pos
  have : IsFiniteMeasure ((sph 3).map (fun ν : sphere (0 : X 3) 1 => |(ν : X 3) 0|)) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hm measurableSet_Iic, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic]
  have e : (fun ν : sphere (0 : X 3) 1 => |(ν : X 3) 0|) ⁻¹' Iic a
      = {ν : sphere (0 : X 3) 1 | |(ν : X 3) 0| ≤ a} := rfl
  rw [e]
  rcases le_or_gt a 0 with ha | ha
  · have h1 : Iic a ∩ Ioc (0 : ℝ) 1 = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩; linarith
    rw [h1, measure_empty, mul_zero]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    set b : ℝ := min 1 ((ε : ℝ) / (4 * Real.pi)) with hb
    have hb0 : 0 < b := lt_min one_pos (by positivity)
    calc sph 3 {ν : sphere (0 : X 3) 1 | |(ν : X 3) 0| ≤ a}
        ≤ sph 3 {ν : sphere (0 : X 3) 1 | |(ν : X 3) 0| ≤ b} :=
          measure_mono fun ν hν => le_trans hν (ha.trans hb0.le)
      _ = ENNReal.ofReal (4 * Real.pi * b) := sph_cap hb0 (min_le_left _ _)
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := min_le_right 1 ((ε : ℝ) / (4 * Real.pi))
          calc _ ≤ 4 * Real.pi * ((ε : ℝ) / (4 * Real.pi)) := by gcongr
            _ = ε := by field_simp
      _ = 0 + ε := by rw [zero_add, ENNReal.ofReal_coe_nnreal]
  rcases le_or_gt a 1 with ha1 | ha1
  · have h1 : Iic a ∩ Ioc (0 : ℝ) 1 = Ioc 0 a := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ha1⟩
    rw [h1, sph_cap ha ha1, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (by positivity)]
  · have h1 : Iic a ∩ Ioc (0 : ℝ) 1 = Ioc 0 1 := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨-, h2⟩; exact h2
      · rintro ⟨h1, h2⟩; exact ⟨h2.trans ha1.le, h1, h2⟩
    have h2 : {ν : sphere (0 : X 3) 1 | |(ν : X 3) 0| ≤ a} = univ :=
      eq_univ_of_forall fun ν => (abs_coord_le_one ν).trans ha1.le
    rw [h1, h2, sph_three_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- The integral of `F |⟨ν, z⟩|` over the sphere is invariant by rotations. -/
lemma lintegral_sph_isometry {d : ℕ} {F : ℝ → ℝ≥0∞} (hF : Measurable F) (U : X d ≃ₗᵢ[ℝ] X d)
    (z : X d) : ∫⁻ ν, F |inner ℝ (ν : X d) (U z)| ∂(sph d)
      = ∫⁻ ν, F |inner ℝ (ν : X d) z| ∂(sph d) := by
  have hm : Measurable fun ν : sphere (0 : X d) 1 => F |inner ℝ (ν : X d) (U z)| :=
    hF.comp (by fun_prop)
  conv_lhs => rw [← map_sphMap U]
  rw [lintegral_map hm (measurable_sphMap U)]
  exact lintegral_congr fun ν => by simp [sphMap]

/-- **Archimedes**: the average over the directions of a function of `|⟨ν, z⟩|`, in `ℝ³`. -/
theorem lintegral_sph_three {F : ℝ → ℝ≥0∞} (hF : Measurable F) (z : X 3) :
    (sph 3 univ)⁻¹ * ∫⁻ ν, F |inner ℝ (ν : X 3) z| ∂(sph 3)
      = ∫⁻ u in Ioc (0 : ℝ) 1, F (u * ‖z‖) := by
  set e : X 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he
  have h1 : ∫⁻ ν, F |inner ℝ (ν : X 3) z| ∂(sph 3)
      = ∫⁻ ν, F |inner ℝ (ν : X 3) (‖z‖ • e)| ∂(sph 3) := by
    have h : ‖z‖ = ‖‖z‖ • e‖ := by rw [norm_smul, he]; simp
    have := lintegral_sph_isometry hF (Submodule.reflection (ℝ ∙ (z - ‖z‖ • e))ᗮ) z
    rw [Submodule.reflection_sub h] at this
    exact this.symm
  have h2 : ∀ ν : sphere (0 : X 3) 1, F |inner ℝ (ν : X 3) (‖z‖ • e)|
      = (fun u => F (u * ‖z‖)) |(ν : X 3) 0| := by
    intro ν
    have : inner ℝ (ν : X 3) e = (ν : X 3) 0 := by
      rw [he, EuclideanSpace.inner_single_right]; simp
    show _ = F (|(ν : X 3) 0| * ‖z‖)
    rw [inner_smul_right, abs_mul, abs_norm, this, mul_comm]
  have hG : Measurable fun u => F (u * ‖z‖) := hF.comp (by fun_prop)
  simp_rw [h1, h2]
  rw [← lintegral_map hG (by fun_prop), map_coord, lintegral_smul_measure, smul_eq_mul,
    sph_three_univ, ← mul_assoc, ENNReal.inv_mul_cancel _ ENNReal.ofReal_ne_top, one_mul]
  have := Real.pi_pos
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

end GCOT
