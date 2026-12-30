import GCOT.Stability

/-!
# Truncated relative Fisher information

We use the same normalization as `fisher`, i.e. a quarter of the quantity in
`eq:fer_truncated`. The strict cutoff automatically excludes the nodes of u.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

noncomputable section

def cutDensity (R u v du dv : ℝ) : ℝ :=
  if |v| < R * |u| then (u * dv - v * du) ^ 2 / u ^ 2 else 0

lemma cutDensity_nn (R u v du dv : ℝ) : 0 ≤ cutDensity R u v du dv := by
  unfold cutDensity
  split <;> positivity

lemma cutDensity_mono {R S : ℝ} (hrs : R ≤ S) (u v du dv : ℝ) :
    cutDensity R u v du dv ≤ cutDensity S u v du dv := by
  unfold cutDensity
  split_ifs with hr hs
  · exact le_rfl
  · exact (hs (hr.trans_le (mul_le_mul_of_nonneg_right hrs (abs_nonneg _)))).elim
  · positivity
  · exact le_rfl

lemma cutDensity_le (R u v du dv : ℝ) :
    cutDensity R u v du dv ≤ 2 * (dv ^ 2 + R ^ 2 * du ^ 2) := by
  unfold cutDensity
  split
  next h =>
    have hu : u ≠ 0 := by rintro rfl; simp at h; exact (abs_nonneg _).not_gt h
    have hv : v ^ 2 ≤ R ^ 2 * u ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg v) h.le 2
      rwa [sq_abs, mul_pow, sq_abs] at this
    rw [div_le_iff₀ (sq_pos_of_ne_zero hu)]
    nlinarith [sq_nonneg (u * dv + v * du), mul_le_mul_of_nonneg_right hv (sq_nonneg du)]
  · positivity

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}

def Flow.cutInfo (τ : Flow Z ν) (R : ℝ) (v u : Z → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (cutDensity R (u z) (v z) (τ.deriv u z) (τ.deriv v z)) ∂ν

lemma Flow.meas_cut {τ : Flow Z ν} {u v : Z → ℝ} (hu : Measurable u) (hv : Measurable v)
    (R : ℝ) : Measurable fun z => ENNReal.ofReal
      (cutDensity R (u z) (v z) (τ.deriv u z) (τ.deriv v z)) := by
  have mu := measurable_deriv (τ := τ) u
  have mv := measurable_deriv (τ := τ) v
  exact (Measurable.ite (measurableSet_lt hv.abs (hu.abs.const_mul _))
    ((((hu.mul mv).sub (hv.mul mu)).pow_const 2).div (hu.pow_const 2)) measurable_const).ennreal_ofReal

lemma Flow.Reg.cutInfo_fin {τ : Flow Z ν} {u v : Z → ℝ} (hu : τ.Reg u) (hv : τ.Reg v)
    (R : ℝ) : τ.cutInfo R v u ≠ ∞ := by
  have hm := (measurable_deriv (τ := τ) v).eNorm.pow_const 2
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal 2 *
      (τ.energy v + ENNReal.ofReal (R ^ 2) * τ.energy u))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨hv.en, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.en⟩)) ?_
  rw [← hu.lintegral_deriv, ← hv.lintegral_deriv,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  simp only [enorm_real_sq, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ R ^ 2),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ τ.deriv v z ^ 2) (by positivity : 0 ≤ R ^ 2 * τ.deriv u z ^ 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (cutDensity_le ..)

variable {d q n : ℕ} {u v : (Fin n → Pt d q) → ℝ}

/-- A quarter of the truncated relative Fisher information of v² relative to u². -/
def truncFisher (R : ℝ) (v u : (Fin n → Pt d q) → ℝ) : ℝ≥0∞ :=
  ∑ i, ∑ c, (partFlow d q (Fin n) i (coord c)).cutInfo R v u

lemma truncFisher_fin (hu : ConfReg u) (hv : ConfReg v) (R : ℝ) : truncFisher R v u ≠ ∞ := by
  exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun c _ =>
    (hu i c).cutInfo_fin (hv i c) R

lemma truncFisher_mono (v u : (Fin n → Pt d q) → ℝ) : Monotone (fun R => truncFisher R v u) :=
  fun _ _ h => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (cutDensity_mono h ..)

lemma truncFisher_le (v u : (Fin n → Pt d q) → ℝ) (R : ℝ) : truncFisher R v u ≤ fisher v u := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ =>
    lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
  unfold cutDensity
  split
  · exact le_rfl
  · positivity

theorem tendsto_truncFisher (hu : Measurable u) (hv : Measurable v) :
    Tendsto (fun R => truncFisher R v u) atTop (𝓝 (fisher v u)) := by
  suffices (⨆ R, truncFisher R v u) = fisher v u by
    rw [← this]
    exact tendsto_atTop_iSup (truncFisher_mono v u)
  refine le_antisymm (iSup_le (truncFisher_le v u)) ?_
  refine le_trans (b := liminf (fun j : ℕ => truncFisher j v u) atTop) ?_
    (liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨j, hj⟩ := hb.exists
      exact hj.trans (le_iSup (fun R => truncFisher R v u) (j : ℝ)))
  unfold fisher truncFisher
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_liminf_le _)
  refine le_trans (Finset.sum_le_sum fun c _ => ?_) (sum_liminf_le _)
  refine le_trans (lintegral_mono fun z => ?_) (lintegral_liminf_le fun j =>
    Flow.meas_cut (τ := partFlow d q (Fin n) i (coord c)) hu hv (j : ℝ))
  by_cases hz : u z = 0
  · simp [hz]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (|v z| / |u z|))]
    with j hj
  have hlt : |v z| < (j : ℝ) * |u z| := (div_lt_iff₀ (abs_pos.mpr hz)).mp hj
  simp only [cutDensity, ite_eq_left hlt, le_refl, pd]

/-- The optimized gain, with the zero denominator convention of `eq:fer_stability`. -/
def fisherGain (x y : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal ((max (2 * x.toReal - y.toReal) 0) ^ 2 / y.toReal)

lemma fisherGain_le {x y : ℝ≥0∞} (h : x ≤ y) (hy : y ≠ ∞) : fisherGain x y ≤ x := by
  have hxy := ENNReal.toReal_mono hy h
  have hx := ENNReal.toReal_nonneg (a := x)
  by_cases h0 : y.toReal = 0
  · simp [fisherGain, h0]
  refine (ENNReal.ofReal_le_ofReal (q := x.toReal) ?_).trans ENNReal.ofReal_toReal_le
  rw [div_le_iff₀ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0))]
  have hm : max (2 * x.toReal - y.toReal) 0 ≤ x.toReal := max_le (by linarith) hx
  exact (pow_le_pow_left₀ (le_max_right _ _) hm 2).trans (by rw [sq]; gcongr)

theorem iSup_fisherGain (hu : Measurable u) (hv : Measurable v) (hf : fisher v u ≠ ∞) :
    (⨆ R : ℝ, ⨆ _ : 0 < R, fisherGain (truncFisher R v u) (truncFisher (2*R) v u)) =
      fisher v u := by
  refine le_antisymm (iSup_le fun R => iSup_le fun hR =>
    (fisherGain_le (truncFisher_mono v u (show R ≤ 2*R by linarith))
      (ne_top_of_le_ne_top hf (truncFisher_le ..))).trans (truncFisher_le ..)) ?_
  by_cases h0 : fisher v u = 0
  · rw [h0]; exact bot_le
  have ht := (ENNReal.tendsto_toReal hf).comp (tendsto_truncFisher hu hv)
  have ht' := ht.comp (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2))
  have hp := ENNReal.toReal_pos h0 hf
  have h := ENNReal.tendsto_ofReal ((((ht.const_mul 2 |>.sub ht').max
    (tendsto_const_nhds (x := (0 : ℝ)))).pow 2).div ht' hp.ne')
  rw [show 2 * (fisher v u).toReal - (fisher v u).toReal = (fisher v u).toReal by ring,
    max_eq_left hp.le, sq, mul_div_cancel_right₀ _ hp.ne', ENNReal.ofReal_toReal hf] at h
  refine le_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  simp only [Pi.div_apply, Function.comp_apply, id_eq, mul_comm R (2 : ℝ)]
  exact le_iSup_of_le R (le_iSup_of_le hR le_rfl)


/-- Every strict lower bound on the quotient is obtained with a positive error
allowance, so the variation only needs a finite weight on the optimizer. -/
lemma exists_gain_slack {x y g : ℝ≥0∞} (h : x ≤ y) (hy : y ≠ ∞) (hg : g < fisherGain x y) :
    ∃ a δ : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 < δ ∧
      g + ENNReal.ofReal (2*a + a^2 + δ) * y ≤ ENNReal.ofReal (4*a) * x := by
  have hx := ne_top_of_le_ne_top hy h
  have hg' := ne_top_of_le_ne_top hx (hg.trans_le (fisherGain_le h hy)).le
  have hxy := ENNReal.toReal_mono hy h
  have hgt := (ENNReal.toReal_lt_toReal hg' ENNReal.ofReal_ne_top).mpr hg
  rw [ENNReal.toReal_ofReal (by positivity)] at hgt
  have hy0 : 0 < y.toReal := by
    by_contra! h0
    rw [le_antisymm h0 ENNReal.toReal_nonneg, div_zero] at hgt
    exact ENNReal.toReal_nonneg.not_gt hgt
  have hpos : 0 < 2*x.toReal - y.toReal := by
    by_contra! h0
    rw [max_eq_right h0, zero_pow (by decide : 2 ≠ 0), zero_div] at hgt
    exact ENNReal.toReal_nonneg.not_gt hgt
  rw [max_eq_left hpos.le] at hgt
  let a := (2*x.toReal - y.toReal) / y.toReal
  have ha : 0 ≤ a := (div_pos hpos hy0).le
  have ha1 : a ≤ 1 := (div_le_one hy0).mpr (by linarith)
  have ha2 : 4*a*x.toReal - (2*a+a^2)*y.toReal =
      (2*x.toReal-y.toReal)^2/y.toReal := by
    unfold a
    field_simp
    ring
  let δ := ((2*x.toReal-y.toReal)^2/y.toReal - g.toReal) / y.toReal
  have hd : 0 < δ := div_pos (sub_pos.mpr hgt) hy0
  refine ⟨a, δ, ha, ha1, hd, ?_⟩
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr
    ⟨hg', ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy⟩)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)).mp
  rw [ENNReal.toReal_add hg' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  have hd2 : δ*y.toReal = (2*x.toReal-y.toReal)^2/y.toReal - g.toReal :=
    div_mul_cancel₀ _ hy0.ne'
  linarith

end
end GCOT
