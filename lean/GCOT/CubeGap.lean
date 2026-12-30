import GCOT.CubeFourier
import GCOT.Exclusion

/-!
# The spectral gap on a cube and the sharp form of `eq:exc_vW_TF`

If `m ≤ ρ ≤ Λ m` on a cube `Q` with the side `ℓ`, then `gap √ρ Q ≥ π²/(Λ ℓ²)`. Hence
`T(Γ) ≥ ∫ |∇√ρ|² + ∑_j π²/(Λ ℓ_j²) (ρ(Q_j) - q)_+` for disjoint cubes.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ}

section gap

variable [NeZero d] {r : X d → ℝ} (hr : ∀ c, (trFlow d (coord c)).Reg r) (hr0 : ∀ x, 0 ≤ r x) {a : X d} {ℓ : ℝ} (hℓ : 0 < ℓ)
  {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (hb : ∀ᵐ x ∂(volume.restrict (cube a ℓ)), m ≤ r x ^ 2 ∧ r x ^ 2 ≤ Λ * m)

include hr hr0 hℓ hm hΛ hb

/-- The Poincaré inequality with the weight `r²`, for functions `v = r f` with `∫_Q f = 0`. -/
lemma cube_poincare_weight {v : X d → ℂ} (hv : ∀ c, (trFlow d (coord c)).Reg v) (hmean : ∫ x in cube a ℓ, (((r x)⁻¹ : ℝ) : ℂ) * v x = 0) :
    ENNReal.ofReal ((Real.pi / ℓ) ^ 2) * ∫⁻ x in cube a ℓ, ‖v x‖ₑ ^ 2 ≤ ENNReal.ofReal Λ * gapNum r (cube a ℓ) v := by
  set Q := cube a ℓ with hQ
  have hQm : MeasurableSet Q := measurableSet_cube a ℓ
  set μ := (volume : Measure (X d)).restrict Q with hμ
  have hrm : Measurable r := (hr 0).meas
  have hvm : Measurable v := (hv 0).meas
  set E : Fin d → X d → ℂ := fun c x => (((r x)⁻¹ : ℝ) : ℂ) * ((trFlow d (coord c)).deriv v x - ((trFlow d (coord c)).deriv r x / r x) • v x) with hE
  have hEm : ∀ c, Measurable (E c) := fun c => by
    have h1 := Flow.measurable_deriv (τ := trFlow d (coord c)) v
    have h2 := Flow.measurable_deriv (τ := trFlow d (coord c)) r
    exact (Complex.measurable_ofReal.comp hrm.inv).mul (h1.sub ((h2.div hrm).smul hvm))
  have hfm : Measurable fun x => (((r x)⁻¹ : ℝ) : ℂ) * v x := (Complex.measurable_ofReal.comp hrm.inv).mul hvm
  have hpos : ∀ᵐ x ∂μ, 0 < r x := by
    filter_upwards [hb] with x hx
    refine lt_of_le_of_ne (hr0 x) fun h => ?_
    rw [← h] at hx; linarith [hx.1]
  -- the pointwise bounds
  have hinv : ∀ {x : X d}, 0 < r x → m ≤ r x ^ 2 → ∀ z : ℂ, ‖(((r x)⁻¹ : ℝ) : ℂ) * z‖ₑ ^ 2 ≤ ENNReal.ofReal m⁻¹ * ‖z‖ₑ ^ 2 := fun {x} hx hx1 z => by
    rw [eNorm_mul, mul_pow, enorm_ofReal', Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [inv_pow]; exact inv_anti₀ hm hx1
  have hup : ∀ {x : X d}, 0 < r x → r x ^ 2 ≤ Λ * m → ∀ z : ℂ, ‖z‖ₑ ^ 2 ≤ ENNReal.ofReal (Λ * m) * ‖(((r x)⁻¹ : ℝ) : ℂ) * z‖ₑ ^ 2 := fun {x} hx hx1 z => by
    rw [eNorm_mul, mul_pow, enorm_ofReal', Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← mul_assoc,
      ← ENNReal.ofReal_mul ((sq_nonneg _).trans hx1)]
    refine le_mul_of_one_le_left bot_le ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]; exact hx1
  have f2 : ∫⁻ x in Q, ‖(((r x)⁻¹ : ℝ) : ℂ) * v x‖ₑ ^ 2 ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top (hv 0).sq (setLIntegral_le_lintegral Q _))) ((lintegral_mono_ae ?_).trans_eq
      (lintegral_const_mul (ENNReal.ofReal m⁻¹) (hvm.eNorm.pow_const 2)))
    filter_upwards [hb, hpos] with x h1 h2 using hinv h2 h1.1 _
  have e2 : ∀ c, ∫⁻ x in Q, ‖E c x‖ₑ ^ 2 ≤ ENNReal.ofReal m⁻¹ * ∫⁻ x in Q, ‖(trFlow d (coord c)).deriv v x - ((trFlow d (coord c)).deriv r x / r x) • v x‖ₑ ^ 2 := fun c => by
    have h1 := Flow.measurable_deriv (τ := trFlow d (coord c)) v
    have h2 := Flow.measurable_deriv (τ := trFlow d (coord c)) r
    rw [← lintegral_const_mul _ ((h1.fun_sub ((h2.fun_div hrm).fun_smul hvm)).eNorm.pow_const 2)]
    refine lintegral_mono_ae ?_
    filter_upwards [hb, hpos] with x h1 h2 using hinv h2 h1.1 _
  by_cases htop : gapNum r Q v = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hΛ).ne']; exact le_top
  have e3 : ∀ c, ∫⁻ x in Q, ‖(trFlow d (coord c)).deriv v x - ((trFlow d (coord c)).deriv r x / r x) • v x‖ₑ ^ 2 ≠ ∞ := fun c =>
    ne_top_of_le_ne_top htop (Finset.single_le_sum (f := fun c => ∫⁻ x in Q, ‖(trFlow d (coord c)).deriv v x - ((trFlow d (coord c)).deriv r x / r x) • v x‖ₑ ^ 2) (fun _ _ => bot_le) (Finset.mem_univ c))
  have main := cube_poincare a hℓ (f := fun x => (((r x)⁻¹ : ℝ) : ℂ) * v x) (E := E) hfm hEm f2
    (fun c => ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (e3 c)) (e2 c)) hmean (fun k c => by
      refine cube_ibp (δ := √m / 2) hℓ c ?_ (hv c) (hr c) hr0 (by positivity) ?_
      · unfold kapT; rw [div_mul_cancel₀ _ hℓ.ne', mul_comm]; exact Real.sin_int_mul_pi _
      · filter_upwards [hb] with x hx
        have h1 : √m ≤ r x := by rw [← Real.sqrt_sq (hr0 x)]; exact Real.sqrt_le_sqrt hx.1
        have h2 : 0 < √m := Real.sqrt_pos.2 hm
        linarith)
  calc ENNReal.ofReal ((Real.pi / ℓ) ^ 2) * ∫⁻ x in Q, ‖v x‖ₑ ^ 2 
      ≤ ENNReal.ofReal ((Real.pi / ℓ) ^ 2) * (ENNReal.ofReal (Λ * m) * ∫⁻ x in Q, ‖(((r x)⁻¹ : ℝ) : ℂ) * v x‖ₑ ^ 2) := by
        gcongr
        rw [← lintegral_const_mul _ (hfm.eNorm.pow_const 2)]
        refine lintegral_mono_ae ?_
        filter_upwards [hb, hpos] with x h1 h2 using hup h2 h1.2 _
    _ = ENNReal.ofReal (Λ * m) * (ENNReal.ofReal ((Real.pi / ℓ) ^ 2) * ∫⁻ x in Q, ‖(((r x)⁻¹ : ℝ) : ℂ) * v x‖ₑ ^ 2) := by ring
    _ ≤ ENNReal.ofReal (Λ * m) * ∑ c, ENNReal.ofReal m⁻¹ * ∫⁻ x in Q, ‖(trFlow d (coord c)).deriv v x - ((trFlow d (coord c)).deriv r x / r x) • v x‖ₑ ^ 2 := by
        gcongr
        exact main.trans (Finset.sum_le_sum fun c _ => e2 c)
    _ = ENNReal.ofReal Λ * gapNum r Q v := by
        rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_inv_cancel₀ hm.ne', mul_one]
        rfl

/-- **The spectral gap on a cube** is at least `π²/(Λ ℓ²)`, if `m ≤ r² ≤ Λ m` there. -/
theorem cube_gap : ENNReal.ofReal (Real.pi ^ 2 / (Λ * ℓ ^ 2)) ≤ gap r (cube a ℓ) := by
  set Q := cube a ℓ with hQ
  have hQm : MeasurableSet Q := measurableSet_cube a ℓ
  have hvolQ : volume Q ≠ ∞ := volume_cube_ne_top a hℓ
  have : IsFiniteMeasure ((volume : Measure (X d)).restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hvolQ.lt_top⟩
  refine le_iInf fun ⟨v, hv⟩ => ?_
  have hrm : Measurable r := (hr 0).meas
  have hvm : Measurable v := (hv.reg 0).meas
  have hvt : ∫⁻ x in Q, ‖v x‖ₑ ^ 2 ≠ ∞ := ne_top_of_le_ne_top (hv.reg 0).sq (setLIntegral_le_lintegral _ _)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hv.ne) (Or.inl hvt)]
  have hpos : ∀ᵐ x ∂(volume.restrict Q), 0 < r x := by
    filter_upwards [hb] with x hx
    refine lt_of_le_of_ne (hr0 x) fun h => ?_
    rw [← h] at hx; linarith [hx.1]
  have hQ0 : volume Q ≠ 0 := fun h => hv.ne (by rw [Measure.restrict_eq_zero.2 h, lintegral_zero_measure])
  -- the mean of `v/r`
  have Lv : MemLp v 2 (volume.restrict Q) := Flow.memLp_two hvm hvt
  have Lr : MemLp (fun x => (r x : ℂ)) 2 (volume.restrict Q) := Flow.memLp_two (Complex.measurable_ofReal.comp hrm) (by
    simp_rw [enorm_ofReal']; exact ne_top_of_le_ne_top (hr 0).sq (setLIntegral_le_lintegral _ _))
  have hfi : Integrable (fun x => (((r x)⁻¹ : ℝ) : ℂ) * v x) (volume.restrict Q) := by
    refine (Lv.integrable one_le_two).bdd_mul (c := (√m)⁻¹) (Complex.measurable_ofReal.comp hrm.inv).aestronglyMeasurable ?_
    filter_upwards [hb, hpos] with x h1 h2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h2)]
    refine inv_anti₀ (Real.sqrt_pos.2 hm) ?_
    rw [← Real.sqrt_sq (hr0 x)]; exact Real.sqrt_le_sqrt h1.1
  set b : ℂ := ((volume Q).toReal : ℂ)⁻¹ * ∫ x in Q, (((r x)⁻¹ : ℝ) : ℂ) * v x with hbdef
  set u : X d → ℂ := fun x => v x + r x • (-b) with hu
  have hrb := fun c => reg_smul_vec (hr c) (-b)
  have hur : ∀ c, (trFlow d (coord c)).Reg u := fun c => (hv.reg c).add (hrb c).1
  have hum : ∫ x in Q, (((r x)⁻¹ : ℝ) : ℂ) * u x = 0 := by
    have : ∫ x in Q, (((r x)⁻¹ : ℝ) : ℂ) * u x = ∫ x in Q, ((((r x)⁻¹ : ℝ) : ℂ) * v x + (-b)) := by
      refine integral_congr_ae ?_
      filter_upwards [hpos] with x hx
      have h0 : (r x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      simp only [hu, Complex.real_smul]; push_cast; field_simp
    rw [this, integral_add hfi (integrable_const _), integral_const, hbdef, Complex.real_smul]
    have hV : ((volume Q).toReal : ℂ) ≠ 0 := by exact_mod_cast (ENNReal.toReal_pos hQ0 hvolQ).ne'
    simp only [measureReal_def, Measure.restrict_apply_univ]
    field_simp; ring
  have main := cube_poincare_weight hr hr0 hℓ hm hΛ hb hur hum
  have hgap : gapNum r Q u = gapNum r Q v := by
    unfold gapNum
    refine Finset.sum_congr rfl fun c _ => lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ((hv.reg c).deriv_add (hrb c).1), ae_restrict_of_ae (hrb c).2, hpos] with x h1 h2 hx
    have h0 : (r x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [h1, h2]
    simp only [hu, Complex.real_smul]
    congr 2; push_cast; field_simp; ring
  -- the mean with the weight is zero, so that the norm increases
  have hle : ∫⁻ x in Q, ‖v x‖ₑ ^ 2 ≤ ∫⁻ x in Q, ‖u x‖ₑ ^ 2 := by
    have Lrb : MemLp (fun x => r x • (-b)) 2 (volume.restrict Q) := by
      refine Flow.memLp_two (hrb 0).1.meas (ne_top_of_le_ne_top (hrb 0).1.sq (setLIntegral_le_lintegral _ _))
    have e0 : ∫⁻ x in Q, ‖u x‖ₑ ^ 2 = ENNReal.ofReal (‖Lv.toLp v + Lrb.toLp _‖ ^ 2) := by
      rw [← MemLp.toLp_add Lv Lrb, Flow.norm_toLp_two]; rfl
    have e1 : inner ℂ (Lv.toLp v) (Lrb.toLp _) = 0 := by
      rw [inner_toLp Lv Lrb]
      have : ∀ x, (starRingEnd ℂ) (v x) * (r x • (-b)) = (starRingEnd ℂ) ((r x : ℂ) * v x) * (-b) := fun x => by
        rw [map_mul, Complex.conj_ofReal, Complex.real_smul]; ring
      simp_rw [this]
      rw [integral_mul_const, integral_conj, hv.ortho]; simp
    have e2 := @norm_add_sq ℂ _ _ _ _ (Lv.toLp v) (Lrb.toLp _)
    rw [e1, map_zero, mul_zero, add_zero] at e2
    rw [e0, e2, ← Flow.norm_toLp_two Lv]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖Lrb.toLp _‖])
  have hc : ENNReal.ofReal (Real.pi ^ 2 / (Λ * ℓ ^ 2)) = ENNReal.ofReal Λ⁻¹ * ENNReal.ofReal ((Real.pi / ℓ) ^ 2) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hΛ.le)]; congr 1; field_simp
  calc _ ≤ ENNReal.ofReal Λ⁻¹ * (ENNReal.ofReal ((Real.pi / ℓ) ^ 2) * ∫⁻ x in Q, ‖u x‖ₑ ^ 2) := by
        rw [hc, mul_assoc]; gcongr
    _ ≤ ENNReal.ofReal Λ⁻¹ * (ENNReal.ofReal Λ * gapNum r Q v) := by rw [← hgap]; gcongr
    _ = gapNum r Q v := by rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hΛ.le), inv_mul_cancel₀ hΛ.ne', ENNReal.ofReal_one, one_mul]

end gap

/-! ### The lower bound on the kinetic energy -/

section final

variable [NeZero d] (Γ : GC d q .fermion) (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞)
include hk hd

/-- The assumption `sup_Q ρ ≤ Λ inf_Q ρ` for a positive density `ρ`, in terms of `√ρ`. -/
lemma GC.sqrtD_bounds {ρ : X d → ℝ} (hρm : Measurable ρ) (hρ : Γ.dens = volume.withDensity fun x => ENNReal.ofReal (ρ x)) {a : X d} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hpos : ∀ x ∈ cube a ℓ, 0 < ρ x) {Λ : ℝ} (hΛ : ∀ x ∈ cube a ℓ, ∀ y ∈ cube a ℓ, ρ x ≤ Λ * ρ y) :
    0 < Λ ∧ ∃ m, 0 < m ∧ ∀ᵐ x ∂(volume.restrict (cube a ℓ)), m ≤ Γ.sqrtD x ^ 2 ∧ Γ.sqrtD x ^ 2 ≤ Λ * m := by
  set x₀ : X d := WithLp.toLp 2 fun c => a c + ℓ / 2 with hx₀
  have h0 : x₀ ∈ cube a ℓ := fun c => ⟨by show a c < a c + ℓ / 2; linarith, by show a c + ℓ / 2 < a c + ℓ; linarith⟩
  have hp0 := hpos x₀ h0
  have hΛ0 : 0 < Λ := by
    have := hΛ x₀ h0 x₀ h0
    by_contra hc; nlinarith
  refine ⟨hΛ0, sInf (ρ '' cube a ℓ), ?_, ?_⟩
  · refine lt_of_lt_of_le (div_pos hp0 hΛ0) (le_csInf ⟨_, mem_image_of_mem _ h0⟩ ?_)
    rintro _ ⟨y, hy, rfl⟩
    rw [div_le_iff₀ hΛ0, mul_comm]; exact hΛ x₀ h0 y hy
  · have h1 : ∀ᵐ x, Γ.sqrtD x ^ 2 = max (ρ x) 0 := by
      have h2 : (volume : Measure (X d)).withDensity (fun x => ENNReal.ofReal (Γ.sqrtD x ^ 2)) = volume.withDensity fun x => ENNReal.ofReal (ρ x) := by
        rw [← (Γ.sqrtDens hk hd).dens, hρ]
      have h3 := (withDensity_eq_iff_of_sigmaFinite (by have := Γ.measurable_sqrtD; fun_prop) (by fun_prop)).1 h2
      filter_upwards [h3] with x hx
      have := congrArg ENNReal.toReal hx
      rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal'] at this
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem (measurableSet_cube a ℓ)] with x hx hxQ
    rw [hx, max_eq_left (hpos x hxQ).le]
    refine ⟨csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ hxQ), ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact (hpos y hy).le
    · rw [← div_le_iff₀' hΛ0]
      refine le_csInf ⟨_, mem_image_of_mem _ h0⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [div_le_iff₀' hΛ0]; exact hΛ x hxQ y hy

/-- **The combination of the von Weizsäcker and of the Thomas-Fermi lower bounds** (`eq:exc_vW_TF`), with the constant of the paper:
for disjoint cubes `Q_j` with the sides `ℓ_j`, on which `ρ > 0` and `sup ρ ≤ Λ inf ρ`. -/
theorem GC.vW_TF_cubes (htot : Γ.tot = 1) {ρ : X d → ℝ} (hρm : Measurable ρ) (hρ : Γ.dens = volume.withDensity fun x => ENNReal.ofReal (ρ x))
    {J : Type*} [Countable J] {a : J → X d} {ℓ : J → ℝ} (hℓ : ∀ j, 0 < ℓ j) (hdisj : Pairwise fun i j => Disjoint (cube (a i) (ℓ i)) (cube (a j) (ℓ j)))
    (hpos : ∀ j, ∀ x ∈ cube (a j) (ℓ j), 0 < ρ x) {Λ : ℝ} (hΛ : ∀ j, ∀ x ∈ cube (a j) (ℓ j), ∀ y ∈ cube (a j) (ℓ j), ρ x ≤ Λ * ρ y) :
    weiz Γ.sqrtD + ∑' j, ENNReal.ofReal (Real.pi ^ 2 / (Λ * ℓ j ^ 2)) * (Γ.dens (cube (a j) (ℓ j)) - q) ≤ Γ.kinetic := by
  refine Γ.vW_TF hk hd htot (fun j => measurableSet_cube _ _) hdisj fun j => ?_
  obtain ⟨hΛ0, m, hm, hb⟩ := Γ.sqrtD_bounds hk hd hρm hρ (hℓ j) (hpos j) (hΛ j)
  exact cube_gap (fun c => Γ.reg_sqrtD hk hd c) Γ.sqrtD_nonneg (hℓ j) hm hΛ0 hb

end final

end GCOT
