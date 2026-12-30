import GCOT.CubeLocal
import GCOT.Unique

/-!
# The logarithm of the amplitudes is in `H¹_loc` (`thm:str_unique` (i), second statement)

Let `u, v ≥ 0` have a finite kinetic energy, with `v > δ` and `u > 0` in the open set `O` and `∫_O (v ∂u - u ∂v)²/u² < ∞`.
Then `χ log(u/v)` is in `H¹` for every `χ ∈ C¹_c(O)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### Limits almost everywhere -/

lemma Flow.energy_le_of_ae {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} (τ : Flow Z ν) {f : ℕ → Z → ℝ} {g : Z → ℝ} (hf : ∀ j, Measurable (f j))
    (h : ∀ᵐ z ∂ν, Tendsto (fun j => f j z) atTop (𝓝 (g z))) {E : ℝ≥0∞} (hE : ∀ j, τ.energy (f j) ≤ E) : τ.energy g ≤ E := by
  refine iSup_le fun k => ?_
  have hm : ∀ j, Measurable fun z => 4 ^ k * ‖f j (τ.act (step k) z) - f j z‖ₑ ^ 2 := fun j =>
    ((((hf j).comp (τ.mp _).measurable).sub (hf j)).eNorm.pow_const 2).const_mul _
  have e : ∀ f : Z → ℝ, τ.quot f k = ∫⁻ z, 4 ^ k * ‖f (τ.act (step k) z) - f z‖ₑ ^ 2 ∂ν := fun f => by
    unfold Flow.quot Flow.incr; rw [lintegral_const_mul' _ _ (by finiteness)]
  rw [e]
  calc _ ≤ ∫⁻ z, liminf (fun j => 4 ^ k * ‖f j (τ.act (step k) z) - f j z‖ₑ ^ 2) atTop ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [h, (τ.mp (step k)).quasiMeasurePreserving.ae h] with z h1 h2
        have h3 : Tendsto (fun j => 4 ^ k * ‖f j (τ.act (step k) z) - f j z‖ₑ ^ 2) atTop (𝓝 (4 ^ k * ‖g (τ.act (step k) z) - g z‖ₑ ^ 2)) :=
          ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) (h2.sub h1).eNorm) (Or.inr (by finiteness))
        exact h3.liminf_eq.ge
    _ ≤ liminf (fun j => ∫⁻ z, 4 ^ k * ‖f j (τ.act (step k) z) - f j z‖ₑ ^ 2 ∂ν) atTop := lintegral_liminf_le hm
    _ ≤ liminf (fun _ : ℕ => E) atTop := liminf_le_liminf (Eventually.of_forall fun j => by
        rw [← e]; exact (τ.quot_le_energy _ k).trans (hE j))
    _ = E := liminf_const _

lemma lintegral_sq_le_of_ae {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {f : ℕ → Z → ℝ} {g : Z → ℝ} (hf : ∀ j, Measurable (f j))
    (h : ∀ᵐ z ∂ν, Tendsto (fun j => f j z) atTop (𝓝 (g z))) {E : ℝ≥0∞} (hE : ∀ j, ∫⁻ z, ‖f j z‖ₑ ^ 2 ∂ν ≤ E) : ∫⁻ z, ‖g z‖ₑ ^ 2 ∂ν ≤ E := by
  calc _ ≤ ∫⁻ z, liminf (fun j => ‖f j z‖ₑ ^ 2) atTop ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [h] with z h1
        exact (ENNReal.Tendsto.pow (n := 2) h1.eNorm).liminf_eq.ge
    _ ≤ liminf (fun j => ∫⁻ z, ‖f j z‖ₑ ^ 2 ∂ν) atTop := lintegral_liminf_le fun j => (hf j).eNorm.pow_const 2
    _ ≤ liminf (fun _ : ℕ => E) atTop := liminf_le_liminf (Eventually.of_forall hE)
    _ = E := liminf_const _

/-! ### The regularized logarithm -/

section log

variable {n d : ℕ} {u v : (Fin n → Pt d 1) → ℝ} (hu : ConfReg u) (hv : ConfReg v) (hu0 : ∀ z, 0 ≤ u z)
  {O : Set (Fin n → X d)} (hO : IsOpen O) {δ : ℝ} (hδ : 0 < δ)
  (hvδ : ∀ᵐ z ∂(confMeas d 1 (Fin n)), pos z ∈ O → δ < v z) (hup : ∀ᵐ z ∂(confMeas d 1 (Fin n)), pos z ∈ O → 0 < u z)

/-- The regularization of `b + log(u/v)`. -/
noncomputable def logG (δ b : ℝ) (u v : (Fin n → Pt d 1) → ℝ) (j : ℕ) (z : Fin n → Pt d 1) : ℝ :=
  (j + 1 : ℝ) * (logF δ j ∘ Flow.cpl u v) z + (b - (j + 1)) * ((fun t : ℝ => min (t / δ) 1) ∘ v) z

lemma logG_eq {b : ℝ} {j : ℕ} {z : Fin n → Pt d 1} (hδ : 0 < δ) (h1 : 0 ≤ u z) (h2 : δ < v z) : logG δ b u v j z = b + Real.log (Real.exp (-(j + 1 : ℝ)) + u z / v z) := by
  have hv0 : 0 < v z := hδ.trans h2
  have hε : 0 < Real.exp (-(j + 1 : ℝ)) := Real.exp_pos _
  unfold logG logF
  show (j + 1 : ℝ) * ((Real.log (Real.exp (-(j + 1 : ℝ)) * max (v z) δ + u z) - Real.log (Real.exp (-(j + 1 : ℝ)) * max (v z) δ)) / (j + 1 : ℝ))
    + (b - (j + 1)) * min (v z / δ) 1 = _
  have e : Real.exp (-(j + 1 : ℝ)) + u z / v z = (Real.exp (-(j + 1 : ℝ)) * v z + u z) / v z := by field_simp
  rw [max_eq_left h2.le, min_eq_right ((one_le_div hδ).2 h2.le), mul_div_cancel₀ _ (by positivity), e,
    Real.log_div (by positivity) hv0.ne', Real.log_mul hε.ne' hv0.ne', Real.log_exp]
  ring

include hu hv hu0 hδ in
lemma logG_reg (b : ℝ) (j : ℕ) (i : Fin n) (c : Fin d) : (partFlow d 1 (Fin n) i (coord c)).Reg (logG δ b u v j) ∧
    ∀ᵐ z ∂(confMeas d 1 (Fin n)), δ < v z → pd i c (logG δ b u v j) z
      = (v z * pd i c u z - u z * pd i c v z) / (v z * (Real.exp (-(j + 1 : ℝ)) * v z + u z)) := by
  set τ := partFlow d 1 (Fin n) i (coord c) with hτ
  have hcpl : ∀ z, Flow.cpl u v z ∈ halfP := hu0
  obtain ⟨K, hK⟩ := lipschitz_logF hδ j
  have r1 : τ.Reg (logF δ j ∘ Flow.cpl u v) := ((hu i c).cpl (hv i c)).comp (measurable_logF δ j) hcpl (by simp [halfP]) (logF_zero δ j) hK
  have hF : LipschitzWith (Real.toNNReal δ⁻¹) fun t : ℝ => min (t / δ) 1 := by
    refine LipschitzWith.min_const ?_ 1
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hδ, div_eq_inv_mul]
  have r2 : τ.Reg ((fun t : ℝ => min (t / δ) 1) ∘ v) := (hv i c).comp (S := univ) (by fun_prop) (fun _ => mem_univ _) (mem_univ _) (by simp) hF.lipschitzOnWith
  have c1 := r1.deriv_const_mul (j + 1 : ℝ)
  have c2 := r2.deriv_const_mul (b - (j + 1))
  refine ⟨c1.1.add c2.1, ?_⟩
  filter_upwards [c1.1.deriv_add c2.1, c1.2, c2.2, Flow.deriv_comp ((hu i c).cpl (hv i c)) hcpl r1, (hu i c).deriv_cpl (hv i c),
    Flow.deriv_comp (S := univ) (hv i c) (fun _ => mem_univ _) r2] with z a1 a2 a3 a4 a5 a6 hz
  have h1 := a4 _ (hasFDerivWithinAt_logF hδ j (hcpl z) hz)
  have h2 : HasFDerivAt (fun t : ℝ => min (t / δ) 1) (0 : ℝ →L[ℝ] ℝ) (v z) := by
    refine (hasFDerivAt_const (1 : ℝ) (v z)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hz] with t ht using min_eq_right ((one_le_div hδ).2 ht.le)
  have h3 := a6 0 h2.hasFDerivWithinAt
  refine Eq.trans a1 ?_
  rw [a2, a3, h1, a5, h3, logF'_apply j (hu0 z) (hδ.trans hz)]
  show (j + 1 : ℝ) * ((j + 1 : ℝ)⁻¹ * ((v z * pd i c u z - u z * pd i c v z) / (v z * (Real.exp (-(j + 1 : ℝ)) * v z + u z)))) + (b - (j + 1)) * 0 = _
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_zero, add_zero]

/-- The integrand of the relative Fisher information. -/
noncomputable def fisI (u v : (Fin n → Pt d 1) → ℝ) (i : Fin n) (c : Fin d) (z : Fin n → Pt d 1) : ℝ≥0∞ :=
  ENNReal.ofReal ((v z * pd i c u z - u z * pd i c v z) ^ 2 / u z ^ 2)

include hu hv hu0 hδ hvδ hup in
lemma logG_deriv_le (b : ℝ) (j : ℕ) (i : Fin n) (c : Fin d) : ∀ᵐ z ∂(confMeas d 1 (Fin n)), pos z ∈ O →
    ‖pd i c (logG δ b u v j) z‖ₑ ^ 2 ≤ ENNReal.ofReal (δ⁻¹ ^ 2) * fisI u v i c z := by
  filter_upwards [(logG_reg hu hv hu0 hδ b j i c).2, hvδ, hup] with z a1 a2 a3 hz
  have hvz := a2 hz
  have huz := a3 hz
  have hv0z : 0 < v z := hδ.trans hvz
  have hε : 0 < Real.exp (-(j + 1 : ℝ)) := Real.exp_pos _
  unfold fisI
  rw [a1 hvz, Flow.enorm_real_sq, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_pow, mul_pow]
  have e : ∀ N : ℝ, δ⁻¹ ^ 2 * (N / u z ^ 2) = N / (δ ^ 2 * u z ^ 2) := fun N => by field_simp
  rw [e]
  gcongr
  nlinarith [mul_pos hε hv0z]

/-! ### The local bound in `L²` -/

/-- The vector of `ℝ^{nd}` of a configuration. -/
def unpos (x : Fin n → X d) : X (n * d) := WithLp.toLp 2 (unflat fun i => (x i).ofLp)

lemma pos_cfg (y : X (n * d)) : unpos (pos (cfg y)) = y := by
  unfold unpos pos cfg withSpin
  ext k
  exact congrFun ((flatE (n := n) (d := d)).right_inv y.ofLp) k

lemma continuous_unpos : Continuous (unpos (n := n) (d := d)) := by
  unfold unpos unflat
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous.comp (continuous_apply _)

lemma cfg_unpos (x : Fin n → X d) : pos (cfg (unpos x)) = x := by
  funext i
  ext c
  exact congrFun (congrFun ((flatE (n := n) (d := d)).left_inv fun i => (x i).ofLp) i) c

lemma exists_cube {D : ℕ} {U : Set (X D)} (hU : IsOpen U) {y : X D} (hy : y ∈ U) : ∃ a : X D, ∃ ℓ : ℝ, 0 < ℓ ∧ y ∈ cube a ℓ ∧ cube a ℓ ⊆ U := by
  have h1 : IsOpen ((WithLp.toLp 2 : (Fin D → ℝ) → X D) ⁻¹' U) := hU.preimage (PiLp.continuous_toLp 2 _)
  obtain ⟨r, hr, h2⟩ := Metric.isOpen_iff.1 h1 y.ofLp hy
  refine ⟨WithLp.toLp 2 fun c => y c - r / 2, r, hr, fun c => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · show y c - r / 2 < y c; linarith
  · show y c < y c - r / 2 + r; linarith
  · have : x.ofLp ∈ Metric.ball y.ofLp r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro c
      have h3 : y c - r / 2 < x c := (hx c).1
      have h4 : x c < y c - r / 2 + r := (hx c).2
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    exact h2 this

lemma isOpen_cube {D : ℕ} (a : X D) (ℓ : ℝ) : IsOpen (cube a ℓ) := by
  have : cube a ℓ = ⋂ c, (fun x : X D => x c) ⁻¹' Ioo (a c) (a c + ℓ) := by ext x; simp [cube]
  rw [this]
  exact isOpen_iInter_of_finite fun c => isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) c).continuous

include hu hv hu0 hO hδ hvδ hup in
lemma logG_local (b : ℝ) (hI : ∀ i c, ∫⁻ z in pos ⁻¹' O, fisI u v i c z ∂(confMeas d 1 (Fin n)) ≠ ∞)
    (hum : Measurable u) (hvm : Measurable v) (hsq : ∀ j, ∫⁻ z, ‖logG δ b u v j z‖ₑ ^ 2 ∂(confMeas d 1 (Fin n)) ≠ ∞) {x : Fin n → X d} (hx : x ∈ O) :
    ∃ V : Set (Fin n → X d), IsOpen V ∧ x ∈ V ∧ ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ j, ∫⁻ z in pos ⁻¹' V, ‖logG δ b u v j z‖ₑ ^ 2 ∂(confMeas d 1 (Fin n)) ≤ M := by
  have hposc : Continuous fun y : X (n * d) => pos (cfg y) := by
    refine continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous
  obtain ⟨a, ℓ, hℓ, ha, haU⟩ := exists_cube (hO.preimage hposc) (y := unpos x) (by show pos (cfg (unpos x)) ∈ O; rwa [cfg_unpos])
  set Q := cube a ℓ with hQ
  have hQm : MeasurableSet Q := measurableSet_cube a ℓ
  have hQt : volume Q ≠ ∞ := volume_cube_ne_top a hℓ
  have hQ0 : volume Q ≠ 0 := ((isOpen_cube a ℓ).measure_pos volume ⟨_, ha⟩).ne'
  have hGm : ∀ j, Measurable (logG δ b u v j) := fun j => by
    unfold logG
    have h1 : Measurable (Flow.cpl u v) := Flow.measurable_cpl hum hvm
    exact (((measurable_logF δ j).comp h1).const_mul _).add (Measurable.const_mul ((by fun_prop : Measurable fun t : ℝ => min (t / δ) 1).comp hvm) _)
  -- the bound on the derivatives
  set C₀ : ℝ≥0∞ := ∑ i, ∑ c, ENNReal.ofReal (δ⁻¹ ^ 2) * ∫⁻ z in pos ⁻¹' O, fisI u v i c z ∂(confMeas d 1 (Fin n)) with hC₀
  have hC₀t : C₀ ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun c _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hI i c)
  have hOm : MeasurableSet (pos (d := d) (q := 1) ⁻¹' O) := measurable_pos hO.measurableSet
  have hder : ∀ j, ∑ i, ∑ c, ∫⁻ y in Q, ‖pd i c (logG δ b u v j) (cfg y)‖ₑ ^ 2 ≤ C₀ := fun j => by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => ?_
    have hm1 : Measurable fun z => ‖pd i c (logG δ b u v j) z‖ₑ ^ 2 := (Flow.measurable_deriv _).eNorm.pow_const 2
    have hm2 : Measurable (fisI u v i c) := by
      have m1 := Flow.measurable_deriv (τ := partFlow d 1 (Fin n) i (coord c)) u
      have m2 := Flow.measurable_deriv (τ := partFlow d 1 (Fin n) i (coord c)) v
      exact ((((hvm.mul m1).sub (hum.mul m2)).pow_const 2).div (hum.pow_const 2)).ennreal_ofReal
    calc ∫⁻ y in Q, ‖pd i c (logG δ b u v j) (cfg y)‖ₑ ^ 2 ≤ ∫⁻ y in cfg ⁻¹' (pos ⁻¹' O), ‖pd i c (logG δ b u v j) (cfg y)‖ₑ ^ 2 := lintegral_mono_set haU
      _ = ∫⁻ z in pos ⁻¹' O, ‖pd i c (logG δ b u v j) z‖ₑ ^ 2 ∂(confMeas d 1 (Fin n)) := cfg_mp.setLIntegral_comp_preimage hOm hm1
      _ ≤ ∫⁻ z in pos ⁻¹' O, ENNReal.ofReal (δ⁻¹ ^ 2) * fisI u v i c z ∂(confMeas d 1 (Fin n)) := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' hOm]
          exact logG_deriv_le hu hv hu0 hδ hvδ hup b j i c
      _ = _ := lintegral_const_mul _ hm2
  -- the Poincaré inequality
  set p : ℝ≥0∞ := ENNReal.ofReal ((Real.pi / ℓ) ^ 2) with hp
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 (by have := Real.pi_pos; positivity)).ne'
  have hpt : p ≠ ∞ := ENNReal.ofReal_ne_top
  set C := p⁻¹ * C₀ with hC
  have hCt : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hp0) hC₀t
  have hPo : ∀ j, ∃ e : ℝ, ∫⁻ y in Q, ‖logG δ b u v j (cfg y) - e‖ₑ ^ 2 ≤ C := fun j => by
    obtain ⟨e, he⟩ := conf_poincare a hℓ (hGm j) (hsq j) (fun i c => (logG_reg hu hv hu0 hδ b j i c).1)
    refine ⟨e, ?_⟩
    rw [hC, ← ENNReal.mul_le_iff_le_inv hp0 hpt]
    exact he.trans (hder j)
  choose e he using hPo
  -- the set on which the logarithm is bounded
  set H : X (n * d) → ℝ := fun y => |b| + |Real.log (u (cfg y) / v (cfg y))| + u (cfg y) / v (cfg y) with hH
  have hcm := (cfg_mp (n := n) (d := d)).measurable
  have hHm : Measurable H := by
    have h1 : Measurable fun y : X (n * d) => u (cfg y) / v (cfg y) := (hum.comp hcm).div (hvm.comp hcm)
    exact (measurable_const.add (Real.measurable_log.comp h1).abs).add h1
  have hGH : ∀ᵐ y ∂(volume.restrict Q), ∀ j, |logG δ b u v j (cfg y)| ≤ H y := by
    rw [ae_restrict_iff' hQm]
    filter_upwards [cfg_mp.quasiMeasurePreserving.ae hvδ, cfg_mp.quasiMeasurePreserving.ae hup] with y h1 h2 hy j
    have h3 := h1 (haU hy)
    have h4 := h2 (haU hy)
    have h5 : 0 < v (cfg y) := hδ.trans h3
    rw [logG_eq hδ h4.le h3]
    have hε : 0 < Real.exp (-(j + 1 : ℝ)) := Real.exp_pos _
    have hε1 : Real.exp (-(j + 1 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
    set t := u (cfg y) / v (cfg y) with ht
    have ht0 : 0 < t := div_pos h4 h5
    refine (abs_add_le _ _).trans ?_
    rw [hH]
    show _ ≤ |b| + |Real.log t| + t
    rw [add_assoc]
    gcongr
    rw [abs_le]
    constructor
    · have g1 := Real.log_le_log ht0 (show t ≤ Real.exp (-(j + 1 : ℝ)) + t by linarith)
      have g2 := neg_abs_le (Real.log t)
      linarith
    · have g1 := Real.log_le_sub_one_of_pos (show 0 < Real.exp (-(j + 1 : ℝ)) + t by linarith)
      have g2 := abs_nonneg (Real.log t)
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, volume (Q ∩ {y | H y ≤ N}) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hQ0 (measure_mono_null (fun y hy => ?_) (measure_iUnion_null hcon))
    obtain ⟨N, hN⟩ := exists_nat_ge (H y)
    exact mem_iUnion.2 ⟨N, hy, hN⟩
  set A := Q ∩ {y | H y ≤ N} with hA
  have hAm : MeasurableSet A := hQm.inter (hHm measurableSet_Iic)
  have hAt : volume A ≠ ∞ := ne_top_of_le_ne_top hQt (measure_mono inter_subset_left)
  have hgm : ∀ j, Measurable fun y : X (n * d) => logG δ b u v j (cfg y) := fun j => (hGm j).comp hcm
  set B : ℝ≥0∞ := (volume A)⁻¹ * (2 * C + 2 * ((N : ℝ≥0∞) ^ 2 * volume Q)) with hB
  have hBt : B ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hN) (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hCt, ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by finiteness) hQt)⟩)
  have heB : ∀ j, ‖e j‖ₑ ^ 2 ≤ B := fun j => by
    have h1 : volume A * ‖e j‖ₑ ^ 2 ≤ 2 * C + 2 * ((N : ℝ≥0∞) ^ 2 * volume Q) := by
      calc volume A * ‖e j‖ₑ ^ 2 = ∫⁻ _y in A, ‖e j‖ₑ ^ 2 := by rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ y in A, (2 * ‖logG δ b u v j (cfg y) - e j‖ₑ ^ 2 + 2 * (N : ℝ≥0∞) ^ 2) := by
            refine lintegral_mono_ae ?_
            have h2 : ∀ᵐ y ∂(volume.restrict A), ∀ j, |logG δ b u v j (cfg y)| ≤ H y := ae_restrict_of_ae_restrict_of_subset inter_subset_left hGH
            filter_upwards [h2, ae_restrict_mem hAm] with y h3 hy
            have h4 : |logG δ b u v j (cfg y)| ≤ N := (h3 j).trans hy.2
            have h5 := Flow.enorm_add_sq_le (-(logG δ b u v j (cfg y) - e j)) (logG δ b u v j (cfg y))
            rw [eNorm_neg, mul_add] at h5
            rw [show -(logG δ b u v j (cfg y) - e j) + logG δ b u v j (cfg y) = e j by ring] at h5
            refine h5.trans ?_
            gcongr
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal h4
        _ = 2 * (∫⁻ y in A, ‖logG δ b u v j (cfg y) - e j‖ₑ ^ 2) + 2 * (N : ℝ≥0∞) ^ 2 * volume A := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (((hgm j).sub_const _).eNorm.pow_const 2), setLIntegral_const]
        _ ≤ 2 * C + 2 * (N : ℝ≥0∞) ^ 2 * volume Q := by
            gcongr
            · exact (lintegral_mono_set inter_subset_left).trans (he j)
            · exact inter_subset_left
        _ = _ := by rw [mul_assoc]
    rw [hB, ← ENNReal.mul_le_iff_le_inv hN hAt]; exact h1
  refine ⟨unpos ⁻¹' Q, (isOpen_cube a ℓ).preimage continuous_unpos, ha, 2 * C + 2 * (B * volume Q),
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hCt, ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hBt hQt)⟩, fun j => ?_⟩
  have hVm : MeasurableSet (pos (d := d) (q := 1) ⁻¹' (unpos ⁻¹' Q)) := measurable_pos (continuous_unpos.measurable hQm)
  have hpre : cfg (n := n) (d := d) ⁻¹' (pos ⁻¹' (unpos ⁻¹' Q)) = Q := by
    ext y; show unpos (pos (cfg y)) ∈ Q ↔ _; rw [pos_cfg]
  have h1 := cfg_mp.setLIntegral_comp_preimage hVm ((hGm j).eNorm.pow_const 2)
  rw [hpre] at h1
  rw [← h1]
  calc ∫⁻ y in Q, ‖logG δ b u v j (cfg y)‖ₑ ^ 2 ≤ ∫⁻ y in Q, (2 * ‖logG δ b u v j (cfg y) - e j‖ₑ ^ 2 + 2 * B) := by
        refine lintegral_mono fun y => ?_
        have h5 := Flow.enorm_add_sq_le (logG δ b u v j (cfg y) - e j) (e j)
        rw [sub_add_cancel, mul_add] at h5
        refine h5.trans ?_
        gcongr
        exact heB j
    _ = 2 * (∫⁻ y in Q, ‖logG δ b u v j (cfg y) - e j‖ₑ ^ 2) + 2 * B * volume Q := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (((hgm j).sub_const _).eNorm.pow_const 2), setLIntegral_const]
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact he j

end log

/-! ### The cut-off -/

section cut

variable {n d : ℕ} {u v : (Fin n → Pt d 1) → ℝ}

/-- `χ (b + log(u/v))` has a finite kinetic energy, for every `χ ∈ C¹_c(O)`. -/
theorem log_cut (hu : ConfReg u) (hv : ConfReg v) (hu0 : ∀ z, 0 ≤ u z) (hum : Measurable u) (hvm : Measurable v)
    {O : Set (Fin n → X d)} (hO : IsOpen O) {δ : ℝ} (hδ : 0 < δ)
    (hvδ : ∀ᵐ z ∂(confMeas d 1 (Fin n)), pos z ∈ O → δ < v z) (hup : ∀ᵐ z ∂(confMeas d 1 (Fin n)), pos z ∈ O → 0 < u z)
    (b : ℝ) (hI : ∀ i c, ∫⁻ z in pos ⁻¹' O, fisI u v i c z ∂(confMeas d 1 (Fin n)) ≠ ∞)
    {χ : (Fin n → X d) → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O) :
    ConfReg fun z => χ (pos z) * (b + Real.log (u z / v z)) := by
  intro i c
  set m := confMeas d 1 (Fin n) with hm
  set τ : Flow (Fin n → Pt d 1) m := partFlow d 1 (Fin n) i (coord c) with hτ
  set K := tsupport χ with hK
  have hKc : IsCompact K := hχc
  have hKm : MeasurableSet (pos (d := d) (q := 1) ⁻¹' K) := measurable_pos hKc.measurableSet
  have hOm : MeasurableSet (pos (d := d) (q := 1) ⁻¹' O) := measurable_pos hO.measurableSet
  have hout : ∀ x, x ∉ K → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨L, hL⟩ := hχ.lipschitzWith_of_hasCompactSupport hχc one_ne_zero
  obtain ⟨D, hD⟩ := hχc.exists_bound_of_continuous hχ.continuous
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hG : ∀ j, τ.Reg (logG δ b u v j) := fun j => (logG_reg hu hv hu0 hδ b j i c).1
  -- the uniform bound on the support
  obtain ⟨M, hM, hMj⟩ : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ j, ∫⁻ z in pos ⁻¹' K, ‖logG δ b u v j z‖ₑ ^ 2 ∂m ≤ M := by
    refine hKc.induction_on (p := fun S => ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ j, ∫⁻ z in pos ⁻¹' S, ‖logG δ b u v j z‖ₑ ^ 2 ∂m ≤ M) ?_ ?_ ?_ ?_
    · exact ⟨0, ENNReal.zero_ne_top, fun j => by simp⟩
    · rintro S T hST ⟨M, h1, h2⟩
      exact ⟨M, h1, fun j => (lintegral_mono_set (preimage_mono hST)).trans (h2 j)⟩
    · rintro S T ⟨M, h1, h2⟩ ⟨M', h1', h2'⟩
      refine ⟨M + M', ENNReal.add_ne_top.2 ⟨h1, h1'⟩, fun j => ?_⟩
      rw [preimage_union]
      exact (lintegral_union_le _ _ _).trans (add_le_add (h2 j) (h2' j))
    · intro x hx
      obtain ⟨V, hV, hxV, M, h1, h2⟩ := logG_local hu hv hu0 hO hδ hvδ hup b hI hum hvm (fun j => (hG j).sq) (hχO hx)
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), M, h1, h2⟩
  -- the cut-off along the flow
  have hact : ∀ t z, pos (τ.act t z) = pos z + t • (Pi.single i (coord c) : Fin n → X d) := fun t z => by
    show pos (moveOne i (t • coord c) z) = _
    funext k
    unfold pos
    rw [moveOne_apply, Pi.add_apply, Pi.smul_apply]
    by_cases hk : k = i
    · subst hk; simp [Pt.shift]
    · simp [hk]
  have hsn : ‖(Pi.single i (coord c) : Fin n → X d)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    by_cases hk : k = i
    · subst hk; rw [Pi.single_eq_same]; simp [coord]
    · rw [Pi.single_eq_of_ne hk, norm_zero]; exact zero_le_one
  have hχm : Measurable fun z : Fin n → Pt d 1 => χ (pos z) := hχ.continuous.measurable.comp measurable_pos
  have hdq : ∀ k z, ‖τ.dq k (fun z => χ (pos z)) z‖ₑ ≤ L := fun k z => by
    unfold Flow.dq
    rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖χ (pos (τ.act (step k) z)) - χ (pos z)‖ ≤ L * step k := by
      refine (hL.norm_sub_le _ _).trans ?_
      rw [hact, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (step_pos k).le]
      have := step_pos k
      gcongr
      exact mul_le_of_le_one_right this.le hsn
    calc (2 : ℝ) ^ k * ‖χ (pos (τ.act (step k) z)) - χ (pos z)‖ ≤ 2 ^ k * (L * step k) := by gcongr
      _ = L * (2 ^ k * step k) := by ring
      _ = L := by rw [Flow.two_pow_mul_step, mul_one]
  have hR : ∀ j, τ.Reg fun z => χ (pos z) • logG δ b u v j z := fun j => (hG j).smul_lip (C := Real.toNNReal D) hχm (fun z => by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hD _)) hdq
  have hder : ∀ z, HasDerivAt (fun t => χ (pos (τ.act t z))) (fderiv ℝ χ (pos z) (Pi.single i (coord c))) 0 := fun z => by
    simp_rw [hact]
    have h1 : HasDerivAt (fun t : ℝ => pos z + t • (Pi.single i (coord c) : Fin n → X d)) (Pi.single i (coord c)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (coord c) : Fin n → X d)).const_add (pos z)
    have h2 : HasFDerivAt χ (fderiv ℝ χ (pos z)) (pos z + (0 : ℝ) • (Pi.single i (coord c) : Fin n → X d)) := by
      rw [zero_smul, add_zero]; exact (hχ.differentiable one_ne_zero _).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hdb : ∀ z : Fin n → Pt d 1, ‖fderiv ℝ χ (pos z) (Pi.single i (coord c))‖ₑ ≤ L := fun z => by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    exact (mul_le_of_le_one_right (norm_nonneg _) hsn).trans (norm_fderiv_le_of_lipschitz ℝ hL)
  have hd0 : ∀ z : Fin n → Pt d 1, pos z ∉ K → fderiv ℝ χ (pos z) = 0 := fun z hz => by
    by_contra h
    exact hz (support_fderiv_subset ℝ h)
  set I₀ := ∫⁻ z in pos ⁻¹' O, fisI u v i c z ∂m with hI₀
  have hfm : Measurable (fisI u v i c) := by
    have m1 := Flow.measurable_deriv (τ := τ) u
    have m2 := Flow.measurable_deriv (τ := τ) v
    exact ((((hvm.mul m1).sub (hum.mul m2)).pow_const 2).div (hum.pow_const 2)).ennreal_ofReal
  have hGm : ∀ j, Measurable (logG δ b u v j) := fun j => (hG j).meas
  set E : ℝ≥0∞ := 2 * ((L : ℝ≥0∞) ^ 2 * M + ENNReal.ofReal D ^ 2 * (ENNReal.ofReal (δ⁻¹ ^ 2) * I₀)) with hE
  have hEt : E ≠ ∞ := by
    refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by finiteness) hM, ENNReal.mul_ne_top (by finiteness) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hI i c))⟩)
  have hEj : ∀ j, τ.energy (fun z => χ (pos z) • logG δ b u v j z) ≤ E := fun j => by
    rw [← (hR j).lintegral_deriv]
    calc ∫⁻ z, ‖τ.deriv (fun z => χ (pos z) • logG δ b u v j z) z‖ₑ ^ 2 ∂m
        ≤ ∫⁻ z, 2 * ((L : ℝ≥0∞) ^ 2 * (pos ⁻¹' K).indicator (fun z => ‖logG δ b u v j z‖ₑ ^ 2) z
            + ENNReal.ofReal D ^ 2 * (pos ⁻¹' O).indicator (fun z => ENNReal.ofReal (δ⁻¹ ^ 2) * fisI u v i c z) z) ∂m := by
          refine lintegral_mono_ae ?_
          filter_upwards [(hG j).deriv_smul (hR j), logG_deriv_le hu hv hu0 hδ hvδ hup b j i c] with z a1 a2
          rw [a1 _ (hder z)]
          by_cases hz : pos z ∈ K
          · refine (Flow.enorm_add_sq_le _ _).trans ?_
            rw [indicator_of_mem (show z ∈ pos ⁻¹' K from hz), indicator_of_mem (show z ∈ pos ⁻¹' O from hχO hz), eNorm_smul, eNorm_smul, mul_pow, mul_pow]
            gcongr
            · exact hdb z
            · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hD _)
            · exact a2 (hχO hz)
          · rw [hd0 z hz, hout _ hz]; simp
      _ = 2 * ((L : ℝ≥0∞) ^ 2 * ∫⁻ z in pos ⁻¹' K, ‖logG δ b u v j z‖ₑ ^ 2 ∂m + ENNReal.ofReal D ^ 2 * (ENNReal.ofReal (δ⁻¹ ^ 2) * I₀)) := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left ((((hGm j).eNorm.pow_const 2).indicator hKm).const_mul _),
            lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness), lintegral_indicator hKm, lintegral_indicator hOm, lintegral_const_mul _ hfm]
      _ ≤ E := by rw [hE]; gcongr; exact hMj j
  have hSj : ∀ j, ∫⁻ z, ‖χ (pos z) • logG δ b u v j z‖ₑ ^ 2 ∂m ≤ ENNReal.ofReal D ^ 2 * M := fun j => by
    calc ∫⁻ z, ‖χ (pos z) • logG δ b u v j z‖ₑ ^ 2 ∂m ≤ ∫⁻ z, ENNReal.ofReal D ^ 2 * (pos ⁻¹' K).indicator (fun z => ‖logG δ b u v j z‖ₑ ^ 2) z ∂m := by
          refine lintegral_mono fun z => ?_
          by_cases hz : pos z ∈ K
          · rw [indicator_of_mem (show z ∈ pos ⁻¹' K from hz), eNorm_smul, mul_pow]
            gcongr
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hD _)
          · rw [hout _ hz]; simp
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ (by finiteness), lintegral_indicator hKm]; gcongr; exact hMj j
  have hlim : ∀ᵐ z ∂m, Tendsto (fun j => χ (pos z) • logG δ b u v j z) atTop (𝓝 (χ (pos z) * (b + Real.log (u z / v z)))) := by
    filter_upwards [hvδ, hup] with z h1 h2
    by_cases hz : pos z ∈ K
    · have h3 := h1 (hχO hz)
      have h4 := h2 (hχO hz)
      have h5 : 0 < u z / v z := div_pos h4 (hδ.trans h3)
      have hJ : Tendsto (fun j : ℕ => ((j : ℝ) + 1)) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hε : Tendsto (fun j : ℕ => Real.exp (-(j + 1 : ℝ))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hJ
      have h6 : Tendsto (fun j : ℕ => Real.log (Real.exp (-(j + 1 : ℝ)) + u z / v z)) atTop (𝓝 (Real.log (0 + u z / v z))) :=
        (Real.continuousAt_log (by rw [zero_add]; exact h5.ne')).tendsto.comp (hε.add tendsto_const_nhds)
      rw [zero_add] at h6
      refine ((h6.const_add b).const_mul (χ (pos z))).congr fun j => ?_
      rw [logG_eq hδ h4.le h3, smul_eq_mul]
    · rw [hout _ hz]; simp
  have hFm : Measurable fun z => χ (pos z) * (b + Real.log (u z / v z)) := hχm.mul ((Real.measurable_log.comp (hum.div hvm)).const_add b)
  exact ⟨hFm, ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hM) (lintegral_sq_le_of_ae (fun j => (hR j).meas) hlim hSj),
    ne_top_of_le_ne_top hEt (τ.energy_le_of_ae (fun j => (hR j).meas) hlim hEj)⟩

end cut

/-! ### The minimizers -/

section final

variable {n d : ℕ} {f : X d → ℝ} {ρ : Measure (X d)} {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
include hħ hw hwe

/-- **Positivity** (`thm:str_unique` (i)), second statement: if `n` is in the support of a bosonic minimizer, then
`log(P_n/ρ^{⊗n})` is in `H¹_loc(Uⁿ)`, with `U = {ρ > 0}`: its product with every function `χ ∈ C¹_c(Uⁿ)` is in `H¹`. Here
`P_n` is the square of the amplitude and `ρ = f²`. -/
theorem GC.IsMinimizer.log_H1loc (hH : StrH f ρ w) {Γ : GC d 1 .boson} (h : Γ.IsMinimizer ħ w) (hd : Γ.dens = ρ)
    (hn : n ∈ Γ.supp) {χ : (Fin n → X d) → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ powO {x | 0 < f x} n) :
    ConfReg fun z : Fin n → Pt d 1 => χ (pos z) * Real.log ((Γ n).amp z ^ 2 / ∏ j, f (z j).1 ^ 2) := by
  obtain ⟨G, hG⟩ := exists_coherent (q := 1) hH.sqrt hH.ne
  set α := √(pois (ρ univ).toNNReal n) * √(((ρ univ).toNNReal * (1 : ℕ))⁻¹ : ℝ≥0) ^ n with hα
  have hα0 : 0 < α := hG.pos n
  have hprod : Continuous fun y : Fin n → X d => α * ∏ j, f (y j) :=
    (continuous_finsetProd _ fun j _ => hH.cont.comp (continuous_apply j)).const_mul α
  have hU : IsOpen {x | 0 < f x} := isOpen_lt continuous_const hH.cont
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ, 0 < δ ∧ ∀ y ∈ tsupport χ, δ < α * ∏ j, f (y j) := by
    rcases (tsupport χ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact absurd hy (notMem_empty _)⟩
    obtain ⟨y₀, hy₀, hmin⟩ := IsCompact.exists_isMinOn hχc hne hprod.continuousOn
    have hp : 0 < α * ∏ j, f (y₀ j) := mul_pos hα0 (Finset.prod_pos fun j _ => mem_powO.1 (hχU hy₀) j)
    exact ⟨_, half_pos hp, fun y hy => (half_lt_self hp).trans_le (hmin hy)⟩
  set O : Set (Fin n → X d) := powO {x | 0 < f x} n ∩ {y | δ < α * ∏ j, f (y j)} with hOdef
  have hO : IsOpen O := (isOpen_powO hU).inter (isOpen_lt continuous_const hprod)
  have hu := (Γ n).amp_reg (Comp.kinetic_ne_top_of_energy hħ (h.comp_energy_ne_top n))
  have hv := hG.amp_reg hH.sqrt n
  have hvδ : ∀ᵐ z ∂(confMeas d 1 (Fin n)), pos z ∈ O → δ < (G n).amp z := Eventually.of_forall fun z hz => by
    rw [hG.amp]; exact hz.2
  have hup' : ∀ᵐ z ∂(confMeas d 1 (Fin n)), pos z ∈ powO {x | 0 < f x} n → 0 < (Γ n).amp z :=
    ae_conf.2 fun σ => h.positive hħ hw hwe hH hd hn σ
  have hup : ∀ᵐ z ∂(confMeas d 1 (Fin n)), pos z ∈ O → 0 < (Γ n).amp z := by
    filter_upwards [hup'] with z hz h1 using hz h1.1
  have hcut := log_cut hu hv (Γ n).amp_nonneg (Γ n).amp_wave.meas (G n).amp_wave.meas hO hδ hvδ hup (Real.log α) (fun i c => by
    refine ne_top_of_le_ne_top (h.fisher_coherent hħ hw hwe hH hG hd n i c) ?_
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z => ?_)
    unfold fisI
    rw [← neg_sub, neg_sq]) (χ := fun y => 2 * χ y) (contDiff_const.mul hχ) (hχc.mul_left) ((tsupport_mul_subset_right (f := fun _ => (2 : ℝ))).trans fun y hy => ⟨hχU hy, hδK y hy⟩)
  intro i c
  have hmeas : Measurable fun z : Fin n → Pt d 1 => χ (pos z) * Real.log ((Γ n).amp z ^ 2 / ∏ j, f (z j).1 ^ 2) := by
    refine (hχ.continuous.measurable.comp measurable_pos).mul (Real.measurable_log.comp (((Γ n).amp_wave.meas.pow_const 2).div ?_))
    exact Finset.measurable_fun_prod _ fun j _ => (hH.sqrt.meas.comp (measurable_fst.comp (measurable_pi_apply j))).pow_const 2
  have hae : (fun z : Fin n → Pt d 1 => χ (pos z) * Real.log ((Γ n).amp z ^ 2 / ∏ j, f (z j).1 ^ 2))
      =ᵐ[confMeas d 1 (Fin n)] fun z => (2 * χ (pos z)) * (Real.log α + Real.log ((Γ n).amp z / (G n).amp z)) := by
    filter_upwards [hup'] with z hz
    by_cases h0 : pos z ∈ tsupport χ
    · have h1 := hz (hχU h0)
      have h2 : 0 < ∏ j, f (z j).1 := Finset.prod_pos fun j _ => mem_powO.1 (hχU h0) j
      rw [hG.amp, ← hα, Finset.prod_pow, ← div_pow, Real.log_pow, ← Real.log_mul hα0.ne' (by positivity)]
      have e : α * ((Γ n).amp z / (α * ∏ j, f (z j).1)) = (Γ n).amp z / ∏ j, f (z j).1 := by field_simp
      rw [e]; push_cast; ring
    · rw [image_eq_zero_of_notMem_tsupport h0]; ring
  have hr := hcut i c
  refine ⟨hmeas, ?_, ?_⟩
  · rw [lintegral_congr_ae (g := fun z => ‖(2 * χ (pos z)) * (Real.log α + Real.log ((Γ n).amp z / (G n).amp z))‖ₑ ^ 2) (by filter_upwards [hae] with z hz; rw [hz])]
    exact hr.sq
  · rw [Flow.energy_congr_ae _ hae]; exact hr.en

end final

end GCOT
