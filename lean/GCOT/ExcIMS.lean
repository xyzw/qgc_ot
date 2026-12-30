import GCOT.Sectors
import GCOT.Mult

/-!
# Localization of the excess

Two identities which are used in the proof of `lem:exc_transfer`. If a one-body function `V` with values in `L²` is
multiplied by a function `a` of the position then, with `r = ‖V‖`,
`‖∇(aV)‖² - |∇(ar)|² = a² (‖∇V‖² - |∇r|²)` (`loc_marg`). If a real function `r` is multiplied by a function `α(x, Y)` and if
`a(x)² = ∫ α(x,Y)² dP(Y)`, then `∫ |∇ₓ(αr)|² dP(Y) + r² |∇a|² = |∇(ar)|² + r² ∫ |∇ₓα|² dP(Y)` (`loc_param`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

namespace Flow

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν] {τ : Flow Z ν}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

/-- The square of a linear combination in `L²`. -/
lemma lintegral_comb_sq {x y : P → E} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (a b : ℝ) :
    ∫⁻ p, ‖a • x p + b • y p‖ₑ ^ 2 ∂μ = ENNReal.ofReal (a ^ 2 * (∫⁻ p, ‖x p‖ₑ ^ 2 ∂μ).toReal
      + 2 * a * b * ∫ p, ⟪x p, y p⟫_ℝ ∂μ + b ^ 2 * (∫⁻ p, ‖y p‖ₑ ^ 2 ∂μ).toReal) := by
  have hc : MemLp (fun p => a • x p + b • y p) 2 μ := (hx.const_smul a).add (hy.const_smul b)
  have n1 : ∀ {g : P → E} (hg : MemLp g 2 μ), (∫⁻ p, ‖g p‖ₑ ^ 2 ∂μ).toReal = ‖hg.toLp g‖ ^ 2 := fun hg => by
    rw [← norm_toLp_two hg, ENNReal.toReal_ofReal (sq_nonneg _)]
  have e1 : hc.toLp _ = a • hx.toLp x + b • hy.toLp y := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]; rfl
  have e2 : ∫ p, ⟪x p, y p⟫_ℝ ∂μ = ⟪hx.toLp x, hy.toLp y⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with p a1 a2
    rw [a1, a2]
  rw [← norm_toLp_two hc, n1 hx, n1 hy, e2, e1, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  congr 1
  ring

/-- **Localization of a one-body function with values in `L²`.** -/
theorem loc_marg {V : P × Z → E} (hV : (τ.prodRight μ).Reg V) {a a' : Z → ℝ}
    (haV : (τ.prodRight μ).Reg fun z => a z.2 • V z) (har : τ.Reg fun z => a z * Flow.marg μ V z)
    (hd : ∀ᵐ z ∂ν, HasDerivAt (fun t => a (τ.act t z)) (a' z) 0) :
    ∀ᵐ z ∂ν, ∫⁻ p, ‖(τ.prodRight μ).deriv (fun z => a z.2 • V z) (p, z)‖ₑ ^ 2 ∂μ
        + ENNReal.ofReal (a z ^ 2) * ‖τ.deriv (Flow.marg μ V) z‖ₑ ^ 2
      = ENNReal.ofReal (a z ^ 2) * ∫⁻ p, ‖(τ.prodRight μ).deriv V (p, z)‖ₑ ^ 2 ∂μ
        + ‖τ.deriv (fun z => a z * Flow.marg μ V z) z‖ₑ ^ 2 := by
  have hr := hV.marg μ
  have h1 := hr.deriv_smul (G := a) (by simpa only [smul_eq_mul] using har)
  have h2 := hV.deriv_smul haV
  have hd2 : ∀ᵐ z : P × Z ∂(μ.prod ν), HasDerivAt (fun t => a (τ.act t z.2)) (a' z.2) 0 :=
    Measure.quasiMeasurePreserving_snd.ae hd
  have h3 : ∀ᵐ z ∂ν, ∀ᵐ p ∂μ, (τ.prodRight μ).deriv (fun z => a z.2 • V z) (p, z)
      = a' z • V (p, z) + a z • (τ.prodRight μ).deriv V (p, z) := by
    have : ∀ᵐ z ∂(μ.prod ν), (τ.prodRight μ).deriv (fun z => a z.2 • V z) z
        = a' z.2 • V z + a z.2 • (τ.prodRight μ).deriv V z := by
      filter_upwards [h2, hd2] with z a1 a2 using a1 _ a2
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae this)
  have m1 : Measurable fun z => ‖V z‖ₑ ^ 2 := hV.meas.eNorm.pow_const 2
  have m2 : Measurable fun z => ‖(τ.prodRight μ).deriv V z‖ₑ ^ 2 := (measurable_deriv V).eNorm.pow_const 2
  have f1 := (lintegral_marg_sq μ hV.meas hV.sq).1
  have f2 : ∀ᵐ z ∂ν, ∫⁻ p, ‖(τ.prodRight μ).deriv V (p, z)‖ₑ ^ 2 ∂μ ≠ ∞ := by
    have h := hV.en
    rw [← hV.lintegral_deriv, lintegral_prod_symm' _ m2] at h
    filter_upwards [ae_lt_top m2.lintegral_prod_left' h] with z hz using hz.ne
  filter_upwards [h1, hd, h3, f1, f2, hV.marg_deriv μ] with z a1 a2 a3 a4 a5 a6
  have L1 : MemLp (fun p => V (p, z)) 2 μ := memLp_two (hV.meas.comp measurable_prodMk_right) a4
  have L2 : MemLp (fun p => (τ.prodRight μ).deriv V (p, z)) 2 μ :=
    memLp_two ((measurable_deriv V).comp measurable_prodMk_right) a5
  have e1 : ∫⁻ p, ‖(τ.prodRight μ).deriv (fun z => a z.2 • V z) (p, z)‖ₑ ^ 2 ∂μ
      = ∫⁻ p, ‖a' z • V (p, z) + a z • (τ.prodRight μ).deriv V (p, z)‖ₑ ^ 2 ∂μ :=
    lintegral_congr_ae (by filter_upwards [a3] with p hp using by rw [hp])
  have e2 : (∫⁻ p, ‖V (p, z)‖ₑ ^ 2 ∂μ).toReal = Flow.marg μ V z ^ 2 := by
    unfold Flow.marg; rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  have e3 : τ.deriv (fun z => a z * Flow.marg μ V z) z
      = a' z * Flow.marg μ V z + a z * τ.deriv (Flow.marg μ V) z := a1 _ a2
  rw [e1, lintegral_comb_sq μ L1 L2, e2, ← a6.2.1, e3, enorm_real_sq, enorm_real_sq,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  nth_rewrite 2 [← ENNReal.ofReal_toReal a5]
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    ← ENNReal.ofReal_add ?_ (by positivity)]
  · congr 1; ring
  · -- the first term is the square of a norm
    rw [a6.2.1, ← e2]
    by_contra hneg
    have h5 := lintegral_comb_sq μ L1 L2 (a' z) (a z)
    have n1 : ∀ {g : P → E} (hg : MemLp g 2 μ), (∫⁻ p, ‖g p‖ₑ ^ 2 ∂μ).toReal = ‖hg.toLp g‖ ^ 2 := fun hg => by
      rw [← norm_toLp_two hg, ENNReal.toReal_ofReal (sq_nonneg _)]
    have e2 : ∫ p, ⟪V (p, z), (τ.prodRight μ).deriv V (p, z)⟫_ℝ ∂μ = ⟪L1.toLp _, L2.toLp _⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [L1.coeFn_toLp, L2.coeFn_toLp] with p a1 a2
      rw [a1, a2]
    rw [n1 L1, n1 L2, e2] at hneg
    refine hneg ?_
    have h6 := norm_add_sq_real (a' z • L1.toLp _) (a z • L2.toLp _)
    rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs] at h6
    nlinarith [sq_nonneg ‖a' z • L1.toLp _ + a z • L2.toLp _‖]

/-- **Localization of a real function with a parameter.** -/
theorem loc_param {α α' : P × Z → ℝ} (hαm : Measurable α) (hα'm : Measurable α') {r : Z → ℝ} (hr : τ.Reg r)
    (hv : (τ.prodRight μ).Reg fun z => α z * r z.2) (hvp : ∀ p, τ.Reg fun z => α (p, z) * r z)
    (hder : ∀ p, ∀ᵐ z ∂ν, HasDerivAt (fun t => α (p, τ.act t z)) (α' (p, z)) 0)
    (hα2 : ∀ z, ∫⁻ p, ‖α (p, z)‖ₑ ^ 2 ∂μ ≠ ∞) (hα2' : ∀ᵐ z ∂ν, ∫⁻ p, ‖α' (p, z)‖ₑ ^ 2 ∂μ ≠ ∞)
    {a a' : Z → ℝ} (ha0 : ∀ z, 0 ≤ a z) (hr0 : ∀ z, 0 ≤ r z)
    (ha : ∀ z, ENNReal.ofReal (a z ^ 2) = ∫⁻ p, ‖α (p, z)‖ₑ ^ 2 ∂μ)
    (har : τ.Reg fun z => a z * r z) (hd : ∀ᵐ z ∂ν, HasDerivAt (fun t => a (τ.act t z)) (a' z) 0) :
    ∀ᵐ z ∂ν, ∫⁻ p, ‖(τ.prodRight μ).deriv (fun z => α z * r z.2) (p, z)‖ₑ ^ 2 ∂μ
        + ENNReal.ofReal (r z ^ 2) * ‖a' z‖ₑ ^ 2
      = ‖τ.deriv (fun z => a z * r z) z‖ₑ ^ 2 + ENNReal.ofReal (r z ^ 2) * ∫⁻ p, ‖α' (p, z)‖ₑ ^ 2 ∂μ := by
  set v : P × Z → ℝ := fun z => α z * r z.2 with hvdef
  have hmd := measurable_deriv (τ := τ.prodRight μ) v
  -- the derivative of the product
  have h3 : ∀ᵐ z ∂ν, ∀ᵐ p ∂μ, (τ.prodRight μ).deriv v (p, z) = α' (p, z) * r z + α (p, z) * τ.deriv r z := by
    have hm : MeasurableSet {z : P × Z | (τ.prodRight μ).deriv v z = α' z * r z.2 + α z * τ.deriv r z.2} :=
      measurableSet_eq_fun hmd ((hα'm.mul (hr.meas.comp measurable_snd)).add
        (hαm.mul ((measurable_deriv r).comp measurable_snd)))
    have h4 : ∀ᵐ p ∂μ, ∀ᵐ z ∂ν, (τ.prodRight μ).deriv v (p, z) = α' (p, z) * r z + α (p, z) * τ.deriv r z := by
      filter_upwards [hv.slice μ] with p hp
      have h5 := hr.deriv_smul (G := fun z => α (p, z)) (by simpa only [smul_eq_mul] using hvp p)
      filter_upwards [hp.2, h5, hder p] with z a1 a2 a3
      rw [a1]
      exact a2 _ a3
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((Measure.ae_prod_iff_ae_ae hm).2 h4))
  -- the norm
  have hmarg : ∀ z, Flow.marg μ v z = a z * r z := by
    intro z
    unfold Flow.marg
    have : ∫⁻ p, ‖v (p, z)‖ₑ ^ 2 ∂μ = ENNReal.ofReal ((a z * r z) ^ 2) := by
      have e : ∀ p, ‖v (p, z)‖ₑ ^ 2 = ENNReal.ofReal (r z ^ 2) * ‖α (p, z)‖ₑ ^ 2 := fun p => by
        rw [hvdef]; dsimp only; rw [eNorm_mul, mul_pow, enorm_real_sq (r z), mul_comm]
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ha, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; ring
    rw [this, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (mul_nonneg (ha0 z) (hr0 z))]
  have hmarg' : Flow.marg μ v = fun z => a z * r z := funext hmarg
  have h1 := hr.deriv_smul (G := a) (by simpa only [smul_eq_mul] using har)
  have h6 := hv.marg_deriv μ
  rw [hmarg'] at h6
  filter_upwards [h1, hd, h3, hα2', h6, hr.deriv_eq_zero] with z a1 a2 a3 a4 a5 a6
  have L1 : MemLp (fun p => α (p, z)) 2 μ := memLp_two (hαm.comp measurable_prodMk_right) (hα2 z)
  have L2 : MemLp (fun p => α' (p, z)) 2 μ := memLp_two (hα'm.comp measurable_prodMk_right) a4
  have e3 : τ.deriv (fun z => a z * r z) z = a' z * r z + a z * τ.deriv r z := a1 _ a2
  have e0 : (∫⁻ p, ‖α (p, z)‖ₑ ^ 2 ∂μ).toReal = a z ^ 2 := by
    rw [← ha, ENNReal.toReal_ofReal (sq_nonneg _)]
  have e1 : ∫⁻ p, ‖(τ.prodRight μ).deriv v (p, z)‖ₑ ^ 2 ∂μ
      = ∫⁻ p, ‖(r z) • α' (p, z) + (τ.deriv r z) • α (p, z)‖ₑ ^ 2 ∂μ :=
    lintegral_congr_ae (by
      filter_upwards [a3] with p hp
      rw [hp, smul_eq_mul, smul_eq_mul, mul_comm (r z), mul_comm (τ.deriv r z)])
  set I := ∫ p, ⟪α' (p, z), α (p, z)⟫_ℝ ∂μ with hI
  set D := (∫⁻ p, ‖α' (p, z)‖ₑ ^ 2 ∂μ).toReal with hD
  have i1 : Integrable (fun p => ⟪α' (p, z), α (p, z)⟫_ℝ) μ := by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (L2.toLp _) (L1.toLp _)).congr ?_
    filter_upwards [L1.coeFn_toLp, L2.coeFn_toLp] with p b1 b2
    rw [b1, b2]
  have i2 : Integrable (fun p => α (p, z) ^ 2) μ := L1.integrable_sq
  have e2 : ∫ p, α (p, z) ^ 2 ∂μ = a z ^ 2 := by
    rw [← e0, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (Measurable.aestronglyMeasurable (by
        have : Measurable fun p => α (p, z) := hαm.comp measurable_prodMk_right
        exact this.pow_const 2))]
    congr 1
    exact lintegral_congr fun p => (enorm_real_sq _).symm
  -- the derivative of `a²`
  have e4 : r z ^ 2 * I = r z ^ 2 * (a z * a' z) := by
    have e5 := a5.2.1
    rw [e3] at e5
    have e6 : ∫ p, ⟪v (p, z), (τ.prodRight μ).deriv v (p, z)⟫_ℝ ∂μ
        = r z ^ 2 * I + r z * τ.deriv r z * a z ^ 2 := by
      rw [hI, ← e2, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
      refine integral_congr_ae ?_
      filter_upwards [a3] with p hp
      rw [hp, RCLike.inner_apply, RCLike.inner_apply, hvdef]
      simp only [conj_trivial]
      ring
    rw [e6] at e5
    nlinarith
  have e7 : r z * τ.deriv r z * I = r z * τ.deriv r z * (a z * a' z) := by
    by_cases h0 : r z = 0
    · rw [h0]; ring
    · have := mul_left_cancel₀ (pow_ne_zero 2 h0) e4
      rw [this]
  rw [e1, lintegral_comb_sq μ L2 L1, ← hI, ← hD, e0, e3, enorm_real_sq, enorm_real_sq,
    ← ENNReal.ofReal_toReal a4, ← hD, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  have e8 : r z ^ 2 * D + 2 * r z * τ.deriv r z * I + τ.deriv r z ^ 2 * a z ^ 2 + r z ^ 2 * a' z ^ 2
      = (a' z * r z + a z * τ.deriv r z) ^ 2 + r z ^ 2 * D := by linear_combination 2 * e7
  have n1 : ∀ {g : P → ℝ} (hg : MemLp g 2 μ), (∫⁻ p, ‖g p‖ₑ ^ 2 ∂μ).toReal = ‖hg.toLp g‖ ^ 2 := fun hg => by
    rw [← norm_toLp_two hg, ENNReal.toReal_ofReal (sq_nonneg _)]
  have n2 : I = ⟪L2.toLp _, L1.toLp _⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [L1.coeFn_toLp, L2.coeFn_toLp] with p a1 a2
    rw [a1, a2]
  have h6 := norm_add_sq_real (r z • L2.toLp _) (τ.deriv r z • L1.toLp _)
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, ← n2, ← n1 L1, ← n1 L2, ← hD, e0] at h6
  have h7 : 0 ≤ r z ^ 2 * D + 2 * r z * τ.deriv r z * I + τ.deriv r z ^ 2 * a z ^ 2 := by
    have h8 := sq_nonneg ‖r z • L2.toLp _ + τ.deriv r z • L1.toLp _‖
    rw [h6] at h8
    linarith
  rw [← e8, ENNReal.ofReal_add h7 (by positivity)]

end Flow

end GCOT
