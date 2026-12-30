import Mathlib

/-!
# Kinetic energy along a measure-preserving flow

For a one-parameter group `τ` of measure-preserving maps of a measure space `(Z, ν)` (in the
applications: the translation of one particle in one coordinate direction) and a measurable function
`f`, the *energy of `f` along `τ`* is

  `τ.energy f = sup_k 4^k ∫ ‖f (τ_{2^{-k}} z) - f z‖² dν(z)`,

the supremum (= limit, see `Flow.tendsto_quot`) of the squared difference quotients.
For translations of `ℝ^m` this is the classical characterization of `∫ |∂_τ f|²` for `f ∈ H¹`,
and it is `+∞` if `f ∈ L²` has no square-integrable weak derivative in the direction of `τ`.

The main results are
* `Flow.energy_marg_le`: the Hoffmann-Ostenhof inequality in abstract form;
* `Flow.sum_energy_mul_le`: the IMS localization formula (as an inequality).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- The dyadic steps `2^{-k}`. -/
noncomputable def step (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

lemma step_pos (k : ℕ) : 0 < step k := by unfold step; positivity

lemma step_succ (k : ℕ) : step k = step (k + 1) + step (k + 1) := by
  unfold step; rw [pow_succ]; ring

lemma tendsto_step : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma step_sq_mul (k : ℕ) : (4 : ℝ) ^ k * step k ^ 2 = 1 := by
  unfold step
  rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num

/-- A measure-preserving one-parameter group. -/
structure Flow (Z : Type*) [MeasurableSpace Z] (ν : Measure Z) where
  /-- the action -/
  act : ℝ → Z → Z
  act_zero : ∀ z, act 0 z = z
  act_add : ∀ s t z, act (s + t) z = act s (act t z)
  mp : ∀ t, MeasurePreserving (act t) ν ν

namespace Flow

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} (τ : Flow Z ν)
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

lemma act_neg_act (t : ℝ) (z : Z) : τ.act (-t) (τ.act t z) = z := by
  rw [← τ.act_add, neg_add_cancel, τ.act_zero]

lemma act_act_neg (t : ℝ) (z : Z) : τ.act t (τ.act (-t) z) = z := by
  rw [← τ.act_add, add_neg_cancel, τ.act_zero]

/-- Squared `L²` norm of the increment. -/
noncomputable def incr (f : Z → E) (h : ℝ) : ℝ≥0∞ := ∫⁻ z, ‖f (τ.act h z) - f z‖ₑ ^ 2 ∂ν

/-- Squared difference quotient at the step `2^{-k}`. -/
noncomputable def quot (f : Z → E) (k : ℕ) : ℝ≥0∞ := 4 ^ k * τ.incr f (step k)

/-- Energy of `f` along the flow. -/
noncomputable def energy (f : Z → E) : ℝ≥0∞ := ⨆ k, τ.quot f k

lemma enorm_add_sq_le (a b : E) : ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h1 : ‖a + b‖ₑ ^ 2 ≤ (‖a‖ₑ + ‖b‖ₑ) ^ 2 := by
    gcongr; exact eNorm_add_le a b
  refine h1.trans ?_
  have := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖a‖ₑ ‖b‖ₑ (p := 2) (by norm_num)
  have h2 : (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) = 2 := by norm_num
  rw [h2] at this
  simpa [ENNReal.rpow_two] using this

lemma incr_two_le [SecondCountableTopology E] {f : Z → E} (hf : Measurable f) (h : ℝ) :
    τ.incr f (h + h) ≤ 4 * τ.incr f h := by
  unfold incr
  have hm : ∀ t, Measurable (τ.act t) := fun t => (τ.mp t).measurable
  have hF : Measurable fun z => ‖f (τ.act h z) - f z‖ₑ ^ 2 :=
    ((hf.comp (hm h)).sub hf).eNorm.pow_const 2
  calc ∫⁻ z, ‖f (τ.act (h + h) z) - f z‖ₑ ^ 2 ∂ν
      ≤ ∫⁻ z, 2 * (‖f (τ.act h (τ.act h z)) - f (τ.act h z)‖ₑ ^ 2
          + ‖f (τ.act h z) - f z‖ₑ ^ 2) ∂ν := by
        refine lintegral_mono fun z => ?_
        rw [τ.act_add]
        have := enorm_add_sq_le (f (τ.act h (τ.act h z)) - f (τ.act h z)) (f (τ.act h z) - f z)
        simpa using this
    _ = 2 * ((∫⁻ z, ‖f (τ.act h (τ.act h z)) - f (τ.act h z)‖ₑ ^ 2 ∂ν)
          + ∫⁻ z, ‖f (τ.act h z) - f z‖ₑ ^ 2 ∂ν) := by
        have hF' : Measurable fun z => ‖f (τ.act h (τ.act h z)) - f (τ.act h z)‖ₑ ^ 2 :=
          hF.comp (hm h)
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_right _ hF]
    _ = 4 * ∫⁻ z, ‖f (τ.act h z) - f z‖ₑ ^ 2 ∂ν := by
        have := (τ.mp h).lintegral_comp hF
        rw [this, ← two_mul, ← mul_assoc]; norm_num

lemma quot_mono [SecondCountableTopology E] {f : Z → E} (hf : Measurable f) :
    Monotone (τ.quot f) := by
  refine monotone_nat_of_le_succ fun k => ?_
  unfold quot
  rw [step_succ k, pow_succ, mul_assoc]
  gcongr
  exact τ.incr_two_le hf _

/-- The energy is the limit of the squared difference quotients. -/
lemma tendsto_quot [SecondCountableTopology E] {f : Z → E} (hf : Measurable f) :
    Tendsto (τ.quot f) atTop (𝓝 (τ.energy f)) :=
  tendsto_atTop_iSup (τ.quot_mono hf)

lemma quot_le_energy (f : Z → E) (k : ℕ) : τ.quot f k ≤ τ.energy f := le_iSup (τ.quot f) k

lemma energy_congr_ae {f g : Z → E} (h : f =ᵐ[ν] g) : τ.energy f = τ.energy g := by
  unfold energy quot incr
  congr 1; ext k; congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [h, (τ.mp (step k)).quasiMeasurePreserving.ae h] with z h1 h2
  rw [h1, h2]

@[simp] lemma energy_zero : τ.energy (fun _ => (0 : E)) = 0 := by
  simp [energy, quot, incr]

/-- Scaling by a constant. -/
lemma energy_const_mul (c : ℂ) (f : Z → ℂ) :
    τ.energy (fun z => c * f z) = ‖c‖ₑ ^ 2 * τ.energy f := by
  unfold energy
  rw [ENNReal.mul_iSup]
  congr 1; ext k
  unfold quot incr
  have : ∀ z, ‖c * f (τ.act (step k) z) - c * f z‖ₑ ^ 2
      = ‖c‖ₑ ^ 2 * ‖f (τ.act (step k) z) - f z‖ₑ ^ 2 := by
    intro z; rw [← mul_sub, eNorm_mul, mul_pow]
  simp_rw [this]
  rw [lintegral_const_mul' _ _ (by simp)]
  ring

/-- Invariance of the energy under a measure-preserving conjugation of flows. -/
lemma energy_comp {Z' : Type*} [MeasurableSpace Z'] {ν' : Measure Z'} (τ' : Flow Z' ν')
    {e : Z' → Z} (he : MeasurePreserving e ν' ν) (hc : ∀ t z, e (τ'.act t z) = τ.act t (e z))
    [SecondCountableTopology E] {f : Z → E} (hf : Measurable f) :
    τ'.energy (f ∘ e) = τ.energy f := by
  unfold energy quot incr
  congr 1; ext k; congr 1
  have hm : Measurable fun z => ‖f (τ.act (step k) z) - f z‖ₑ ^ 2 :=
    ((hf.comp (τ.mp _).measurable).sub hf).eNorm.pow_const 2
  rw [← he.lintegral_comp hm]
  simp [Function.comp, hc]

/-! ### The IMS formula -/

/-- Pointwise identity behind the IMS formula. -/
lemma sum_norm_sq_sub_le {A : Type*} [Fintype A] (u v : A → ℝ) (hu : ∑ a, u a ^ 2 = 1)
    (hv : ∑ a, v a ^ 2 = 1) (x y : ℂ) :
    ∑ a, ‖(u a : ℂ) * x - (v a : ℂ) * y‖ ^ 2
      ≤ ‖x - y‖ ^ 2 + (1 / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) * ∑ a, (u a - v a) ^ 2 := by
  set R : ℝ := x.re * y.re + x.im * y.im with hR
  set P : ℝ := ∑ a, u a * v a with hP
  have e1 : ∀ a, ‖(u a : ℂ) * x - (v a : ℂ) * y‖ ^ 2
      = u a ^ 2 * ‖x‖ ^ 2 + v a ^ 2 * ‖y‖ ^ 2 - 2 * R * (u a * v a) := by
    intro a
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hR]
    ring
  have e2 : ∑ a, ‖(u a : ℂ) * x - (v a : ℂ) * y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * R * P := by
    simp_rw [e1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, hu, hv, one_mul, one_mul]
  have e3 : ∑ a, (u a - v a) ^ 2 = 2 - 2 * P := by
    have : ∀ a, (u a - v a) ^ 2 = u a ^ 2 + v a ^ 2 - 2 * (u a * v a) := fun a => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hu, hv]; ring
  have e4 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * R := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hR]; ring
  have e5 : R ≤ (1 / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, hR]
    nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.im - y.im)]
  have e6 : 0 ≤ 2 - 2 * P := by rw [← e3]; positivity
  rw [e2, e3, e4]
  nlinarith [mul_le_mul_of_nonneg_right e5 e6]

lemma enorm_sq_eq_ofReal {F : Type*} [NormedAddCommGroup F] (x : F) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

lemma sum_enorm_sq_sub_le {A : Type*} [Fintype A] (u v : A → ℝ) (hu : ∑ a, u a ^ 2 = 1)
    (hv : ∑ a, v a ^ 2 = 1) (x y : ℂ) :
    ∑ a, ‖(u a : ℂ) * x - (v a : ℂ) * y‖ₑ ^ 2
      ≤ ‖x - y‖ₑ ^ 2 + 2⁻¹ * ((∑ a, ‖u a - v a‖ₑ ^ 2) * ‖x‖ₑ ^ 2)
        + 2⁻¹ * ((∑ a, ‖u a - v a‖ₑ ^ 2) * ‖y‖ₑ ^ 2) := by
  have h := sum_norm_sq_sub_le u v hu hv x y
  have e : ∀ a, ‖u a - v a‖ₑ ^ 2 = ENNReal.ofReal ((u a - v a) ^ 2) := by
    intro a; rw [enorm_sq_eq_ofReal]; simp
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  simp_rw [e, enorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), h2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
  ring

/-- **Kinetic energy of a family of functions which is rotated along the flow**: if the increments of
`(V a)` are bounded by those of `(W b)` up to an error `D |W|²`, then the energies are compared with
the error `∫ S |W|²`, where `S` is the limit of the difference quotients `4^k D k`. -/
theorem sum_energy_le_of_sq {A B : Type*} [Fintype A] [Fintype B] {V : A → Z → ℂ} {W : B → Z → ℂ}
    (hV : ∀ a, Measurable (V a)) (hW : ∀ b, Measurable (W b))
    (hW2 : ∫⁻ z, ∑ b, ‖W b z‖ₑ ^ 2 ∂ν ≠ ∞) {D : ℕ → Z → ℝ≥0∞} (hDm : ∀ k, Measurable (D k))
    {S : Z → ℝ≥0∞} {C : ℝ≥0}
    (h : ∀ k z, ∑ a, ‖V a (τ.act (step k) z) - V a z‖ₑ ^ 2
      ≤ ∑ b, ‖W b (τ.act (step k) z) - W b z‖ₑ ^ 2
        + 2⁻¹ * (D k z * ∑ b, ‖W b (τ.act (step k) z)‖ₑ ^ 2)
        + 2⁻¹ * (D k z * ∑ b, ‖W b z‖ₑ ^ 2))
    (hC : ∀ k z, 4 ^ k * D k z ≤ C)
    (hS : ∀ᵐ z ∂ν, limsup (fun k => 4 ^ k * D k z) atTop ≤ S z)
    (hS' : ∀ᵐ z ∂ν, limsup (fun k => 4 ^ k * D k (τ.act (-step k) z)) atTop ≤ S z) :
    ∑ a, τ.energy (V a) ≤ ∑ b, τ.energy (W b) + ∫⁻ z, S z * ∑ b, ‖W b z‖ₑ ^ 2 ∂ν := by
  have hact : ∀ t, Measurable (τ.act t) := fun t => (τ.mp t).measurable
  set N : Z → ℝ≥0∞ := fun z => ∑ b, ‖W b z‖ₑ ^ 2 with hN
  have hf2m : Measurable N := Finset.measurable_fun_sum _ fun b _ => (hW b).eNorm.pow_const 2
  set D' : ℕ → Z → ℝ≥0∞ := fun k z => D k (τ.act (-step k) z) with hD'
  have hDm' : ∀ k, Measurable (D' k) := fun k => (hDm k).comp (hact _)
  -- bound at each step
  have key : ∀ k, ∑ a, τ.quot (V a) k
      ≤ ∑ b, τ.energy (W b) + 2⁻¹ * (∫⁻ z, 4 ^ k * D' k z * N z ∂ν)
        + 2⁻¹ * ∫⁻ z, 4 ^ k * D k z * N z ∂ν := by
    intro k
    have hWi : ∀ b, Measurable fun z => ‖W b (τ.act (step k) z) - W b z‖ₑ ^ 2 := fun b =>
      (((hW b).comp (hact _)).sub (hW b)).eNorm.pow_const 2
    have hVi : ∀ a, Measurable fun z => ‖V a (τ.act (step k) z) - V a z‖ₑ ^ 2 := fun a =>
      (((hV a).comp (hact _)).sub (hV a)).eNorm.pow_const 2
    have m1 : Measurable fun z => D k z * N (τ.act (step k) z) :=
      (hDm k).fun_mul (hf2m.comp (hact _))
    have m2 : Measurable fun z => D k z * N z := (hDm k).fun_mul hf2m
    have h1 : ∑ a, τ.incr (V a) (step k)
        ≤ ∑ b, τ.incr (W b) (step k) + 2⁻¹ * (∫⁻ z, D k z * N (τ.act (step k) z) ∂ν)
          + 2⁻¹ * ∫⁻ z, D k z * N z ∂ν := by
      unfold incr
      rw [← lintegral_finsetSum _ fun a _ => hVi a, ← lintegral_finsetSum _ fun b _ => hWi b,
        ← lintegral_const_mul _ m1, ← lintegral_const_mul _ m2,
        ← lintegral_add_left (Finset.measurable_fun_sum _ fun b _ => hWi b),
        ← lintegral_add_right _ (m2.const_mul _)]
      exact lintegral_mono fun z => h k z
    have h2 : ∫⁻ z, D k z * N (τ.act (step k) z) ∂ν = ∫⁻ z, D' k z * N z ∂ν := by
      rw [← (τ.mp (step k)).lintegral_comp ((hDm' k).fun_mul hf2m)]
      refine lintegral_congr fun z => ?_
      simp [hD', act_neg_act]
    have h3 : ∑ a, τ.quot (V a) k = 4 ^ k * ∑ a, τ.incr (V a) (step k) := by
      rw [Finset.mul_sum]; rfl
    have h4 : 4 ^ k * ∑ b, τ.incr (W b) (step k) ≤ ∑ b, τ.energy (W b) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => τ.quot_le_energy (W b) k
    rw [h3]
    refine (mul_le_mul_right h1 (4 ^ k)).trans ?_
    rw [h2, mul_add, mul_add]
    refine add_le_add (add_le_add h4 (le_of_eq ?_)) (le_of_eq ?_)
    · simp_rw [mul_assoc]
      rw [lintegral_const_mul _ ((hDm' k).fun_mul hf2m)]; ring
    · simp_rw [mul_assoc]
      rw [lintegral_const_mul _ m2]; ring
  -- limits of the error terms, by the reverse Fatou lemma
  have hCf : ∫⁻ z, (C : ℝ≥0∞) * N z ∂ν ≠ ∞ := by
    rw [lintegral_const_mul _ hf2m]; exact ENNReal.mul_ne_top (by simp) hW2
  have hC' : ∀ k z, 4 ^ k * D' k z ≤ C := fun k z => hC k _
  have lim1 : limsup (fun k => ∫⁻ z, 4 ^ k * D k z * N z ∂ν) atTop ≤ ∫⁻ z, S z * N z ∂ν := by
    refine (limsup_lintegral_le (fun z => (C : ℝ≥0∞) * N z)
      (fun k => ((hDm k).const_mul _).fun_mul hf2m)
      (fun k => Eventually.of_forall fun z => mul_le_mul_left (hC k z) _) hCf).trans ?_
    refine lintegral_mono_ae ?_
    filter_upwards [hS, ae_lt_top hf2m hW2] with z hz hz2
    rw [ENNReal.limsup_mul_const_of_ne_top hz2.ne, mul_comm]
    exact mul_le_mul_left hz _
  have lim2 : limsup (fun k => ∫⁻ z, 4 ^ k * D' k z * N z ∂ν) atTop ≤ ∫⁻ z, S z * N z ∂ν := by
    refine (limsup_lintegral_le (fun z => (C : ℝ≥0∞) * N z)
      (fun k => ((hDm' k).const_mul _).fun_mul hf2m)
      (fun k => Eventually.of_forall fun z => mul_le_mul_left (hC' k z) _) hCf).trans ?_
    refine lintegral_mono_ae ?_
    filter_upwards [hS', ae_lt_top hf2m hW2] with z hz hz2
    rw [ENNReal.limsup_mul_const_of_ne_top hz2.ne, mul_comm]
    exact mul_le_mul_left hz _
  -- conclusion
  have hT : Tendsto (fun k => ∑ a, τ.quot (V a) k) atTop (𝓝 (∑ a, τ.energy (V a))) :=
    tendsto_finsetSum _ fun a _ => τ.tendsto_quot (hV a)
  rw [← hT.limsup_eq]
  set I := ∫⁻ z, S z * N z ∂ν with hI
  set T := ∑ b, τ.energy (W b) with hTd
  have half : (2⁻¹ : ℝ≥0∞) * I + 2⁻¹ * I = I := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  calc limsup (fun k => ∑ a, τ.quot (V a) k) atTop
      ≤ limsup (fun k => (T + 2⁻¹ * (∫⁻ z, 4 ^ k * D' k z * N z ∂ν))
        + 2⁻¹ * ∫⁻ z, 4 ^ k * D k z * N z ∂ν) atTop :=
        limsup_le_limsup (Eventually.of_forall key)
    _ ≤ limsup (fun k => T + 2⁻¹ * (∫⁻ z, 4 ^ k * D' k z * N z ∂ν)) atTop
        + limsup (fun k => 2⁻¹ * ∫⁻ z, 4 ^ k * D k z * N z ∂ν) atTop :=
        ENNReal.limsup_add_le _ _
    _ ≤ (limsup (fun _ : ℕ => T) atTop
          + limsup (fun k => 2⁻¹ * (∫⁻ z, 4 ^ k * D' k z * N z ∂ν)) atTop)
        + limsup (fun k => 2⁻¹ * ∫⁻ z, 4 ^ k * D k z * N z ∂ν) atTop := by
        gcongr; exact ENNReal.limsup_add_le _ _
    _ ≤ (T + 2⁻¹ * I) + 2⁻¹ * I := by
        rw [limsup_const, ENNReal.limsup_const_mul_of_ne_top (by simp),
          ENNReal.limsup_const_mul_of_ne_top (by simp)]
        gcongr
    _ = T + I := by rw [add_assoc, half]

/-- **IMS localization formula** (inequality). If `∑ₐ Gₐ² = 1` and `S` bounds the squared speed
of `(Gₐ)` along the flow, then localizing `f` with the `Gₐ` costs at most `∫ S |f|²`. -/
theorem sum_energy_mul_le {A : Type*} [Fintype A] {G : A → Z → ℝ} (hGm : ∀ a, Measurable (G a))
    (hG : ∀ z, ∑ a, G a z ^ 2 = 1) {f : Z → ℂ} (hf : Measurable f)
    (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν ≠ ∞) {S : Z → ℝ≥0∞} {C : ℝ≥0}
    (hC : ∀ k z, 4 ^ k * ∑ a, ‖G a (τ.act (step k) z) - G a z‖ₑ ^ 2 ≤ C)
    (hS : ∀ᵐ z ∂ν, limsup (fun k => 4 ^ k * ∑ a, ‖G a (τ.act (step k) z) - G a z‖ₑ ^ 2) atTop
      ≤ S z)
    (hS' : ∀ᵐ z ∂ν, limsup (fun k => 4 ^ k * ∑ a, ‖G a z - G a (τ.act (-step k) z)‖ₑ ^ 2) atTop
      ≤ S z) :
    ∑ a, τ.energy (fun z => (G a z : ℂ) * f z) ≤ τ.energy f + ∫⁻ z, S z * ‖f z‖ₑ ^ 2 ∂ν := by
  have hact : ∀ t, Measurable (τ.act t) := fun t => (τ.mp t).measurable
  have key := τ.sum_energy_le_of_sq (V := fun a z => (G a z : ℂ) * f z)
    (W := fun (_ : Unit) => f)
    (D := fun k z => ∑ a, ‖G a (τ.act (step k) z) - G a z‖ₑ ^ 2) (S := S) (C := C)
    (fun a => (Complex.measurable_ofReal.comp (hGm a)).mul hf) (fun _ => hf) (by simpa using hf2)
    (fun k => Finset.measurable_fun_sum _ fun a _ =>
      (((hGm a).comp (hact _)).sub (hGm a)).eNorm.pow_const 2)
    (fun k z => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      exact sum_enorm_sq_sub_le _ _ (hG _) (hG _) _ _)
    hC hS (by simpa only [act_act_neg] using hS')
  simpa using key

/-! ### Products and marginals -/

/-- The flow acting on the second factor of a product. -/
def prodRight {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ] [SFinite ν] :
    Flow (P × Z) (μ.prod ν) where
  act t z := (z.1, τ.act t z.2)
  act_zero z := by simp [τ.act_zero]
  act_add s t z := by simp [τ.act_add]
  mp t := (MeasurePreserving.id μ).prod (τ.mp t)

/-- `L²` norm of `f (·, z)` in the first variable. -/
noncomputable def marg {P : Type*} [MeasurableSpace P] (μ : Measure P) (f : P × Z → E) (z : Z) :
    ℝ := Real.sqrt (∫⁻ p, ‖f (p, z)‖ₑ ^ 2 ∂μ).toReal

lemma eLpNorm_two_eq {P : Type*} [MeasurableSpace P] {μ : Measure P} {g : P → E}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ = (∫⁻ p, ‖g p‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]
  simp

lemma eLpNorm_two_sq {P : Type*} [MeasurableSpace P] {μ : Measure P} {g : P → E}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ p, ‖g p‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_two_eq hg, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

lemma marg_eq {P : Type*} [MeasurableSpace P] (μ : Measure P) (f : P × Z → E) (z : Z)
    (hf : AEStronglyMeasurable (fun p => f (p, z)) μ) :
    marg μ f z = (eLpNorm (fun p => f (p, z)) 2 μ).toReal := by
  rw [marg, eLpNorm_two_eq hf, Real.sqrt_eq_rpow, ENNReal.toReal_rpow]

lemma enorm_marg_sq {P : Type*} [MeasurableSpace P] (μ : Measure P) (f : P × Z → E) (z : Z)
    (h : ∫⁻ p, ‖f (p, z)‖ₑ ^ 2 ∂μ ≠ ∞) :
    ‖marg μ f z‖ₑ ^ 2 = ∫⁻ p, ‖f (p, z)‖ₑ ^ 2 ∂μ := by
  rw [enorm_sq_eq_ofReal, marg, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h]

lemma measurable_marg {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    {f : P × Z → E} (hf : Measurable f) : Measurable (marg μ f) := by
  unfold marg
  have : Measurable fun z => ∫⁻ p, ‖f (p, z)‖ₑ ^ 2 ∂μ :=
    Measurable.lintegral_prod_left' (f := fun x : P × Z => ‖f x‖ₑ ^ 2) (hf.eNorm.pow_const 2)
  exact this.ennreal_toReal.sqrt

/-- **Hoffmann-Ostenhof inequality**, abstract form: taking the `L²` norm over some of the
variables decreases the energy. -/
theorem energy_marg_le [SecondCountableTopology E] {P : Type*} [MeasurableSpace P] (μ : Measure P)
    [SFinite μ] [SFinite ν] {f : P × Z → E} (hf : Measurable f)
    (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞) :
    τ.energy (marg μ f) ≤ (τ.prodRight μ).energy f := by
  have hfin : ∀ᵐ z ∂ν, ∫⁻ p, ‖f (p, z)‖ₑ ^ 2 ∂μ ≠ ∞ := by
    have hm : Measurable fun x : P × Z => ‖f x‖ₑ ^ 2 := hf.eNorm.pow_const 2
    rw [lintegral_prod_symm' _ hm] at hf2
    filter_upwards [ae_lt_top (hm.lintegral_prod_left') hf2] with z hz using hz.ne
  refine iSup_mono fun k => ?_
  unfold quot incr
  gcongr
  have hd : Measurable fun x : P × Z =>
      ‖f ((τ.prodRight μ).act (step k) x) - f x‖ₑ ^ 2 :=
    ((hf.comp ((τ.prodRight μ).mp _).measurable).sub hf).eNorm.pow_const 2
  rw [lintegral_prod_symm' _ hd]
  refine lintegral_mono_ae ?_
  filter_upwards [hfin, (τ.mp (step k)).quasiMeasurePreserving.ae hfin] with z h1 h2
  have hsec : ∀ z, AEStronglyMeasurable (fun p => f (p, z)) μ := fun z =>
    (hf.comp measurable_prodMk_right).aestronglyMeasurable
  have key : ‖marg μ f (τ.act (step k) z) - marg μ f z‖ₑ
      ≤ eLpNorm (fun p => f (p, τ.act (step k) z) - f (p, z)) 2 μ := by
    have l2 : ∀ z, ∫⁻ p, ‖f (p, z)‖ₑ ^ 2 ∂μ ≠ ∞ → eLpNorm (fun p => f (p, z)) 2 μ ≠ ∞ := by
      intro z hz
      rw [eLpNorm_two_eq (hsec z)]
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hz
    have f1 := l2 _ h1
    have f2 := l2 _ h2
    have m1 := hsec z
    have m2 := hsec (τ.act (step k) z)
    rw [marg_eq _ _ _ m1, marg_eq _ _ _ m2]
    set a := (fun p => f (p, τ.act (step k) z))
    set b := (fun p => f (p, z))
    have t1 : eLpNorm a 2 μ ≤ eLpNorm (a - b) 2 μ + eLpNorm b 2 μ := by
      simpa using eLpNorm_add_le (f := a - b) (g := b) (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have t2 : eLpNorm b 2 μ ≤ eLpNorm (a - b) 2 μ + eLpNorm a 2 μ := by
      have := eLpNorm_add_le (f := b - a) (g := a) (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      rw [eLpNorm_sub_comm] at this
      simpa using this
    have f3 : eLpNorm (a - b) 2 μ ≠ ∞ :=
      ((eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_lt
        (ENNReal.add_lt_top.2 ⟨f2.lt_top, f1.lt_top⟩)).ne
    have g1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f3, f1⟩) t1
    have g2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f3, f2⟩) t2
    rw [ENNReal.toReal_add f3 f1] at g1
    rw [ENNReal.toReal_add f3 f2] at g2
    change _ ≤ eLpNorm (a - b) 2 μ
    rw [← ENNReal.ofReal_toReal f3, ← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, by linarith⟩)
  calc ‖marg μ f (τ.act (step k) z) - marg μ f z‖ₑ ^ 2
      ≤ eLpNorm (fun p => f (p, τ.act (step k) z) - f (p, z)) 2 μ ^ 2 := by gcongr
    _ = ∫⁻ p, ‖f (p, τ.act (step k) z) - f (p, z)‖ₑ ^ 2 ∂μ := by
      exact eLpNorm_two_sq ((hsec _).sub (hsec _))

end Flow
end GCOT
