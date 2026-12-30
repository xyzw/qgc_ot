import GCOT.SmallLoc
import GCOT.BL
import GCOT.Deriv

/-!
# Multiplication operators: an exact formula for the kinetic energy

If `∑ₐ pₐ Fₐ² = G²` for bounded Lipschitz functions of the positions, then
`∑ₐ pₐ |∇(Fₐ f)|² + |∇G|² |f|² = |∇(G f)|² + ∑ₐ pₐ |∇Fₐ|² |f|²` (`kinOne_polarize`). All the other formulas for the energy of
multiplication operators (the IMS formula, the ground state substitution) follow from this one.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

namespace Flow

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The pointwise identity. -/
lemma polarize_pt {A : Type*} [Fintype A] {p F F' : A → ℝ} {G G' : ℝ} (hp : ∀ a, 0 ≤ p a)
    (h : ∑ a, p a * F a ^ 2 = G ^ 2) (h' : ∑ a, p a * (F a * F' a) = G * G') (x y : E) :
    ∑ a, ENNReal.ofReal (p a) * ‖F' a • x + F a • y‖ₑ ^ 2 + ‖G'‖ₑ ^ 2 * ‖x‖ₑ ^ 2
      = ‖G' • x + G • y‖ₑ ^ 2 + ∑ a, ENNReal.ofReal (p a) * (‖F' a‖ₑ ^ 2 * ‖x‖ₑ ^ 2) := by
  have e : ∀ a b : ℝ, ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * (b * a) * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    intro a b
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  simp only [enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]
  have e1 : ∀ a, ENNReal.ofReal (p a) * ENNReal.ofReal (‖F' a • x + F a • y‖ ^ 2)
      = ENNReal.ofReal (p a * ‖F' a • x + F a • y‖ ^ 2) := fun a => (ENNReal.ofReal_mul (hp a)).symm
  have e2 : ∀ a, ENNReal.ofReal (p a) * (ENNReal.ofReal (F' a ^ 2) * ENNReal.ofReal (‖x‖ ^ 2))
      = ENNReal.ofReal (p a * (F' a ^ 2 * ‖x‖ ^ 2)) := fun a => by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (hp a)]
  simp only [e1, e2]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (hp a) (sq_nonneg _)),
    ← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (hp a) (by positivity)),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (Finset.sum_nonneg fun a _ =>
      mul_nonneg (hp a) (sq_nonneg _)) (by positivity), ← ENNReal.ofReal_add (sq_nonneg _)
      (Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (by positivity))]
  congr 1
  simp only [e]
  have s1 : ∑ a, p a * (F' a ^ 2 * ‖x‖ ^ 2 + 2 * (F a * F' a) * ⟪x, y⟫_ℝ + F a ^ 2 * ‖y‖ ^ 2)
      = ∑ a, p a * (F' a ^ 2 * ‖x‖ ^ 2) + 2 * (∑ a, p a * (F a * F' a)) * ⟪x, y⟫_ℝ
        + (∑ a, p a * F a ^ 2) * ‖y‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [s1, h, h']
  ring

/-- The derivatives of two families with the same sum of squares. -/
lemma polarize_deriv {A : Type*} [Fintype A] {p : A → ℝ} {F : A → ℝ → ℝ} {F' : A → ℝ} {G : ℝ → ℝ} {G' : ℝ}
    (hF : ∀ a, HasDerivAt (F a) (F' a) 0) (hG : HasDerivAt G G' 0) (h : ∀ t, ∑ a, p a * F a t ^ 2 = G t ^ 2) :
    ∑ a, p a * (F a 0 * F' a) = G 0 * G' := by
  have h1 : HasDerivAt (fun t => ∑ a, p a * F a t ^ 2) (∑ a, p a * (2 * F a 0 * F' a)) 0 := by
    refine HasDerivAt.fun_sum fun a _ => ?_
    have := ((hF a).fun_pow 2).const_mul (p a)
    simpa using this
  have h2 : HasDerivAt (fun t => G t ^ 2) (2 * G 0 * G') 0 := by simpa using hG.fun_pow 2
  simp only [h] at h1
  have h3 := h1.unique h2
  have h4 : ∑ a, p a * (2 * F a 0 * F' a) = 2 * ∑ a, p a * (F a 0 * F' a) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [h4] at h3
  linarith

/-- The formula for one flow. -/
theorem polarize {f : Z → E} (hf : τ.Reg f) {A : Type*} [Fintype A] {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    {F F' : A → Z → ℝ} {G G' : Z → ℝ} (hF : ∀ a, τ.Reg fun z => F a z • f z) (hG : τ.Reg fun z => G z • f z)
    (hFm : ∀ a, Measurable (F' a)) (hGm : Measurable G')
    (hF' : ∀ᵐ z ∂ν, ∀ a, HasDerivAt (fun t => F a (τ.act t z)) (F' a z) 0)
    (hG' : ∀ᵐ z ∂ν, HasDerivAt (fun t => G (τ.act t z)) (G' z) 0)
    (h : ∀ z, ∑ a, p a * F a z ^ 2 = G z ^ 2) :
    ∑ a, ENNReal.ofReal (p a) * τ.energy (fun z => F a z • f z) + ∫⁻ z, ‖G' z‖ₑ ^ 2 * ‖f z‖ₑ ^ 2 ∂ν
      = τ.energy (fun z => G z • f z) + ∑ a, ENNReal.ofReal (p a) * ∫⁻ z, ‖F' a z‖ₑ ^ 2 * ‖f z‖ₑ ^ 2 ∂ν := by
  have mf : Measurable fun z => ‖f z‖ₑ ^ 2 := hf.meas.eNorm.pow_const 2
  have mF : ∀ a, Measurable fun z => ‖F' a z‖ₑ ^ 2 * ‖f z‖ₑ ^ 2 := fun a => ((hFm a).eNorm.pow_const 2).mul mf
  have mG : Measurable fun z => ‖G' z‖ₑ ^ 2 * ‖f z‖ₑ ^ 2 := (hGm.eNorm.pow_const 2).mul mf
  have mD : ∀ g : Z → E, Measurable fun z => ‖τ.deriv g z‖ₑ ^ 2 := fun g => (measurable_deriv g).eNorm.pow_const 2
  have e1 : ∀ a, ENNReal.ofReal (p a) * τ.energy (fun z => F a z • f z)
      = ∫⁻ z, ENNReal.ofReal (p a) * ‖τ.deriv (fun z => F a z • f z) z‖ₑ ^ 2 ∂ν := fun a => by
    rw [lintegral_const_mul _ (mD _), (hF a).lintegral_deriv]
  have e2 : ∀ a, ENNReal.ofReal (p a) * ∫⁻ z, ‖F' a z‖ₑ ^ 2 * ‖f z‖ₑ ^ 2 ∂ν
      = ∫⁻ z, ENNReal.ofReal (p a) * (‖F' a z‖ₑ ^ 2 * ‖f z‖ₑ ^ 2) ∂ν := fun a => (lintegral_const_mul _ (mF a)).symm
  simp only [e1, e2]
  rw [← lintegral_finsetSum _ fun a _ => (mD _).const_mul _, ← lintegral_finsetSum _ fun a _ => (mF a).const_mul _,
    ← hG.lintegral_deriv, ← lintegral_add_right _ mG, ← lintegral_add_left (mD _)]
  refine lintegral_congr_ae ?_
  filter_upwards [hF', hG', ae_all_iff.2 fun a => hf.deriv_smul (hF a), hf.deriv_smul hG] with z a1 a2 a3 a4
  have h0 := polarize_deriv a1 a2 fun t => h (τ.act t z)
  simp only [τ.act_zero] at h0
  have h1 := polarize_pt hp (h z) h0 (f z) (τ.deriv f z)
  rw [a4 _ a2]
  simp only [fun a => a3 a _ (a1 a)]
  exact h1

end Flow

/-! ### Functions of the positions -/

section pos

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

/-- The derivative of a function of the positions along the flow of one particle. -/
lemma BL.hasDerivAt {u : (ι → X d) → ℝ} (hu : BL u) (i : ι) (c : Fin d) :
    ∀ᵐ z ∂(μ.prod (confMeas d q ι)), HasDerivAt
      (fun t => u (pos (((partFlow d q ι i (coord c)).prodRight μ).act t z).2))
      (lineDeriv ℝ u (pos z.2) (dirP i c)) 0 := by
  obtain ⟨L, hL⟩ := hu.1
  filter_upwards [ae_pos μ (hL.ae_lineDifferentiableAt (μ := volume) (dirP i c))] with z hz
  have h1 := hz.hasLineDerivAt
  have e : (fun t => u (pos (((partFlow d q ι i (coord c)).prodRight μ).act t z).2))
      = fun t : ℝ => u (pos z.2 + t • dirP i c) := by
    ext1 t
    exact congrArg u (pos_moveOne i t c z.2)
  rw [e]
  exact h1

lemma BL.reg {u : (ι → X d) → ℝ} (hu : BL u) (i : ι) (c : Fin d) {f : P × (ι → Pt d q) → ℂ}
    (hf : ((partFlow d q ι i (coord c)).prodRight μ).Reg f) :
    ((partFlow d q ι i (coord c)).prodRight μ).Reg fun z => u (pos z.2) • f z := by
  obtain ⟨L, hL⟩ := hu.1
  obtain ⟨M, hM⟩ := hu.2
  refine hf.smul_lip (C := M.toNNReal) (K := L) (hu.continuous.measurable.comp (measurable_pos.comp measurable_snd))
    (fun z => ?_) (fun k z => ?_)
  · rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hM _)
  · unfold Flow.dq
    have h1 : pos (((partFlow d q ι i (coord c)).prodRight μ).act (step k) z).2 = pos z.2 + step k • dirP i c :=
      pos_moveOne i _ c z.2
    show ‖(2 : ℝ) ^ k • (u (pos (((partFlow d q ι i (coord c)).prodRight μ).act (step k) z).2) - u (pos z.2))‖ₑ ≤ L
    rw [h1, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := hL.norm_sub_le (pos z.2 + step k • dirP i c) (pos z.2)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (step_pos k).le] at h2
    have h3 : step k * ‖(dirP i c : ι → X d)‖ ≤ step k := mul_le_of_le_one_right (step_pos k).le (norm_dirP i c)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (2 : ℝ) ^ k * (L * step k) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left h3 L.coe_nonneg)
      _ = L * (2 ^ k * step k) := by ring
      _ = L := by rw [Flow.two_pow_mul_step, mul_one]

/-- `|∇_i u|²`, the gradient with respect to the particle `i`. -/
noncomputable def gradOne (u : (ι → X d) → ℝ) (i : ι) (x : ι → X d) : ℝ≥0∞ :=
  ∑ c, ‖lineDeriv ℝ u x (dirP i c)‖ₑ ^ 2

lemma measurable_gradOne {u : (ι → X d) → ℝ} (hu : Continuous u) (i : ι) : Measurable (gradOne u i) :=
  Finset.measurable_fun_sum _ fun _ _ => (measurable_lineDeriv hu).eNorm.pow_const 2

lemma sum_gradOne (u : (ι → X d) → ℝ) (x : ι → X d) : ∑ i, gradOne u i x = gradSqP u x := rfl

/-- All the directions of one particle. -/
lemma kinOne_reg {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f) (hf2 : mass μ f ≠ ∞) (i : ι)
    (hk : kinOne μ i f ≠ ∞) (c : Fin d) : ((partFlow d q ι i (coord c)).prodRight μ).Reg f :=
  ⟨hf, hf2, fun h => hk (ENNReal.sum_eq_top.2 ⟨c, Finset.mem_univ _, h⟩)⟩

/-- **The exact formula for multiplication operators**, for the particle `i`. -/
theorem kinOne_polarize {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f) (hf2 : mass μ f ≠ ∞) (i : ι)
    (hk : kinOne μ i f ≠ ∞) {A : Type*} [Fintype A] {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    {F : A → (ι → X d) → ℝ} {G : (ι → X d) → ℝ} (hF : ∀ a, BL (F a)) (hG : BL G)
    (h : ∀ x, ∑ a, p a * F a x ^ 2 = G x ^ 2) :
    ∑ a, ENNReal.ofReal (p a) * kinOne μ i (fun z => (F a (pos z.2) : ℂ) * f z)
        + expect μ f (fun z => gradOne G i (pos z))
      = kinOne μ i (fun z => (G (pos z.2) : ℂ) * f z)
        + ∑ a, ENNReal.ofReal (p a) * expect μ f (fun z => gradOne (F a) i (pos z)) := by
  have hr := kinOne_reg μ hf hf2 i hk
  have hposm : Measurable fun z : P × (ι → Pt d q) => pos z.2 := measurable_pos.comp measurable_snd
  have key := fun c => Flow.polarize (hr c) hp (F := fun a z => F a (pos z.2)) (G := fun z => G (pos z.2))
    (F' := fun a z => lineDeriv ℝ (F a) (pos z.2) (dirP i c)) (G' := fun z => lineDeriv ℝ G (pos z.2) (dirP i c))
    (fun a => (hF a).reg μ i c (hr c)) (hG.reg μ i c (hr c))
    (fun a => (measurable_lineDeriv (hF a).continuous).comp hposm)
    ((measurable_lineDeriv hG.continuous).comp hposm)
    (ae_all_iff.2 fun a => (hF a).hasDerivAt μ i c) (hG.hasDerivAt μ i c) (fun z => h (pos z.2))
  have key2 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin d)) = Finset.univ) fun c _ => key c
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at key2
  nth_rewrite 2 [Finset.sum_comm] at key2
  have e1 : ∀ u : (ι → X d) → ℝ, Continuous u → expect μ f (fun z => gradOne u i (pos z))
      = ∑ c, ∫⁻ z, ‖lineDeriv ℝ u (pos z.2) (dirP i c)‖ₑ ^ 2 * ‖f z‖ₑ ^ 2 ∂(μ.prod (confMeas d q ι)) := by
    intro u hu
    unfold expect gradOne
    simp_rw [Finset.sum_mul]
    exact lintegral_finsetSum _ fun c _ =>
      (((measurable_lineDeriv hu).comp hposm).eNorm.pow_const 2).mul (hf.eNorm.pow_const 2)
  have e2 : ∀ u : (ι → X d) → ℝ, kinOne μ i (fun z => (u (pos z.2) : ℂ) * f z)
      = ∑ c, ((partFlow d q ι i (coord c)).prodRight μ).energy fun z => u (pos z.2) • f z := fun u => by
    unfold kinOne
    simp only [Complex.real_smul]
  rw [e1 G hG.continuous, e2 G]
  simp only [fun a => e1 (F a) (hF a).continuous, fun a => e2 (F a), Finset.mul_sum]
  exact key2

end pos

end GCOT
