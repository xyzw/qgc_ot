import GCOT.Flow
import GCOT.HilbertDeriv

/-!
# The strong derivative along a flow

A function `f ∈ L²` of finite energy along a flow has a strong derivative `τ.deriv f ∈ L²`
(`Flow.exists_deriv`), with `τ.energy f = ∫ ‖τ.deriv f‖²`. We prove the rules of calculus which are
used for the optimizers: the chain rule for Lipschitz functions (`Flow.deriv_comp`), the product rule
(`Flow.deriv_mul`) and the fact that the derivative vanishes on the zero set
(`Flow.deriv_eq_zero`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

namespace Flow

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} (τ : Flow Z ν)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The difference quotient at the step `2^{-k}`. -/
noncomputable def dq (k : ℕ) (f : Z → E) (z : Z) : E := (2 : ℝ) ^ k • (f (τ.act (step k) z) - f z)

lemma measurable_dq (k : ℕ) {f : Z → E} (hf : Measurable f) : Measurable (τ.dq k f) := by
  unfold dq
  exact ((hf.comp (τ.mp _).measurable).sub hf).const_smul _

lemma two_pow_mul_step (k : ℕ) : (2 : ℝ) ^ k * step k = 1 := by
  unfold step; rw [← mul_pow]; norm_num

lemma lintegral_dq_sq (k : ℕ) (f : Z → E) : ∫⁻ z, ‖τ.dq k f z‖ₑ ^ 2 ∂ν = τ.quot f k := by
  unfold dq quot incr
  have e : ∀ z, ‖(2 : ℝ) ^ k • (f (τ.act (step k) z) - f z)‖ₑ ^ 2
      = 4 ^ k * ‖f (τ.act (step k) z) - f z‖ₑ ^ 2 := by
    intro z
    rw [eNorm_smul, mul_pow]
    congr 1
    rw [enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm k 2, pow_mul,
      ENNReal.ofReal_pow (by positivity)]
    norm_num
  simp_rw [e]
  rw [lintegral_const_mul' _ _ (by finiteness)]

/-- The operator of composition with the translation by `2^{-k}`. -/
noncomputable def shiftL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) :
    Lp E 2 ν →L[ℝ] Lp E 2 ν :=
  (Lp.compMeasurePreservingₗᵢ ℝ (τ.act (step k)) (τ.mp (step k))).toContinuousLinearMap

lemma shiftL_coe (k : ℕ) (F : Lp E 2 ν) : τ.shiftL E k F =ᵐ[ν] F ∘ τ.act (step k) :=
  Lp.coeFn_compMeasurePreserving F (τ.mp (step k))

lemma shiftL_shiftL_coe (k l : ℕ) (F : Lp E 2 ν) :
    τ.shiftL E k (τ.shiftL E l F) =ᵐ[ν] F ∘ τ.act (step l + step k) := by
  filter_upwards [τ.shiftL_coe k (τ.shiftL E l F),
    (τ.mp (step k)).quasiMeasurePreserving.ae (τ.shiftL_coe l F)] with z h1 h2
  rw [h1, Function.comp_apply, h2, Function.comp_apply, Function.comp_apply, τ.act_add]

/-- **Existence of the derivative**: a function in `L²` of finite energy has a strong derivative. -/
theorem exists_deriv {f : Z → E} (hf : Measurable f) (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν ≠ ∞)
    (he : τ.energy f ≠ ∞) : ∃ g : Z → E, Measurable g ∧ ∫⁻ z, ‖g z‖ₑ ^ 2 ∂ν = τ.energy f ∧
      Tendsto (fun k => ∫⁻ z, ‖τ.dq k f z - g z‖ₑ ^ 2 ∂ν) atTop (𝓝 0) ∧
      Tendsto (fun k => τ.incr g (step k)) atTop (𝓝 0) := by
  have hsm := hf.aestronglyMeasurable (μ := ν)
  have hmem : MemLp f 2 ν := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), eLpNorm_two_eq hsm]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf2
  set F : Lp E 2 ν := hmem.toLp f with hF
  have hFc : F =ᵐ[ν] f := hmem.coeFn_toLp
  set V := τ.shiftL E with hV
  -- coordinates of the difference quotients
  have hVF : ∀ k, V k F =ᵐ[ν] f ∘ τ.act (step k) := by
    intro k
    filter_upwards [τ.shiftL_coe k F, (τ.mp (step k)).quasiMeasurePreserving.ae hFc] with z h1 h2
    rw [h1, Function.comp_apply, Function.comp_apply, h2]
  have hdq' : ∀ k, hdq V k F =ᵐ[ν] τ.dq k f := by
    intro k
    unfold hdq dq
    filter_upwards [Lp.coeFn_smul ((2 : ℝ) ^ k) (V k F - F), Lp.coeFn_sub (V k F) F, hVF k, hFc]
      with z h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, Function.comp_apply]
  have hn : ∀ G : Lp E 2 ν, ENNReal.ofReal (‖G‖ ^ 2) = ∫⁻ z, ‖G z‖ₑ ^ 2 ∂ν := by
    intro G
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.eNorm_def,
      eLpNorm_two_sq (Lp.aestronglyMeasurable G)]
  have hn2 : ∀ k, ENNReal.ofReal (‖hdq V k F‖ ^ 2) = τ.quot f k := by
    intro k
    rw [hn, ← τ.lintegral_dq_sq]
    exact lintegral_congr_ae (by filter_upwards [hdq' k] with z hz using by rw [hz])
  -- the hypotheses of the abstract theorem
  have h1 : ∀ k (G : Lp E 2 ν), ‖V k G‖ ≤ ‖G‖ := fun k G =>
    (LinearIsometry.norm_map (Lp.compMeasurePreservingₗᵢ ℝ (τ.act (step k)) (τ.mp (step k))) G).le
  have h2 : ∀ k (G : Lp E 2 ν), V k G = V (k + 1) (V (k + 1) G) := by
    intro k G
    refine Lp.ext ?_
    filter_upwards [τ.shiftL_coe k G, τ.shiftL_shiftL_coe (k + 1) (k + 1) G] with z a1 a2
    rw [a1, a2, step_succ k]
  have h3 : ∀ k l, Commute (V k) (V l) := by
    intro k l
    refine ContinuousLinearMap.ext fun G => Lp.ext ?_
    filter_upwards [τ.shiftL_shiftL_coe k l G, τ.shiftL_shiftL_coe l k G] with z a1 a2
    show (V k (V l G)) z = (V l (V k G)) z
    rw [a1, a2, add_comm]
  set M : ℝ := √(τ.energy f).toReal with hM
  have h4 : ∀ k, ‖V k F - F‖ ≤ M * (2⁻¹ : ℝ) ^ k := by
    intro k
    have a1 : ‖hdq V k F‖ ≤ M := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← ENNReal.ofReal_le_iff_le_toReal he, hn2]
      exact τ.quot_le_energy f k
    have a2 : V k F - F = (2⁻¹ : ℝ) ^ k • hdq V k F := by
      unfold hdq
      rw [smul_smul, ← mul_pow]; norm_num
    rw [a2, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    gcongr
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete (cauchySeq_hdq h1 h2 h3 h4)
  set g : Z → E := (Lp.aestronglyMeasurable G).mk G with hg
  have hgm : Measurable g := (Lp.aestronglyMeasurable G).stronglyMeasurable_mk.measurable
  have hgG : G =ᵐ[ν] g := (Lp.aestronglyMeasurable G).ae_eq_mk
  refine ⟨g, hgm, ?_, ?_, ?_⟩
  · have t1 : Tendsto (fun k => ENNReal.ofReal (‖hdq V k F‖ ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (‖G‖ ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((hG.norm).pow 2)
    simp_rw [hn2] at t1
    have t2 := tendsto_nhds_unique t1 (τ.tendsto_quot hf)
    rw [← t2, hn]
    exact lintegral_congr_ae (by filter_upwards [hgG] with z hz using by rw [hz])
  · have t1 : Tendsto (fun k => ENNReal.ofReal (‖hdq V k F - G‖ ^ 2)) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hG).pow 2
      have h0 := (ENNReal.continuous_ofReal.tendsto _).comp this
      rw [zero_pow (by norm_num), ENNReal.ofReal_zero] at h0
      exact h0
    refine t1.congr fun k => ?_
    rw [hn]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hdq V k F) G, hdq' k, hgG] with z a1 a2 a3
    rw [a1, Pi.sub_apply, a2, a3]
  · have t1 : Tendsto (fun k => ENNReal.ofReal (‖V k G - G‖ ^ 2)) atTop (𝓝 0) := by
      have h0 := (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_shift_limit h1 h3 h4 hG).pow 2)
      rw [zero_pow (by norm_num), ENNReal.ofReal_zero] at h0
      exact h0
    refine t1.congr fun k => ?_
    rw [hn]
    unfold incr
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (V k G) G, τ.shiftL_coe k G, hgG,
      (τ.mp (step k)).quasiMeasurePreserving.ae hgG] with z a1 a2 a3 a4
    rw [a1, Pi.sub_apply, a2, a3, Function.comp_apply, a4]

open Classical in
/-- The strong derivative of `f` along the flow (and `0` if it does not exist). -/
noncomputable def deriv (f : Z → E) : Z → E :=
  if h : ∃ g : Z → E, Measurable g ∧ ∫⁻ z, ‖g z‖ₑ ^ 2 ∂ν = τ.energy f ∧
      Tendsto (fun k => ∫⁻ z, ‖τ.dq k f z - g z‖ₑ ^ 2 ∂ν) atTop (𝓝 0) ∧
      Tendsto (fun k => τ.incr g (step k)) atTop (𝓝 0) then h.choose else 0

/-- `f` is measurable, in `L²` and of finite energy along the flow. -/
structure Reg (f : Z → E) : Prop where
  meas : Measurable f
  sq : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν ≠ ∞
  en : τ.energy f ≠ ∞

variable {τ}

lemma measurable_deriv (f : Z → E) : Measurable (τ.deriv f) := by
  unfold deriv
  split_ifs with h
  · exact h.choose_spec.1
  · exact measurable_zero

namespace Reg

variable {f : Z → E} (h : τ.Reg f)
include h

lemma lintegral_deriv : ∫⁻ z, ‖τ.deriv f z‖ₑ ^ 2 ∂ν = τ.energy f := by
  have hex := τ.exists_deriv h.meas h.sq h.en
  unfold deriv
  rw [dite_eq_left hex]
  exact hex.choose_spec.2.1

lemma tendsto_dq : Tendsto (fun k => ∫⁻ z, ‖τ.dq k f z - τ.deriv f z‖ₑ ^ 2 ∂ν) atTop (𝓝 0) := by
  have hex := τ.exists_deriv h.meas h.sq h.en
  unfold deriv
  rw [dite_eq_left hex]
  exact hex.choose_spec.2.2.1

lemma tendsto_incr_deriv : Tendsto (fun k => τ.incr (τ.deriv f) (step k)) atTop (𝓝 0) := by
  have hex := τ.exists_deriv h.meas h.sq h.en
  unfold deriv
  rw [dite_eq_left hex]
  exact hex.choose_spec.2.2.2

/-- Along a subsequence of any subsequence the difference quotients converge almost everywhere. -/
lemma exists_subseq {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ z ∂ν, Tendsto (fun n => τ.dq (φ (ψ n)) f z) atTop (𝓝 (τ.deriv f z)) := by
  have hm : ∀ k, AEStronglyMeasurable (τ.dq k f) ν := fun k =>
    (τ.measurable_dq k h.meas).aestronglyMeasurable
  have hg : AEStronglyMeasurable (τ.deriv f) ν := (measurable_deriv f).aestronglyMeasurable
  have h1 : Tendsto (fun k => eLpNorm (τ.dq (φ k) f - τ.deriv f) 2 ν) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => (∫⁻ z, ‖τ.dq (φ k) f z - τ.deriv f z‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ))
        atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ))) :=
      ((ENNReal.continuous_rpow_const).tendsto _).comp (h.tendsto_dq.comp hφ.tendsto_atTop)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    refine h2.congr fun k => ?_
    rw [eLpNorm_two_eq ((hm _).sub hg)]; rfl
  obtain ⟨ψ, hψ, h3⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    h1).exists_seq_tendsto_ae
  exact ⟨ψ, hψ, h3⟩

end Reg

/-- A common subsequence for two functions. -/
lemma exists_subseq₂ {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E'] {f : Z → E} {g : Z → E'}
    (hf : τ.Reg f) (hg : τ.Reg g) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ᵐ z ∂ν, Tendsto (fun n => τ.dq (φ n) f z) atTop (𝓝 (τ.deriv f z)) ∧
      Tendsto (fun n => τ.dq (φ n) g z) atTop (𝓝 (τ.deriv g z)) := by
  obtain ⟨φ₁, h1, h2⟩ := hf.exists_subseq strictMono_id
  obtain ⟨φ₂, h3, h4⟩ := hg.exists_subseq h1
  refine ⟨φ₁ ∘ φ₂, h1.comp h3, ?_⟩
  filter_upwards [h2, h4] with z a1 a2
  exact ⟨a1.comp h3.tendsto_atTop, a2⟩

/-- If the difference quotients converge almost everywhere along a subsequence of every
subsequence, the limit is the derivative. -/
lemma Reg.deriv_eq_of_tendsto {f : Z → E} {φ : ℕ → ℕ} {z : Z} {a : E}
    (h1 : Tendsto (fun n => τ.dq (φ n) f z) atTop (𝓝 (τ.deriv f z)))
    (h2 : Tendsto (fun n => τ.dq (φ n) f z) atTop (𝓝 a)) : τ.deriv f z = a :=
  tendsto_nhds_unique h1 h2

/-- The points move continuously along a convergent sequence of difference quotients. -/
lemma tendsto_act_of_dq {f : Z → E} {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : Z} {a : E}
    (h : Tendsto (fun n => τ.dq (φ n) f z) atTop (𝓝 a)) :
    Tendsto (fun n => f (τ.act (step (φ n)) z)) atTop (𝓝 (f z)) := by
  have h1 : ∀ n, f (τ.act (step (φ n)) z) = step (φ n) • τ.dq (φ n) f z + f z := by
    intro n
    unfold dq
    rw [smul_smul, mul_comm, two_pow_mul_step, one_smul, sub_add_cancel]
  simp_rw [h1]
  have h2 := ((tendsto_step.comp hφ.tendsto_atTop).smul h).add_const (f z)
  simpa using h2

/-! ### The chain rule -/

section chain

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E']

/-- Lipschitz functions do not increase the energy, up to the constant. -/
lemma energy_comp_le {f : Z → E} {F : E → E'} {S : Set E} (hS : ∀ z, f z ∈ S) {K : ℝ≥0}
    (hF : LipschitzOnWith K F S) : τ.energy (F ∘ f) ≤ K ^ 2 * τ.energy f := by
  unfold energy
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun k => ?_
  unfold quot incr
  rw [mul_left_comm, ← lintegral_const_mul' ((K : ℝ≥0∞) ^ 2) _ (by finiteness)]
  refine mul_le_mul_right (lintegral_mono fun z => ?_) _
  rw [← mul_pow]
  gcongr
  have := hF (hS (τ.act (step k) z)) (hS z)
  rwa [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub] at this

lemma Reg.comp {f : Z → E} (h : τ.Reg f) {F : E → E'} (hFm : Measurable F) {S : Set E}
    (hS : ∀ z, f z ∈ S) (h0 : (0 : E) ∈ S) (hF0 : F 0 = 0) {K : ℝ≥0} (hF : LipschitzOnWith K F S) :
    τ.Reg (F ∘ f) := by
  refine ⟨hFm.comp h.meas, ?_, ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) h.en)
    (energy_comp_le hS hF)⟩
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness : (K : ℝ≥0∞) ^ 2 ≠ ∞) h.sq) ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun z => ?_
  rw [← mul_pow]
  gcongr
  have := hF (hS z) h0
  rwa [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, hF0, sub_zero, sub_zero] at this

/-- **The chain rule** for a function of `f` which is differentiable (relatively to a set `S` which
contains the values of `f`) at the value `f z`. -/
theorem deriv_comp {f : Z → E} (h : τ.Reg f) {F : E → E'} {S : Set E} (hS : ∀ z, f z ∈ S)
    (hFf : τ.Reg (F ∘ f)) :
    ∀ᵐ z ∂ν, ∀ L : E →L[ℝ] E', HasFDerivWithinAt F L S (f z) →
      τ.deriv (F ∘ f) z = L (τ.deriv f z) := by
  obtain ⟨φ, hφ, hae⟩ := exists_subseq₂ h hFf
  filter_upwards [hae] with z hz L hL
  refine Reg.deriv_eq_of_tendsto hz.2 ?_
  have h1 := hL.lim (l := atTop) (c := fun n => (2 : ℝ) ^ (φ n))
    (d := fun n => f (τ.act (step (φ n)) z) - f z) (v := τ.deriv f z)
    (by simpa using (tendsto_act_of_dq hφ hz.1).sub_const (f z))
    (Eventually.of_forall fun n => by
      rw [add_sub_cancel]; exact hS _)
    hz.1
  refine h1.congr fun n => ?_
  simp only [dq, Function.comp_apply, add_sub_cancel]

end chain

/-! ### The derivative vanishes on the zero set -/

/-- The backward difference quotients converge to the derivative too. -/
lemma Reg.tendsto_dq_neg {f : Z → E} (h : τ.Reg f) :
    Tendsto (fun k => ∫⁻ z, ‖τ.dq k f (τ.act (-step k) z) - τ.deriv f z‖ₑ ^ 2 ∂ν) atTop (𝓝 0) := by
  have hg := measurable_deriv (τ := τ) f
  have hact : ∀ t, Measurable (τ.act t) := fun t => (τ.mp t).measurable
  have hb : Tendsto (fun k => 2 * (∫⁻ z, ‖τ.dq k f z - τ.deriv f z‖ₑ ^ 2 ∂ν
      + τ.incr (τ.deriv f) (step k))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 2) (h.tendsto_dq.add h.tendsto_incr_deriv)
      (Or.inr (by simp))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le) fun k => ?_
  have m1 : Measurable fun z => ‖τ.dq k f z - τ.deriv f z‖ₑ ^ 2 :=
    ((τ.measurable_dq k h.meas).sub hg).eNorm.pow_const 2
  have m2 : Measurable fun z => ‖τ.dq k f (τ.act (-step k) z) - τ.deriv f z‖ₑ ^ 2 :=
    (((τ.measurable_dq k h.meas).comp (hact _)).sub hg).eNorm.pow_const 2
  show ∫⁻ z, ‖τ.dq k f (τ.act (-step k) z) - τ.deriv f z‖ₑ ^ 2 ∂ν ≤ _
  rw [← (τ.mp (step k)).lintegral_comp m2]
  unfold incr
  rw [← lintegral_add_left m1, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun z => ?_
  rw [act_neg_act]
  have e : τ.dq k f z - τ.deriv f (τ.act (step k) z)
      = (τ.dq k f z - τ.deriv f z) + -(τ.deriv f (τ.act (step k) z) - τ.deriv f z) := by abel
  rw [e]
  refine (enorm_add_sq_le _ _).trans ?_
  rw [eNorm_neg]

/-- For a nonnegative function, the derivative vanishes at the zeros. -/
lemma Reg.deriv_eq_zero_of_nonneg {f : Z → ℝ} (h : τ.Reg f) (h0 : ∀ z, 0 ≤ f z) :
    ∀ᵐ z ∂ν, f z = 0 → τ.deriv f z = 0 := by
  obtain ⟨φ, hφ, h1⟩ := h.exists_subseq strictMono_id
  have hg : AEStronglyMeasurable (τ.deriv f) ν := (measurable_deriv f).aestronglyMeasurable
  have hact : ∀ t, Measurable (τ.act t) := fun t => (τ.mp t).measurable
  have h2 : Tendsto (fun k => eLpNorm ((fun z => τ.dq (φ k) f (τ.act (-step (φ k)) z)) - τ.deriv f) 2 ν)
      atTop (𝓝 0) := by
    have h3 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto _).comp
      (h.tendsto_dq_neg.comp hφ.tendsto_atTop)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
    refine h3.congr fun k => ?_
    have m2 : AEStronglyMeasurable (fun z => τ.dq (φ k) f (τ.act (-step (φ k)) z)) ν :=
      ((τ.measurable_dq (φ k) h.meas).comp (hact _)).aestronglyMeasurable
    rw [eLpNorm_two_eq (m2.sub hg)]; rfl
  obtain ⟨ψ, hψ, h4⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h2).exists_seq_tendsto_ae
  filter_upwards [h1, h4] with z a1 a2 hz
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto' a2 fun n => ?_
    show (2 : ℝ) ^ _ • (f (τ.act _ (τ.act _ z)) - f _) ≤ 0
    rw [act_act_neg, hz, zero_sub, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.2 (h0 _))
  · refine ge_of_tendsto' a1 fun n => ?_
    show 0 ≤ (2 : ℝ) ^ _ • (f _ - f z)
    rw [hz, sub_zero, smul_eq_mul]
    exact mul_nonneg (by positivity) (h0 _)

lemma Reg.norm {f : Z → E} (h : τ.Reg f) : τ.Reg fun z => ‖f z‖ :=
  h.comp (F := fun x : E => ‖x‖) measurable_norm (S := Set.univ) (fun _ => Set.mem_univ _)
    (Set.mem_univ _) norm_zero (K := 1) (lipschitzWith_one_norm.lipschitzOnWith)

/-- **The derivative of a function vanishes almost everywhere on its zero set.** -/
theorem Reg.deriv_eq_zero {f : Z → E} (h : τ.Reg f) : ∀ᵐ z ∂ν, f z = 0 → τ.deriv f z = 0 := by
  obtain ⟨φ, hφ, h1⟩ := exists_subseq₂ h h.norm
  filter_upwards [h1, h.norm.deriv_eq_zero_of_nonneg fun z => norm_nonneg _] with z hz h2 h0
  have h3 := h2 (by rw [h0, norm_zero])
  have h4 := hz.1.norm
  have h5 : Tendsto (fun n => ‖τ.dq (φ n) f z‖) atTop (𝓝 0) := by
    rw [← h3]
    refine hz.2.congr fun n => ?_
    show (2 : ℝ) ^ _ • (‖f _‖ - ‖f z‖) = ‖(2 : ℝ) ^ _ • (f _ - f z)‖
    rw [h0, sub_zero, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity),
      smul_eq_mul]
  exact norm_eq_zero.1 (tendsto_nhds_unique h4 h5)

/-! ### Linearity and the product rule -/

lemma energy_add_le (f g : Z → E) (hf : Measurable f) :
    τ.energy (fun z => f z + g z) ≤ 2 * (τ.energy f + τ.energy g) := by
  refine iSup_le fun k => ?_
  have hm : Measurable fun z => ‖f (τ.act (step k) z) - f z‖ₑ ^ 2 :=
    ((hf.comp (τ.mp _).measurable).sub hf).eNorm.pow_const 2
  calc τ.quot (fun z => f z + g z) k ≤ 2 * (τ.quot f k + τ.quot g k) := by
        unfold quot incr
        rw [← mul_add, mul_left_comm, ← lintegral_add_left hm, ← lintegral_const_mul' 2 _ (by simp)]
        refine mul_le_mul_right (lintegral_mono fun z => ?_) _
        rw [add_sub_add_comm]
        exact enorm_add_sq_le _ _
    _ ≤ _ := by gcongr <;> exact τ.quot_le_energy _ k

lemma Reg.add {f g : Z → E} (hf : τ.Reg f) (hg : τ.Reg g) : τ.Reg fun z => f z + g z := by
  refine ⟨hf.meas.add hg.meas, ?_, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨hf.en, hg.en⟩)) (energy_add_le f g hf.meas)⟩
  have h : ∫⁻ z, ‖f z + g z‖ₑ ^ 2 ∂ν ≤ 2 * (∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν + ∫⁻ z, ‖g z‖ₑ ^ 2 ∂ν) := by
    rw [← lintegral_add_left (hf.meas.eNorm.pow_const 2), ← lintegral_const_mul' _ _ (by simp)]
    exact lintegral_mono fun z => enorm_add_sq_le _ _
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨hf.sq, hg.sq⟩)) h

lemma Reg.deriv_add {f g : Z → E} (hf : τ.Reg f) (hg : τ.Reg g) :
    ∀ᵐ z ∂ν, τ.deriv (fun z => f z + g z) z = τ.deriv f z + τ.deriv g z := by
  obtain ⟨φ, hφ, h1⟩ := exists_subseq₂ hf hg
  obtain ⟨ψ, hψ, h2⟩ := (hf.add hg).exists_subseq hφ
  filter_upwards [h1, h2] with z a1 a2
  refine Reg.deriv_eq_of_tendsto (φ := φ ∘ ψ) a2 ?_
  refine ((a1.1.comp hψ.tendsto_atTop).add (a1.2.comp hψ.tendsto_atTop)).congr fun n => ?_
  simp only [dq, Function.comp_apply]
  rw [← smul_add, add_sub_add_comm]

/-- The difference quotient of a product. -/
lemma dq_smul (k : ℕ) (G : Z → ℝ) (f : Z → E) (z : Z) : τ.dq k (fun z => G z • f z) z
    = τ.dq k G z • f (τ.act (step k) z) + G z • τ.dq k f z := by
  simp only [dq, smul_eq_mul]
  module

/-- The product of a function of finite energy and a bounded Lipschitz function. -/
lemma Reg.smul_lip {f : Z → E} (hf : τ.Reg f) {G : Z → ℝ} (hG : Measurable G) {C K : ℝ≥0}
    (hC : ∀ z, ‖G z‖ₑ ≤ C) (hK : ∀ k z, ‖τ.dq k G z‖ₑ ≤ K) : τ.Reg fun z => G z • f z := by
  have hact : ∀ t, Measurable (τ.act t) := fun t => (τ.mp t).measurable
  refine ⟨hG.smul hf.meas, ?_, ?_⟩
  · have h : ∫⁻ z, ‖G z • f z‖ₑ ^ 2 ∂ν ≤ (C : ℝ≥0∞) ^ 2 * ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν := by
      rw [← lintegral_const_mul' _ _ (by finiteness)]
      refine lintegral_mono fun z => ?_
      rw [eNorm_smul, mul_pow]
      gcongr; exact hC z
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hf.sq) h
  · have h : τ.energy (fun z => G z • f z)
        ≤ 2 * ((K : ℝ≥0∞) ^ 2 * ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν + (C : ℝ≥0∞) ^ 2 * τ.energy f) := by
      refine iSup_le fun k => ?_
      have mf : Measurable fun z => ‖f z‖ₑ ^ 2 := hf.meas.eNorm.pow_const 2
      have m1 : Measurable fun z => (K : ℝ≥0∞) ^ 2 * ‖f (τ.act (step k) z)‖ₑ ^ 2 :=
        (mf.comp (hact _)).const_mul _
      calc τ.quot (fun z => G z • f z) k
          ≤ ∫⁻ z, 2 * ((K : ℝ≥0∞) ^ 2 * ‖f (τ.act (step k) z)‖ₑ ^ 2
            + (C : ℝ≥0∞) ^ 2 * ‖τ.dq k f z‖ₑ ^ 2) ∂ν := by
            rw [← lintegral_dq_sq]
            refine lintegral_mono fun z => ?_
            rw [dq_smul]
            refine (enorm_add_sq_le _ _).trans ?_
            rw [eNorm_smul, eNorm_smul, mul_pow, mul_pow]
            gcongr
            · exact hK k z
            · exact hC z
        _ = 2 * ((K : ℝ≥0∞) ^ 2 * ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν + (C : ℝ≥0∞) ^ 2 * τ.quot f k) := by
            rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left m1,
              lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness),
              lintegral_dq_sq, (τ.mp (step k)).lintegral_comp mf]
        _ ≤ _ := by gcongr; exact τ.quot_le_energy f k
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (by finiteness) hf.sq, ENNReal.mul_ne_top (by finiteness) hf.en⟩)) h

/-- **The product rule**, at the points where `G` has a derivative `a` along the flow. -/
theorem Reg.deriv_smul {f : Z → E} (hf : τ.Reg f) {G : Z → ℝ} (hGf : τ.Reg fun z => G z • f z) :
    ∀ᵐ z ∂ν, ∀ a : ℝ, HasDerivAt (fun t => G (τ.act t z)) a 0 →
      τ.deriv (fun z => G z • f z) z = a • f z + G z • τ.deriv f z := by
  obtain ⟨φ, hφ, h1⟩ := exists_subseq₂ hf hGf
  filter_upwards [h1] with z hz a ha
  refine Reg.deriv_eq_of_tendsto hz.2 ?_
  have h2 : Tendsto (fun n => τ.dq (φ n) G z) atTop (𝓝 a) := by
    have h3 := hasDerivAt_iff_tendsto_slope.1 ha
    have h4 : Tendsto (fun n => step (φ n)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_step.comp hφ.tendsto_atTop,
        Eventually.of_forall fun n => (step_pos _).ne'⟩
    refine (h3.comp h4).congr fun n => ?_
    simp only [Function.comp_apply, slope_def_module, dq, τ.act_zero, sub_zero]
    congr 1
    exact (eq_inv_of_mul_eq_one_left (two_pow_mul_step (φ n))).symm
  have h5 := (h2.smul (tendsto_act_of_dq hφ hz.1)).add (hz.1.const_smul (G z))
  refine h5.congr fun n => ?_
  rw [dq_smul]

end Flow

end GCOT
