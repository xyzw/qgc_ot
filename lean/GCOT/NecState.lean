import GCOT.NecBarta
import GCOT.State

/-!
# Supersolutions and the kinetic energy of the states
-/

open MeasureTheory Filter Topology Set InnerProductSpace Laplacian
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d q n : ℕ} {s : Stat}

/-! ### Second differences -/

/-- The second derivative in the direction `e`. -/
noncomputable def dd (b : X d → ℝ) (e : X d) (x : X d) : ℝ := lineDeriv ℝ (fun y => lineDeriv ℝ b y e) x e

section c2

variable {b : X d → ℝ} (hb : ContDiff ℝ 2 b)
include hb

lemma hasDerivAt_line (e x : X d) (t : ℝ) : HasDerivAt (fun t : ℝ => b (x + t • e)) (lineDeriv ℝ b (x + t • e) e) t := by
  have h1 : DifferentiableAt ℝ b (x + t • e) := hb.differentiable (by norm_num) _
  rw [h1.lineDeriv_eq_fderiv]
  have h2 : HasDerivAt (fun t : ℝ => x + t • e) e t := by simpa using ((hasDerivAt_id t).smul_const e).const_add x
  exact h1.hasFDerivAt.comp_hasDerivAt t h2

lemma contDiff_lineDeriv (e : X d) : ContDiff ℝ 1 fun y => lineDeriv ℝ b y e := by
  have h1 : (fun y => lineDeriv ℝ b y e) = fun y => fderiv ℝ b y e := by
    ext1 y; exact ((hb.differentiable (by norm_num)) y).lineDeriv_eq_fderiv
  rw [h1]
  exact (hb.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma hasDerivAt_line' (e x : X d) (t : ℝ) : HasDerivAt (fun t : ℝ => lineDeriv ℝ b (x + t • e) e) (dd b e (x + t • e)) t := by
  have h1 : DifferentiableAt ℝ (fun y => lineDeriv ℝ b y e) (x + t • e) := (contDiff_lineDeriv hb e).differentiable (by norm_num) _
  unfold dd
  rw [h1.lineDeriv_eq_fderiv]
  have h2 : HasDerivAt (fun t : ℝ => x + t • e) e t := by simpa using ((hasDerivAt_id t).smul_const e).const_add x
  exact h1.hasFDerivAt.comp_hasDerivAt t h2

lemma continuous_dd (e : X d) : Continuous (dd b e) := by
  have h1 : dd b e = fun x => fderiv ℝ (fun y => lineDeriv ℝ b y e) x e := by
    ext1 x; exact ((contDiff_lineDeriv hb e).differentiable (by norm_num) x).lineDeriv_eq_fderiv
  rw [h1]
  exact ((contDiff_lineDeriv hb e).continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- The mean value theorem for the second differences. -/
lemma second_diff (e x : X d) {h : ℝ} (hh : 0 < h) :
    ∃ η : ℝ, |η| ≤ h ∧ b (x + h • e) + b (x + (-h) • e) - 2 * b x = h ^ 2 * dd b e (x + η • e) := by
  set F : ℝ → ℝ := fun t => b (x + t • e) with hF
  set F' : ℝ → ℝ := fun t => lineDeriv ℝ b (x + t • e) e with hF'
  have d1 : ∀ t, HasDerivAt F (F' t) t := hasDerivAt_line hb e x
  have d2 : ∀ t, HasDerivAt F' (dd b e (x + t • e)) t := hasDerivAt_line' hb e x
  have d3 : ∀ t, HasDerivAt (fun t => F t + F (-t) - 2 * F 0) (F' t - F' (-t)) t := fun t => by
    have h1 := (d1 (-t)).scomp t (hasDerivAt_neg t)
    have h2 := ((d1 t).add h1).sub_const (2 * F 0)
    refine h2.congr_deriv ?_
    simp [sub_eq_add_neg]
  have d4 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := fun t => by simpa using hasDerivAt_pow 2 t
  obtain ⟨c, hc, hc2⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun t => F t + F (-t) - 2 * F 0) (fun t => F' t - F' (-t)) hh
    (fun t _ => (d3 t).continuousAt.continuousWithinAt) (fun t _ => d3 t) (fun t : ℝ => t ^ 2) (fun t => 2 * t)
    (fun t _ => (d4 t).continuousAt.continuousWithinAt) (fun t _ => d4 t)
  have hc0 : 0 < c := hc.1
  obtain ⟨η, hη, hη2⟩ := exists_hasDerivAt_eq_slope F' (fun t => dd b e (x + t • e)) (by linarith : -c < c)
    (fun t _ => (d2 t).continuousAt.continuousWithinAt) (fun t _ => d2 t)
  refine ⟨η, abs_le.2 ⟨by linarith [hη.1, hc.2], by linarith [hη.2, hc.2]⟩, ?_⟩
  have e1 : F h + F (-h) - 2 * F 0 = b (x + h • e) + b (x + (-h) • e) - 2 * b x := by rw [hF]; simp
  rw [← e1]
  have e2 : F 0 + F (-0) - 2 * F 0 = 0 := by rw [neg_zero]; ring
  rw [e2] at hc2
  have e3 : F' c - F' (-c) = 2 * c * dd b e (x + η • e) := by
    rw [hη2]
    have : c - -c = 2 * c := by ring
    rw [this]
    have hc1 : (2 * c : ℝ) ≠ 0 := by positivity
    field_simp
  rw [e3] at hc2
  have hc1 : (2 * c : ℝ) ≠ 0 := by positivity
  refine mul_right_cancel₀ hc1 ?_
  linarith

variable (hbc : HasCompactSupport b)
include hbc

lemma dd_bound (e : X d) : ∃ C, ∀ x, |dd b e x| ≤ C := by
  have hcs : HasCompactSupport (dd b e) := by
    refine HasCompactSupport.intro hbc fun x hx => ?_
    unfold dd
    have h1 : (fun y => lineDeriv ℝ b y e) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hx] with y hy
      exact lineDeriv_zero_of_notMem hy e
    rw [h1.lineDeriv_eq]; unfold lineDeriv; simp
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous (continuous_dd hb e)
  exact ⟨C, fun x => by simpa using hC x⟩

omit hbc in
lemma tendsto_second (e x : X d) :
    Tendsto (fun k => 4 ^ k * (b (x + step k • e) + b (x + (-step k) • e) - 2 * b x)) atTop (𝓝 (dd b e x)) := by
  choose η h1 h2 using fun k => second_diff hb e x (step_pos k)
  have h3 : Tendsto η atTop (𝓝 0) := squeeze_zero_norm (fun k => by simpa using h1 k) tendsto_step
  have h4 : Tendsto (fun k => dd b e (x + η k • e)) atTop (𝓝 (dd b e x)) := by
    have : Tendsto (fun k => x + η k • e) atTop (𝓝 x) := by simpa using (h3.smul_const e).const_add x
    exact (continuous_dd hb e).continuousAt.tendsto.comp this
  refine h4.congr fun k => ?_
  rw [h2 k, ← mul_assoc, step_sq_mul, one_mul]

omit hbc in
lemma bound_second {C : ℝ} (e : X d) (hC : ∀ x, |dd b e x| ≤ C) (x : X d) (k : ℕ) :
    |4 ^ k * (b (x + step k • e) + b (x + (-step k) • e) - 2 * b x)| ≤ C := by
  obtain ⟨η, -, h2⟩ := second_diff hb e x (step_pos k)
  rw [h2, ← mul_assoc, step_sq_mul, one_mul]; exact hC _

end c2

lemma laplacian_eq_dd {b : X d → ℝ} (hb : ContDiff ℝ 2 b) (x : X d) : Δ b x = ∑ c, dd b (coord c) x := laplacian_eq_sum hb x

/-! ### Real integrals against the law -/

lemma Comp.law_finite (C : Comp d q s n) : IsFiniteMeasure C.law := ⟨by rw [← C.trace_eq_law]; exact C.trace_ne_top.lt_top⟩

lemma Comp.integrable_law (C : Comp d q s n) {G : (Fin n → Pt d q) → ℝ} (hG : Measurable G) :
    Integrable G C.law ↔ Integrable (fun z => G z.2 * ‖C.ψ z‖ ^ 2) (C.μ.prod (confMeas d q (Fin n))) := by
  unfold Comp.law
  have hm : Measurable fun z => ‖C.ψ z‖₊ ^ 2 := C.meas.nnNorm.pow_const 2
  rw [integrable_map_measure hG.aestronglyMeasurable measurable_snd.aemeasurable]
  have e : (fun z => ‖C.ψ z‖ₑ ^ 2) = fun z => ((‖C.ψ z‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by ext1 z; push_cast; rfl
  rw [e, integrable_withDensity_iff_integrable_smul hm]
  refine integrable_congr (ae_of_all _ fun z => ?_)
  show (‖C.ψ z‖₊ ^ 2 : ℝ≥0) • G z.2 = _
  rw [NNReal.smul_def, smul_eq_mul, mul_comm]; push_cast; rfl

lemma Comp.integral_law (C : Comp d q s n) {G : (Fin n → Pt d q) → ℝ} (hG : Measurable G) :
    ∫ z, G z ∂C.law = ∫ z, G z.2 * ‖C.ψ z‖ ^ 2 ∂(C.μ.prod (confMeas d q (Fin n))) := by
  unfold Comp.law
  have hm : Measurable fun z => ‖C.ψ z‖₊ ^ 2 := C.meas.nnNorm.pow_const 2
  rw [integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable]
  have e : (fun z => ‖C.ψ z‖ₑ ^ 2) = fun z => ((‖C.ψ z‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by ext1 z; push_cast; rfl
  rw [e, integral_withDensity_eq_integral_smul hm]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show (‖C.ψ z‖₊ ^ 2 : ℝ≥0) • G z.2 = _
  rw [NNReal.smul_def, smul_eq_mul, mul_comm]; push_cast; rfl

/-- Integrals against the density. -/
lemma Comp.integral_dens (C : Comp d q s n) {f : X d → ℝ} (hf : Measurable f) (hi : Integrable f C.dens) :
    (∀ i, Integrable (fun z => f (z i).1) C.law) ∧ ∫ x, f x ∂C.dens = ∑ i, ∫ z, f (z i).1 ∂C.law := by
  have hm : ∀ i : Fin n, Measurable fun z : Fin n → Pt d q => (z i).1 := fun i => by fun_prop
  unfold Comp.dens at hi ⊢
  have h1 := integrable_finsetSum_measure.1 hi
  have h2 : ∀ i, Integrable f (C.law.map fun z => (z i).1) := fun i => h1 i (Finset.mem_univ i)
  refine ⟨fun i => (integrable_map_measure hf.aestronglyMeasurable (hm i).aemeasurable).1 (h2 i), ?_⟩
  rw [integral_finsetSum_measure fun i _ => h2 i]
  exact Finset.sum_congr rfl fun i _ => integral_map (hm i).aemeasurable hf.aestronglyMeasurable

lemma Comp.marg_le_dens (C : Comp d q s n) (i : Fin n) : C.law.map (fun z => (z i).1) ≤ C.dens :=
  Finset.single_le_sum (f := fun i => C.law.map fun z : Fin n → Pt d q => (z i).1) (fun _ _ => Measure.zero_le _) (Finset.mem_univ i)

/-- **Lower bounds for the kinetic energy by supersolutions.** -/
theorem Comp.barta (C : Comp d q s n) (hk : C.kinetic ≠ ∞) {b : X d → ℝ} (hb : ContDiff ℝ 2 b) (hbc : HasCompactSupport b) (hb0 : ∀ x, 0 ≤ b x)
    (h0 : ∀ᵐ x ∂C.dens, b x ≠ 0) (hF : ∫⁻ x, ENNReal.ofReal (Δ b x / b x) ∂C.dens ≠ ∞) :
    Integrable (fun x => Δ b x / b x) C.dens ∧ 0 ≤ C.kinetic.toReal + ∫ x, Δ b x / b x ∂C.dens := by
  set P := C.μ.prod (confMeas d q (Fin n)) with hP
  have hm : ∀ i : Fin n, Measurable fun z : Fin n → Pt d q => (z i).1 := fun i => by fun_prop
  have hΔ : Continuous (Δ b) := by
    have : Δ b = fun x => ∑ c, dd b (coord c) x := funext (laplacian_eq_dd hb)
    rw [this]; exact continuous_finsetSum _ fun c _ => continuous_dd hb _
  have hfm : Measurable fun x => Δ b x / b x := hΔ.measurable.div hb.continuous.measurable
  obtain ⟨M, hM⟩ := hbc.exists_bound_of_continuous hb.continuous
  choose K hK using fun c : Fin d => dd_bound hb hbc (coord c)
  have hKle : ∀ c x, |dd b (coord c) x| ≤ ∑ c, |K c| := fun c x => (hK c x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun c => |K c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)))
  have hkc : ∀ i, kinOne C.μ i C.ψ ≠ ∞ := fun i => ne_top_of_le_ne_top hk
    (Finset.single_le_sum (f := fun i => kinOne C.μ i C.ψ) (fun _ _ => zero_le) (Finset.mem_univ i))
  -- one particle
  have key : ∀ i, Integrable (fun z => Δ b (z i).1 / b (z i).1) C.law ∧ 0 ≤ (kinOne C.μ i C.ψ).toReal + ∫ z, Δ b (z i).1 / b (z i).1 ∂C.law := fun i => by
    have hGm : Measurable fun z : Fin n → Pt d q => Δ b (z i).1 / b (z i).1 := hfm.comp (hm i)
    have hactb : ∀ (c : Fin d) (k : ℕ) (z : C.Ω × (Fin n → Pt d q)), ((partFlow d q (Fin n) i (coord c)).prodRight C.μ).sdiff (fun z => b (z.2 i).1) k z
        = 4 ^ k * (b ((z.2 i).1 + step k • coord c) + b ((z.2 i).1 + (-step k) • coord c) - 2 * b (z.2 i).1) := fun c k z => by
      unfold Flow.sdiff Flow.prodRight partFlow
      simp [Pt.shift]
    have h1 := GCOT.barta (A := Fin d) (fun c => (partFlow d q (Fin n) i (coord c)).prodRight C.μ) (u := C.ψ) C.meas C.fin (hkc i)
      (B := fun z => b (z.2 i).1) (hb.continuous.measurable.comp ((hm i).comp measurable_snd)) (fun z => hb0 _) (M := M)
      (fun z => (le_abs_self _).trans (by simpa using hM (z.2 i).1)) (D := fun c z => dd b (coord c) (z.2 i).1) (C := ∑ c, |K c|)
      (fun c k z => by rw [hactb]; exact bound_second hb _ (hKle c) _ k)
      (fun c z => by simp_rw [hactb]; exact tendsto_second hb _ _) ?_ ?_
    · simp_rw [← laplacian_eq_dd hb] at h1
      rw [C.integrable_law hGm, C.integral_law hGm]
      exact h1
    · have h2 : ∀ᵐ z ∂C.law, b (z i).1 ≠ 0 := by
        have h3 := (C.marg_le_dens i).absolutelyContinuous.ae_le h0
        exact ae_of_ae_map (hm i).aemeasurable h3
      unfold Comp.law at h2
      have h3 := ae_of_ae_map measurable_snd.aemeasurable h2
      rw [ae_withDensity_iff C.measurable_sq] at h3
      filter_upwards [h3] with z hz hψ
      exact hz (by simpa using hψ)
    · simp_rw [← laplacian_eq_dd hb]
      have h2 : ∫⁻ z, ENNReal.ofReal (Δ b (z i).1 / b (z i).1) ∂C.law ≠ ∞ := by
        refine ne_top_of_le_ne_top hF ?_
        rw [← lintegral_map (f := fun x => ENNReal.ofReal (Δ b x / b x)) hfm.ennreal_ofReal (hm i)]
        exact lintegral_mono' (C.marg_le_dens i) le_rfl
      rw [C.lintegral_law hGm.ennreal_ofReal] at h2
      exact h2
  have hint : Integrable (fun x => Δ b x / b x) C.dens := by
    unfold Comp.dens
    exact integrable_finsetSum_measure.2 fun i _ => (integrable_map_measure hfm.aestronglyMeasurable (hm i).aemeasurable).2 (key i).1
  refine ⟨hint, ?_⟩
  rw [(C.integral_dens hfm hint).2]
  unfold Comp.kinetic kin
  rw [ENNReal.toReal_sum fun i _ => hkc i, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => (key i).2

end GCOT
