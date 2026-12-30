import GCOT.Polar
import GCOT.Pure

/-!
# Functions which are locally invariant under small translations

* `Flow.Reg.ae_invariant`: if `f_j → g` almost everywhere and `∫_O |∂f_j|² → 0`, then `g` is invariant
  under the flow in `O`, for dyadic times.
* `ae_const_of_shift`: a locally integrable function on a connected open set, which is locally invariant
  under small dyadic translations, is almost everywhere constant.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

namespace Flow

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma setLIntegral_act (t : ℝ) {A : Set Z} (hA : MeasurableSet A) {G : Z → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z in A, G (τ.act t z) ∂ν = ∫⁻ z in τ.act (-t) ⁻¹' A, G z ∂ν := by
  have hB : MeasurableSet (τ.act (-t) ⁻¹' A) := (τ.mp _).measurable hA
  rw [← lintegral_indicator hA, ← lintegral_indicator hB,
    ← (τ.mp t).lintegral_comp (hG.indicator hB)]
  refine lintegral_congr fun z => ?_
  by_cases h : z ∈ A
  · rw [indicator_of_mem h, indicator_of_mem]
    show τ.act (-t) (τ.act t z) ∈ A
    rwa [act_neg_act]
  · rw [indicator_of_notMem h, indicator_of_notMem]
    show ¬ τ.act (-t) (τ.act t z) ∈ A
    rwa [act_neg_act]

/-- Local version of the monotonicity of the difference quotients. -/
lemma local_incr_le {f : Z → E} (hf : Measurable f) {O : Set Z} (m : ℕ) :
    ∀ (k : ℕ) (A : Set Z), MeasurableSet A →
      (∀ z ∈ A, ∀ t, 0 ≤ t → t ≤ step k → τ.act t z ∈ O) →
      ∫⁻ z in A, ‖f (τ.act (step k) z) - f z‖ₑ ^ 2 ∂ν
        ≤ 4 ^ m * ∫⁻ z in O, ‖f (τ.act (step (k + m)) z) - f z‖ₑ ^ 2 ∂ν := by
  induction m with
  | zero =>
    intro k A hA h
    rw [pow_zero, one_mul, add_zero]
    refine lintegral_mono_set fun z hz => ?_
    have := h z hz 0 le_rfl (step_pos k).le
    rwa [τ.act_zero] at this
  | succ m ih =>
    intro k A hA h
    set s := step (k + 1) with hs
    have hs0 : 0 < s := step_pos _
    have hk : step k = s + s := step_succ k
    have hG : ∀ k, Measurable fun z => ‖f (τ.act (step k) z) - f z‖ₑ ^ 2 := fun k =>
      ((hf.comp (τ.mp _).measurable).sub hf).eNorm.pow_const 2
    have hB : MeasurableSet (τ.act (-s) ⁻¹' A) := (τ.mp _).measurable hA
    have h1 := ih (k + 1) A hA fun z hz t h0 h1 => h z hz t h0 (by rw [hk]; linarith)
    have h2 := ih (k + 1) _ hB fun z hz t h0 h1 => by
      have := h _ hz (t + s) (by linarith) (by rw [hk]; linarith)
      rwa [τ.act_add, act_act_neg] at this
    have e : k + 1 + m = k + (m + 1) := by ring
    rw [e] at h1 h2
    calc ∫⁻ z in A, ‖f (τ.act (step k) z) - f z‖ₑ ^ 2 ∂ν
        ≤ ∫⁻ z in A, (2 * ‖f (τ.act s (τ.act s z)) - f (τ.act s z)‖ₑ ^ 2
            + 2 * ‖f (τ.act s z) - f z‖ₑ ^ 2) ∂ν := by
          refine lintegral_mono fun z => ?_
          rw [hk, τ.act_add, ← mul_add]
          refine le_trans (le_of_eq ?_) (enorm_add_sq_le _ _)
          congr 2; abel
      _ = 2 * ∫⁻ z in τ.act (-s) ⁻¹' A, ‖f (τ.act s z) - f z‖ₑ ^ 2 ∂ν
            + 2 * ∫⁻ z in A, ‖f (τ.act s z) - f z‖ₑ ^ 2 ∂ν := by
          have hm : Measurable fun z => ‖f (τ.act s (τ.act s z)) - f (τ.act s z)‖ₑ ^ 2 :=
            (hG (k + 1)).comp (τ.mp s).measurable
          rw [lintegral_add_left (hm.const_mul 2), lintegral_const_mul _ hm,
            lintegral_const_mul _ (hG (k + 1)), ← setLIntegral_act s hA (hG (k + 1))]
      _ ≤ 2 * (4 ^ m * ∫⁻ z in O, ‖f (τ.act (step (k + (m + 1))) z) - f z‖ₑ ^ 2 ∂ν)
            + 2 * (4 ^ m * ∫⁻ z in O, ‖f (τ.act (step (k + (m + 1))) z) - f z‖ₑ ^ 2 ∂ν) := by
          gcongr
      _ = _ := by rw [pow_succ]; ring

/-- The increments of `f` in `A` are bounded by the derivative in `O`. -/
lemma Reg.local_incr_le_deriv {f : Z → E} (h : τ.Reg f) {O A : Set Z}
    (hA : MeasurableSet A) {k : ℕ} (hOA : ∀ z ∈ A, ∀ t, 0 ≤ t → t ≤ step k → τ.act t z ∈ O) :
    ∫⁻ z in A, ‖f (τ.act (step k) z) - f z‖ₑ ^ 2 ∂ν ≤ 2 * ∫⁻ z in O, ‖τ.deriv f z‖ₑ ^ 2 ∂ν := by
  have hlim : Tendsto (fun m => 2 * ∫⁻ z in O, ‖τ.deriv f z‖ₑ ^ 2 ∂ν
      + 2 * ∫⁻ z, ‖τ.dq (k + m) f z - τ.deriv f z‖ₑ ^ 2 ∂ν) atTop
      (𝓝 (2 * ∫⁻ z in O, ‖τ.deriv f z‖ₑ ^ 2 ∂ν + 2 * 0)) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ?_ (Or.inr (by simp)))
    exact h.tendsto_dq.comp (tendsto_add_atTop_nat k |>.congr fun m => add_comm _ _)
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun m => (local_incr_le h.meas m k A hA hOA).trans ?_
  have hq : ∀ z, 4 ^ m * ‖f (τ.act (step (k + m)) z) - f z‖ₑ ^ 2 ≤ ‖τ.dq (k + m) f z‖ₑ ^ 2 := by
    intro z
    have e : ‖τ.dq (k + m) f z‖ₑ ^ 2 = 4 ^ (k + m) * ‖f (τ.act (step (k + m)) z) - f z‖ₑ ^ 2 := by
      unfold dq
      rw [eNorm_smul, mul_pow, Real.eNorm_of_nonneg (by positivity)]
      congr 1
      rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e]
    gcongr
    · exact one_le_two.trans (by norm_num)
    · omega
  have hm1 : Measurable fun z => ‖f (τ.act (step (k + m)) z) - f z‖ₑ ^ 2 :=
    ((h.meas.comp (τ.mp _).measurable).sub h.meas).eNorm.pow_const 2
  have hm2 : Measurable fun z => ‖τ.deriv f z‖ₑ ^ 2 := (measurable_deriv f).eNorm.pow_const 2
  have hm3 : Measurable fun z => ‖τ.dq (k + m) f z - τ.deriv f z‖ₑ ^ 2 :=
    ((measurable_dq τ _ h.meas).sub (measurable_deriv f)).eNorm.pow_const 2
  rw [← lintegral_const_mul _ hm1]
  calc ∫⁻ z in O, 4 ^ m * ‖f (τ.act (step (k + m)) z) - f z‖ₑ ^ 2 ∂ν
      ≤ ∫⁻ z in O, (2 * ‖τ.deriv f z‖ₑ ^ 2 + 2 * ‖τ.dq (k + m) f z - τ.deriv f z‖ₑ ^ 2) ∂ν := by
        refine lintegral_mono fun z => (hq z).trans ?_
        rw [← mul_add]
        refine le_trans (le_of_eq ?_) (enorm_add_sq_le _ _)
        congr 2; abel
    _ = 2 * ∫⁻ z in O, ‖τ.deriv f z‖ₑ ^ 2 ∂ν
          + 2 * ∫⁻ z in O, ‖τ.dq (k + m) f z - τ.deriv f z‖ₑ ^ 2 ∂ν := by
        rw [lintegral_add_left (hm2.const_mul 2), lintegral_const_mul _ hm2, lintegral_const_mul _ hm3]
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- **Invariance of limits of functions whose derivative tends to zero.** -/
theorem ae_invariant {f : ℕ → Z → E} (h : ∀ j, τ.Reg (f j)) {g : Z → E}
    (hg : ∀ᵐ z ∂ν, Tendsto (fun j => f j z) atTop (𝓝 (g z))) {O A : Set Z} (_hO : MeasurableSet O)
    (hA : MeasurableSet A) {k : ℕ} (hOA : ∀ z ∈ A, ∀ t, 0 ≤ t → t ≤ step k → τ.act t z ∈ O)
    (h0 : Tendsto (fun j => ∫⁻ z in O, ‖τ.deriv (f j) z‖ₑ ^ 2 ∂ν) atTop (𝓝 0)) :
    ∀ᵐ z ∂ν, z ∈ A → g (τ.act (step k) z) = g z := by
  have hm : ∀ j, Measurable fun z => ‖f j (τ.act (step k) z) - f j z‖ₑ ^ 2 := fun j =>
    (((h j).meas.comp (τ.mp _).measurable).sub (h j).meas).eNorm.pow_const 2
  have h1 : ∫⁻ z in A, liminf (fun j => ‖f j (τ.act (step k) z) - f j z‖ₑ ^ 2) atTop ∂ν = 0 := by
    refine le_antisymm ((lintegral_liminf_le hm).trans ?_) zero_le
    have h2 : Tendsto (fun j => 2 * ∫⁻ z in O, ‖τ.deriv (f j) z‖ₑ ^ 2 ∂ν) atTop (𝓝 (2 * 0)) :=
      ENNReal.Tendsto.const_mul h0 (Or.inr (by simp))
    rw [mul_zero] at h2
    rw [← h2.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun j => (h j).local_incr_le_deriv hA hOA)
  rw [lintegral_eq_zero_iff (Measurable.liminf hm)] at h1
  have h3 := (ae_restrict_iff' hA).1 h1
  filter_upwards [h3, hg, (τ.mp (step k)).quasiMeasurePreserving.ae hg] with z a1 a2 a3 hz
  have a4 := a1 hz
  have a5 : Tendsto (fun j => ‖f j (τ.act (step k) z) - f j z‖ₑ ^ 2) atTop
      (𝓝 (‖g (τ.act (step k) z) - g z‖ₑ ^ 2)) :=
    ((ENNReal.continuous_pow 2).tendsto _).comp ((a3.sub a2).eNorm)
  rw [a5.liminf_eq] at a4
  have a6 : ‖g (τ.act (step k) z) - g z‖ₑ = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 a4
  exact sub_eq_zero.1 (eNorm_eq_zero.1 a6)

end Flow

section constancy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- Local version. -/
lemma ae_const_ball {f : V → ℝ} (hf : LocallyIntegrable f μ) {ι : Type*} {b : ι → V}
    (hb : Submodule.span ℝ (range b) = ⊤) {x₀ : V} {r : ℝ}
    (h : ∀ a, ∃ k₀, ∀ k ≥ k₀, ∀ᵐ y ∂μ, y ∈ Metric.ball x₀ r → f (y + step k • b a) = f y) :
    ∃ c, ∀ᵐ y ∂μ, y ∈ Metric.ball x₀ (r / 2) → f y = c := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, Eventually.of_forall fun y hy => by
      rw [Metric.ball_eq_empty.2 (by linarith)] at hy; exact absurd hy (notMem_empty _)⟩
  -- mollifiers
  let φ : ℕ → ContDiffBump (0 : V) := fun n =>
    ⟨r / 4 * (1 / (n + 1 : ℝ)), r / 2 * (1 / (n + 1 : ℝ)), by positivity, by gcongr; norm_num⟩
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul (r / 2)
    rwa [mul_zero] at this
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := μ) (φ := φ)
    (l := atTop) (K := 2) hφ (Eventually.of_forall fun n => by
      show r / 2 * (1 / (n + 1 : ℝ)) ≤ 2 * (r / 4 * (1 / (n + 1 : ℝ)))
      linarith) hf
  set m : ℕ → V → ℝ := fun n => convolution ((φ n).normed μ) f (ContinuousLinearMap.lsmul ℝ ℝ) μ with hm
  have hdiff : ∀ n, Differentiable ℝ (m n) := fun n =>
    ((φ n).hasCompactSupport_normed.contDiff_convolution_left (n := 1) _
      (φ n).contDiff_normed hf).differentiable (by norm_num)
  have hinv : ∀ n, ∀ x ∈ Metric.ball x₀ (r / 2), ∀ a, ∃ k₀, ∀ k ≥ k₀,
      m n (x + step k • b a) = m n x := by
    intro n x hx a
    obtain ⟨k₀, hk⟩ := h a
    refine ⟨k₀, fun k hkk => ?_⟩
    rw [hm]
    simp only [convolution_def]
    refine integral_congr_ae ?_
    have h1 : ∀ᵐ t ∂μ, x - t ∈ Metric.ball x₀ r → f (x - t + step k • b a) = f (x - t) :=
      (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae (hk k hkk)
    filter_upwards [h1] with t ht
    by_cases h2 : t ∈ Metric.ball (0 : V) (φ n).rOut
    · have h3 : x - t ∈ Metric.ball x₀ r := by
        rw [mem_ball_iff_norm] at hx h2 ⊢
        have : (φ n).rOut ≤ r / 2 := by
          show r / 2 * (1 / (n + 1 : ℝ)) ≤ r / 2
          have : 1 / (n + 1 : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
          nlinarith
        calc ‖x - t - x₀‖ = ‖(x - x₀) - (t - 0)‖ := by congr 1; abel
          _ ≤ ‖x - x₀‖ + ‖t - 0‖ := norm_sub_le _ _
          _ < r := by linarith
      have h4 := ht h3
      have h5 : x + step k • b a - t = x - t + step k • b a := by abel
      rw [h5, h4]
    · have h3 : (φ n).normed μ t = 0 := by
        by_contra h4
        have : t ∈ Function.support ((φ n).normed μ) := h4
        rw [(φ n).support_normed_eq] at this
        exact h2 this
      rw [h3]; simp
  have hconst : ∀ n, ∀ x ∈ Metric.ball x₀ (r / 2), m n x = m n x₀ := by
    intro n x hx
    refine Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (convex_ball x₀ (r / 2)).isPreconnected (hdiff n).differentiableOn ?_ hx
      (Metric.mem_ball_self (by positivity))
    intro y hy
    have h1 : ∀ a, fderiv ℝ (m n) y (b a) = 0 := by
      intro a
      obtain ⟨k₀, hk⟩ := hinv n y hy a
      have h2 := ((hdiff n) y).hasFDerivAt.lim (b a) (c := fun k : ℕ => (2 : ℝ) ^ k) (l := atTop)
        (by simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop k₀] with k hk'
      have e : ((2 : ℝ) ^ k)⁻¹ = step k := by unfold step; simp
      rw [e, hk k hk', sub_self, smul_zero]
    show fderiv ℝ (m n) y = 0
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v ∈ Submodule.span ℝ (range b) := by rw [hb]; trivial
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; simpa using h1 a
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]; simp
    | smul c x _ hx => rw [map_smul, hx]; simp
  -- conclusion
  by_cases hne : ∃ y ∈ Metric.ball x₀ (r / 2), Tendsto (fun n => m n y) atTop (𝓝 (f y))
  · obtain ⟨y, hy, hy'⟩ := hne
    refine ⟨f y, ?_⟩
    filter_upwards [hlim] with x hx hxr
    refine tendsto_nhds_unique hx (hy'.congr fun n => ?_)
    rw [hconst n y hy, ← hconst n x hxr]
  · push Not at hne
    refine ⟨0, ?_⟩
    filter_upwards [hlim] with x hx hxr
    exact absurd hx (hne x hxr)

/-- **A function which is locally invariant under small translations is constant** on every connected
open set. -/
theorem ae_const_of_shift {f : V → ℝ} (hf : LocallyIntegrable f μ) {ι : Type*} {b : ι → V}
    (hb : Submodule.span ℝ (range b) = ⊤) {O : Set V} (hO : IsOpen O) (hOc : IsPreconnected O)
    (h : ∀ x ∈ O, ∃ r > 0, ∀ a, ∃ k₀, ∀ k ≥ k₀, ∀ᵐ y ∂μ, y ∈ Metric.ball x r →
      f (y + step k • b a) = f y) : ∃ c, ∀ᵐ y ∂μ, y ∈ O → f y = c := by
  classical
  have h1 : ∀ x ∈ O, ∃ r > 0, ∃ c, ∀ᵐ y ∂μ, y ∈ Metric.ball x r → f y = c := by
    intro x hx
    obtain ⟨r, hr, h2⟩ := h x hx
    obtain ⟨c, hc⟩ := ae_const_ball μ hf hb h2
    exact ⟨r / 2, by positivity, c, hc⟩
  rcases O.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · exact ⟨0, Eventually.of_forall fun y hy => by rw [he] at hy; exact absurd hy (notMem_empty _)⟩
  choose! R hR c hc using h1
  have hloc : ∀ x ∈ O, ∀ y ∈ O, y ∈ Metric.ball x (R x) → c y = c x := by
    intro x hx y hy hyx
    have hopen : IsOpen (Metric.ball x (R x) ∩ Metric.ball y (R y)) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have hpos : 0 < μ (Metric.ball x (R x) ∩ Metric.ball y (R y)) :=
      hopen.measure_pos μ ⟨y, hyx, Metric.mem_ball_self (hR y hy)⟩
    have h2 : ∀ᵐ z ∂μ, z ∈ Metric.ball x (R x) ∩ Metric.ball y (R y) → c y = c x := by
      filter_upwards [hc x hx, hc y hy] with z a1 a2 hz
      rw [← a1 hz.1, ← a2 hz.2]
    by_contra h3
    have h4 : μ (Metric.ball x (R x) ∩ Metric.ball y (R y)) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 h2)
      intro z hz h5; exact h3 (h5 hz)
    exact hpos.ne' h4
  have hd : ∀ x ∈ O, HasFDerivAt c (0 : V →L[ℝ] ℝ) x := by
    intro x hx
    refine (hasFDerivAt_const (c x) x).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hx, Metric.ball_mem_nhds x (hR x hx)] with y hy hy'
    exact hloc x hx y hy hy'
  have hconst : ∀ x ∈ O, c x = c x₀ := fun x hx =>
    hO.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hOc
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y hy).fderiv) hx hx₀
  refine ⟨c x₀, ?_⟩
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxO : x ∈ O := by by_contra h2; exact hx fun h3 => absurd h3 h2
  refine ⟨{y | ¬ (y ∈ O → f y = c x₀)} ∩ Metric.ball x (R x),
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x (hR x hxO)), ?_⟩
  refine measure_mono_null ?_ (ae_iff.1 (hc x hxO))
  rintro y ⟨hy, hy'⟩ h2
  exact hy fun _ => by rw [h2 hy', hconst x hxO]

end constancy

/-! ### Configurations with fixed spins -/

section conf

variable {d q n : ℕ}

/-- The configuration with the positions `x` and the spins `σ`. -/
def withSpin (σ : Fin n → Fin q) (x : Fin n → X d) : Fin n → Pt d q := fun i => (x i, σ i)

lemma measurable_withSpin (σ : Fin n → Fin q) : Measurable (withSpin (d := d) σ) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).prodMk measurable_const

lemma moveOne_withSpin (σ : Fin n → Fin q) (x : Fin n → X d) (i : Fin n) (v : X d) :
    moveOne i v (withSpin σ x) = withSpin σ (x + Pi.single i v) := by
  ext1 j
  rw [moveOne_apply]
  split_ifs with h
  · subst h; simp [withSpin, Pt.shift]
  · simp [withSpin, h]

/-- Almost everywhere on the space of configurations. -/
lemma ae_conf {p : (Fin n → Pt d q) → Prop} :
    (∀ᵐ z ∂(confMeas d q (Fin n)), p z) ↔
      ∀ σ : Fin n → Fin q, ∀ᵐ x : Fin n → X d, p (withSpin σ x) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow (X d) (Fin q) (Fin n)
    (fun _ => volume) (fun _ => Measure.count)
  set e := MeasurableEquiv.arrowProdEquivProdArrow (X d) (Fin q) (Fin n) with he
  set ν : Measure (Fin n → Fin q) := Measure.pi fun _ => Measure.count with hν
  have hs : ∀ σ : Fin n → Fin q, ν {σ} ≠ 0 := by
    intro σ; rw [hν, Measure.pi_singleton]; simp
  have h1 : (∀ᵐ z ∂(confMeas d q (Fin n)), p z) ↔
      ∀ᵐ y ∂((volume : Measure (Fin n → X d)).prod ν), p (e.symm y) := by
    constructor
    · intro h; exact (hmp.symm e).quasiMeasurePreserving.ae h
    · intro h
      have := hmp.quasiMeasurePreserving.ae h
      filter_upwards [this] with z hz
      rwa [e.symm_apply_apply] at hz
  rw [h1]
  have h2 : ∀ σ x, e.symm (x, σ) = withSpin (d := d) σ x := fun σ x => rfl
  constructor
  · intro h σ
    have h3 := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
    have h4 : ∀ᵐ σ ∂ν, ∀ᵐ x : Fin n → X d, p (withSpin σ x) := h3
    by_contra h5
    exact hs σ (measure_mono_null (by intro σ' h'; rw [mem_singleton_iff.1 h']; exact h5) (ae_iff.1 h4))
  · intro h
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ σ : Fin n → Fin q, {x | ¬ p (withSpin σ x)} ×ˢ {σ}) ?_ ?_
    · rintro ⟨x, σ⟩ hx
      exact mem_iUnion.2 ⟨σ, hx, rfl⟩
    · refine measure_iUnion_null fun σ => ?_
      rw [Measure.prod_prod, ae_iff.1 (h σ), zero_mul]

/-- The configurations with spins `σ` and positions in `O`. -/
def overSet (σ : Fin n → Fin q) (O : Set (Fin n → X d)) : Set (Fin n → Pt d q) :=
  {z | (fun i => (z i).2) = σ ∧ (fun i => (z i).1) ∈ O}

lemma measurableSet_overSet (σ : Fin n → Fin q) {O : Set (Fin n → X d)} (hO : MeasurableSet O) :
    MeasurableSet (overSet σ O) := by
  have h1 : Measurable fun z : Fin n → Pt d q => fun i => (z i).2 :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  have h2 : Measurable fun z : Fin n → Pt d q => fun i => (z i).1 :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  exact (h1 (measurableSet_singleton σ)).inter (h2 hO)

lemma withSpin_mem {σ : Fin n → Fin q} {O : Set (Fin n → X d)} {x : Fin n → X d} :
    withSpin σ x ∈ overSet σ O ↔ x ∈ O := by
  unfold overSet withSpin; simp

/-- The coordinate vectors of the space of configurations. -/
lemma span_coord : Submodule.span ℝ (range fun a : Σ _ : Fin n, Fin d =>
    (Pi.single a.1 (coord a.2) : Fin n → X d)) = ⊤ := by
  have h := (Pi.basis fun _ : Fin n => (EuclideanSpace.basisFun (Fin d) ℝ).toBasis).span_eq
  rw [← h]
  congr 2
  ext1 a
  rw [Pi.basis_apply]
  simp

/-- **Constancy on connected sets of configurations.** -/
theorem conf_ae_const {g : (Fin n → Pt d q) → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ z, |g z| ≤ C)
    {σ : Fin n → Fin q} {O : Set (Fin n → X d)} (hO : IsOpen O) (hOc : IsPreconnected O)
    (h : ∀ x ∈ O, ∃ r > 0, ∀ i c, ∃ k₀, ∀ k ≥ k₀, ∀ᵐ z ∂(confMeas d q (Fin n)),
      z ∈ overSet σ (Metric.ball x r) →
        g ((partFlow d q (Fin n) i (coord c)).act (step k) z) = g z) :
    ∃ a, ∀ᵐ x : Fin n → X d, x ∈ O → g (withSpin σ x) = a := by
  have hgm : Measurable fun x : Fin n → X d => g (withSpin σ x) := hg.comp (measurable_withSpin σ)
  have hint : LocallyIntegrable (fun x : Fin n → X d => g (withSpin σ x)) volume := by
    refine (locallyIntegrable_const C).mono hgm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hC _).trans (le_abs_self C)
  refine ae_const_of_shift volume hint span_coord hO hOc fun x hx => ?_
  obtain ⟨r, hr, h1⟩ := h x hx
  refine ⟨r, hr, fun a => ?_⟩
  obtain ⟨k₀, hk⟩ := h1 a.1 a.2
  refine ⟨k₀, fun k hkk => ?_⟩
  filter_upwards [ae_conf.1 (hk k hkk) σ] with y hy hyr
  have h2 := hy (withSpin_mem.2 hyr)
  have h3 : (partFlow d q (Fin n) a.1 (coord a.2)).act (step k) (withSpin σ y)
      = withSpin σ (y + step k • (Pi.single a.1 (coord a.2) : Fin n → X d)) := by
    show moveOne a.1 (step k • coord a.2) (withSpin σ y) = _
    rw [moveOne_withSpin]
    congr 2
    rw [← Pi.single_smul]
  rw [← h3, h2]

end conf

end GCOT
