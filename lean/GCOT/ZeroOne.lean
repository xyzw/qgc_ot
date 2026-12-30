import GCOT.LocConst

/-!
# A zero-one law

Let `u ≥ 0` and `v` be two functions of finite kinetic energy on the space of configurations, and let `O`
be a connected open set (for fixed spins) in which `v` is locally bounded from below by positive constants.
If `∂ log (u/v) ∈ L²(O)`, that is `∫_O (v ∂u - u ∂v)² / u² < ∞`, then either `u = 0` almost everywhere on `O` or
`u > 0` almost everywhere on `O` (`zero_one`).

As a consequence, if moreover `u > 0` and `u ∂f = f ∂u`, then `f` is proportional to `u` (`proportional`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### The logarithmic cut-off -/

/-- The function `(log (ε m + u) - log (ε m)) / (j+1)` with `m = max v δ` and `ε = exp (-(j+1))`. -/
noncomputable def logF (δ : ℝ) (j : ℕ) (w : ℂ) : ℝ :=
  (Real.log (Real.exp (-(j + 1 : ℝ)) * max w.im δ + w.re)
    - Real.log (Real.exp (-(j + 1 : ℝ)) * max w.im δ)) / (j + 1 : ℝ)

/-- The half plane `{u ≥ 0}`. -/
def halfP : Set ℂ := {w | 0 ≤ w.re}

lemma measurable_logF (δ : ℝ) (j : ℕ) : Measurable (logF δ j) := by
  have h1 : Measurable fun w : ℂ => Real.exp (-(j + 1 : ℝ)) * max w.im δ :=
    (Complex.measurable_im.max measurable_const).const_mul _
  exact ((Real.measurable_log.comp (h1.add Complex.measurable_re)).sub
    (Real.measurable_log.comp h1)).div_const _

lemma logF_zero (δ : ℝ) (j : ℕ) : logF δ j 0 = 0 := by simp [logF]

lemma logF_of_re {δ : ℝ} {j : ℕ} {w : ℂ} (h : w.re = 0) : logF δ j w = 0 := by simp [logF, h]

lemma abs_log_sub_le {κ a b : ℝ} (hκ : 0 < κ) (ha : κ ≤ a) (hb : κ ≤ b) :
    |Real.log a - Real.log b| ≤ κ⁻¹ * |a - b| := by
  have key : ∀ {a b : ℝ}, κ ≤ a → κ ≤ b → Real.log a - Real.log b ≤ κ⁻¹ * |a - b| := by
    intro a b ha hb
    have ha0 : 0 < a := hκ.trans_le ha
    have hb0 : 0 < b := hκ.trans_le hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have h2 : a / b - 1 = b⁻¹ * (a - b) := by field_simp
    rw [h2] at h1
    refine h1.trans ?_
    calc b⁻¹ * (a - b) ≤ b⁻¹ * |a - b| := by gcongr; exact le_abs_self _
      _ ≤ κ⁻¹ * |a - b| := by gcongr
  rw [abs_le]
  constructor
  · have := key hb ha
    rw [abs_sub_comm] at this
    linarith
  · exact key ha hb

lemma lipschitz_logF {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (logF δ j) halfP := by
  set ε := Real.exp (-(j + 1 : ℝ)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  set κ := ε * δ with hκ
  have hκ0 : 0 < κ := by positivity
  have hJ : (0 : ℝ) < j + 1 := by positivity
  refine ⟨Real.toNNReal ((κ⁻¹ * (ε + 1) + κ⁻¹ * ε) / (j + 1)),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  have hx0 : 0 ≤ x.re := hx
  have hy0 : 0 ≤ y.re := hy
  have hmx : κ ≤ ε * max x.im δ := by rw [hκ]; gcongr; exact le_max_right _ _
  have hmy : κ ≤ ε * max y.im δ := by rw [hκ]; gcongr; exact le_max_right _ _
  have him : |max x.im δ - max y.im δ| ≤ ‖x - y‖ := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := Complex.abs_im_le_norm (x - y)
    rwa [Complex.sub_im] at this
  have hre : |x.re - y.re| ≤ ‖x - y‖ := by
    have := Complex.abs_re_le_norm (x - y)
    rwa [Complex.sub_re] at this
  have h1 := abs_log_sub_le hκ0 (a := ε * max x.im δ + x.re) (b := ε * max y.im δ + y.re)
    (by linarith) (by linarith)
  have h2 := abs_log_sub_le hκ0 hmx hmy
  have h3 : |ε * max x.im δ - ε * max y.im δ| ≤ ε * ‖x - y‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos hε0]; gcongr
  have h4 : |ε * max x.im δ + x.re - (ε * max y.im δ + y.re)| ≤ (ε + 1) * ‖x - y‖ := by
    have : ε * max x.im δ + x.re - (ε * max y.im δ + y.re)
        = (ε * max x.im δ - ε * max y.im δ) + (x.re - y.re) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    linarith
  unfold logF
  rw [← hε, ← sub_div, abs_div, abs_of_pos hJ, div_mul_eq_mul_div]
  gcongr
  have e : ∀ a b a' b' : ℝ, a - b - (a' - b') = (a - a') - (b - b') := fun _ _ _ _ => by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  calc _ ≤ κ⁻¹ * ((ε + 1) * ‖x - y‖) + κ⁻¹ * (ε * ‖x - y‖) := by
        refine add_le_add (h1.trans ?_) (h2.trans ?_) <;> gcongr
    _ = _ := by ring

/-- The derivative of `logF` in the region `{v > δ}`. -/
noncomputable def logF' (j : ℕ) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  (j + 1 : ℝ)⁻¹ • ((Real.exp (-(j + 1 : ℝ)) * w.im + w.re)⁻¹ •
      (Real.exp (-(j + 1 : ℝ)) • Complex.imCLM + Complex.reCLM)
    - (Real.exp (-(j + 1 : ℝ)) * w.im)⁻¹ • (Real.exp (-(j + 1 : ℝ)) • Complex.imCLM))

lemma hasFDerivWithinAt_logF {δ : ℝ} (hδ : 0 < δ) (j : ℕ) {w : ℂ} (hw : w ∈ halfP) (hw' : δ < w.im) :
    HasFDerivWithinAt (logF δ j) (logF' j w) halfP w := by
  set ε := Real.exp (-(j + 1 : ℝ)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hw0 : 0 ≤ w.re := hw
  have hv : 0 < w.im := hδ.trans hw'
  have h1 : HasFDerivAt (fun w : ℂ => ε * w.im) (ε • Complex.imCLM) w :=
    Complex.imCLM.hasFDerivAt.const_mul ε
  have h2 : HasFDerivAt (fun w : ℂ => ε * w.im + w.re) (ε • Complex.imCLM + Complex.reCLM) w :=
    h1.add Complex.reCLM.hasFDerivAt
  have h3 := h2.log (by positivity)
  have h4 := h1.log (by positivity)
  have h5 := (h3.sub h4).const_mul ((j + 1 : ℝ)⁻¹)
  refine (h5.congr_of_eventuallyEq ?_).hasFDerivWithinAt
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hw')] with x hx
  unfold logF
  rw [max_eq_left hx.le, div_eq_inv_mul]
  rfl

lemma logF'_apply (j : ℕ) {w a : ℂ} (hw : 0 ≤ w.re) (hw' : 0 < w.im) :
    logF' j w a = (j + 1 : ℝ)⁻¹ * ((w.im * a.re - w.re * a.im)
      / (w.im * (Real.exp (-(j + 1 : ℝ)) * w.im + w.re))) := by
  have hε0 : 0 < Real.exp (-(j + 1 : ℝ)) := Real.exp_pos _
  have h1 : Real.exp (-(j + 1 : ℝ)) * w.im + w.re ≠ 0 := by positivity
  unfold logF'
  simp only [smul_apply, sub_apply, add_apply, Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul]
  field_simp
  ring

lemma tendsto_logF {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun j => logF δ j w) atTop (𝓝 1) := by
  have hm : 0 < max w.im δ := hδ.trans_le (le_max_right _ _)
  have hJ : Tendsto (fun j : ℕ => ((j : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hε : Tendsto (fun j : ℕ => Real.exp (-(j + 1 : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hJ
  have h1 : Tendsto (fun j : ℕ => Real.log (Real.exp (-(j + 1 : ℝ)) * max w.im δ + w.re)
      - Real.log (max w.im δ)) atTop (𝓝 (Real.log (0 * max w.im δ + w.re) - Real.log (max w.im δ))) := by
    refine Tendsto.sub ?_ tendsto_const_nhds
    exact (Real.continuousAt_log (by simp [hw.ne'])).tendsto.comp
      ((hε.mul_const _).add tendsto_const_nhds)
  have h2 := (h1.mul (tendsto_inv_atTop_zero.comp hJ)).add_const 1
  rw [mul_zero, zero_add] at h2
  refine h2.congr fun j => ?_
  have hJ0 : (j : ℝ) + 1 ≠ 0 := by positivity
  unfold logF
  rw [Real.log_mul (Real.exp_pos _).ne' hm.ne', Real.log_exp]
  simp only [Function.comp]
  field_simp
  ring

/-! ### The zero-one law -/

variable {d q n : ℕ}

/-- `f` has a finite kinetic energy on the space of configurations. -/
def ConfReg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (f : (Fin n → Pt d q) → E) : Prop :=
  ∀ i c, (partFlow d q (Fin n) i (coord c)).Reg f

/-- The partial derivative in the direction `c` with respect to the particle `i`. -/
noncomputable abbrev pd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (i : Fin n) (c : Fin d)
    (f : (Fin n → Pt d q) → E) : (Fin n → Pt d q) → E :=
  (partFlow d q (Fin n) i (coord c)).deriv f

lemma act_mem_over {σ : Fin n → Fin q} {x : Fin n → X d} {r : ℝ} {i : Fin n} {c : Fin d} {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ r) {z : Fin n → Pt d q} (hz : z ∈ overSet σ (Metric.ball x r)) :
    (partFlow d q (Fin n) i (coord c)).act t z ∈ overSet σ (Metric.ball x (2 * r)) := by
  obtain ⟨h1, h2⟩ := hz
  have e : z = withSpin σ fun j => (z j).1 := by
    ext1 j; exact Prod.ext rfl (congrFun h1 j)
  have h3 : (partFlow d q (Fin n) i (coord c)).act t z
      = withSpin σ ((fun j => (z j).1) + (Pi.single i (t • coord c) : Fin n → X d)) := by
    show moveOne i (t • coord c) z = _
    nth_rewrite 1 [e]
    rw [moveOne_withSpin]
  rw [h3, withSpin_mem]
  rw [mem_ball_iff_norm] at h2 ⊢
  have h4 : ‖(Pi.single i (t • coord c) : Fin n → X d)‖ ≤ r := by
    rw [pi_norm_le_iff_of_nonneg (ht.trans ht')]
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, norm_smul, Real.norm_of_nonneg ht]
      simpa [coord] using ht'
    · rw [Pi.single_eq_of_ne hj, norm_zero]; exact ht.trans ht'
  calc _ = ‖((fun j => (z j).1) - x) + (Pi.single i (t • coord c) : Fin n → X d)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ < 2 * r := by linarith

/-- **Zero-one law.** -/
theorem zero_one {u v : (Fin n → Pt d q) → ℝ} (hu : ConfReg u) (hv : ConfReg v) (hu0 : ∀ z, 0 ≤ u z)
    {σ : Fin n → Fin q} {O : Set (Fin n → X d)} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hv0 : ∀ x ∈ O, ∃ r > 0, ∃ δ > 0, ∀ᵐ y : Fin n → X d, y ∈ Metric.ball x r → δ < v (withSpin σ y))
    (hI : ∀ i c, ∫⁻ z in overSet σ O, ENNReal.ofReal
      ((v z * pd i c u z - u z * pd i c v z) ^ 2 / u z ^ 2) ∂(confMeas d q (Fin n)) ≠ ∞) :
    (∀ᵐ x : Fin n → X d, x ∈ O → u (withSpin σ x) = 0) ∨
      ∀ᵐ x : Fin n → X d, x ∈ O → 0 < u (withSpin σ x) := by
  classical
  set g : (Fin n → Pt d q) → ℝ := fun z => if 0 < u z then 1 else 0 with hg
  rcases O.eq_empty_or_nonempty with he | ⟨x₀, _⟩
  · exact Or.inl (Eventually.of_forall fun x hx => by rw [he] at hx; exact absurd hx (notMem_empty _))
  by_cases hn : Nonempty (Fin n × Fin d)
  swap
  · -- the space of configurations is a point
    have hs : Subsingleton (Fin n → X d) := by
      rw [not_nonempty_iff, isEmpty_prod] at hn
      rcases hn with h | h
      · infer_instance
      · exact ⟨fun a b => by ext i c; exact h.elim c⟩
    rcases (hu0 (withSpin σ x₀)).eq_or_lt with h | h
    · exact Or.inl (Eventually.of_forall fun x _ => by rw [Subsingleton.elim x x₀, ← h])
    · exact Or.inr (Eventually.of_forall fun x _ => by rwa [Subsingleton.elim x x₀])
  obtain ⟨i₀, c₀⟩ := hn
  have hum : Measurable u := (hu i₀ c₀).meas
  have hgm : Measurable g := Measurable.ite (measurableSet_lt measurable_const hum)
    measurable_const measurable_const
  obtain ⟨a, ha⟩ := conf_ae_const hgm (C := 1) (fun z => by rw [hg]; dsimp only; split_ifs <;> simp)
    (σ := σ) hO hOc (by
    intro x hx
    obtain ⟨r₁, hr₁, δ, hδ, h1⟩ := hv0 x hx
    obtain ⟨r₂, hr₂, h2⟩ := Metric.isOpen_iff.1 hO x hx
    set r := min r₁ r₂ / 2 with hr
    have hr0 : 0 < r := by positivity
    have h2r : 2 * r = min r₁ r₂ := by rw [hr]; ring
    refine ⟨r, hr0, fun i c => ?_⟩
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (tendsto_step.eventually (ge_mem_nhds hr0))
    refine ⟨k₀, fun k hk => ?_⟩
    set O' := overSet (d := d) σ (Metric.ball x (2 * r)) with hO'
    have hO'm : MeasurableSet O' := measurableSet_overSet σ Metric.isOpen_ball.measurableSet
    have hO'O : O' ⊆ overSet σ O := by
      rintro z ⟨h3, h4⟩
      refine ⟨h3, h2 (Metric.ball_subset_ball ?_ h4)⟩
      rw [h2r]; exact min_le_right _ _
    have hv1 : ∀ᵐ z ∂(confMeas d q (Fin n)), z ∈ O' → δ < v z := by
      rw [ae_conf]
      intro σ'
      by_cases hσ : σ' = σ
      · subst hσ
        filter_upwards [h1] with y hy hy'
        refine hy (Metric.ball_subset_ball ?_ (withSpin_mem.1 hy'))
        rw [h2r]; exact min_le_left _ _
      · refine Eventually.of_forall fun y hy => absurd ?_ hσ
        exact hy.1
    set τ := partFlow d q (Fin n) i (coord c) with hτ
    have hcpl : ∀ z, Flow.cpl u v z ∈ halfP := hu0
    have hreg : ∀ j, τ.Reg (logF δ j ∘ Flow.cpl u v) := fun j => by
      obtain ⟨K, hK⟩ := lipschitz_logF hδ j
      exact ((hu i c).cpl (hv i c)).comp (measurable_logF δ j) hcpl (by simp [halfP]) (logF_zero δ j) hK
    refine Flow.ae_invariant hreg (g := g) ?_ hO'm
      (measurableSet_overSet σ Metric.isOpen_ball.measurableSet)
      (fun z hz t ht ht' => act_mem_over ht (ht'.trans (hk₀ k hk)) hz) ?_
    · refine Eventually.of_forall fun z => ?_
      rw [hg]
      dsimp only
      split_ifs with h3
      · exact tendsto_logF hδ h3
      · have h4 : u z = 0 := le_antisymm (not_lt.1 h3) (hu0 z)
        refine tendsto_const_nhds.congr fun j => ?_
        exact (logF_of_re (w := Flow.cpl u v z) h4).symm
    · -- the derivative tends to zero
      set I := ∫⁻ z in overSet σ O, ENNReal.ofReal
        ((v z * pd i c u z - u z * pd i c v z) ^ 2 / u z ^ 2) ∂(confMeas d q (Fin n)) with hIdef
      have hmI : Measurable fun z => ENNReal.ofReal
          ((v z * pd i c u z - u z * pd i c v z) ^ 2 / u z ^ 2) := by
        have m1 := Flow.measurable_deriv (τ := τ) u
        have m2 := Flow.measurable_deriv (τ := τ) v
        have m3 := (hv i c).meas
        exact ((((m3.mul m1).sub (hum.mul m2)).pow_const 2).div (hum.pow_const 2)).ennreal_ofReal
      have hb : ∀ j, ∫⁻ z in O', ‖τ.deriv (logF δ j ∘ Flow.cpl u v) z‖ₑ ^ 2 ∂(confMeas d q (Fin n))
          ≤ ENNReal.ofReal (((j + 1 : ℝ)⁻¹ * δ⁻¹) ^ 2) * I := by
        intro j
        rw [hIdef, ← lintegral_const_mul _ hmI]
        refine le_trans (lintegral_mono_ae ?_) (lintegral_mono_set hO'O)
        rw [ae_restrict_iff' hO'm]
        filter_upwards [Flow.deriv_comp ((hu i c).cpl (hv i c)) hcpl (hreg j),
          (hu i c).deriv_cpl (hv i c), (hu i c).deriv_eq_zero, hv1] with z a1 a2 a3 a4 hz
        have hvz := a4 hz
        have hv0z : 0 < v z := hδ.trans hvz
        have h5 := a1 _ (hasFDerivWithinAt_logF hδ j (hcpl z) hvz)
        rw [h5, a2, logF'_apply j (hu0 z) hv0z, Flow.enorm_real_sq,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        show ((j + 1 : ℝ)⁻¹ * ((v z * τ.deriv u z - u z * τ.deriv v z)
          / (v z * (Real.exp (-(j + 1 : ℝ)) * v z + u z)))) ^ 2 ≤ _
        rcases (hu0 z).eq_or_lt with h6 | h6
        · have h7 : τ.deriv u z = 0 := a3 h6.symm
          rw [h7, ← h6]; simp
        · have hε : 0 < Real.exp (-(j + 1 : ℝ)) := Real.exp_pos _
          rw [mul_pow, mul_pow, mul_assoc, div_pow, mul_pow]
          gcongr
          have e : ∀ N : ℝ, δ⁻¹ ^ 2 * (N / u z ^ 2) = N / (δ ^ 2 * u z ^ 2) := fun N => by
            field_simp
          rw [e]
          gcongr
          nlinarith [mul_pos hε hv0z]
      have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (((j + 1 : ℝ)⁻¹ * δ⁻¹) ^ 2) * I) atTop (𝓝 0) := by
        have h3 : Tendsto (fun j : ℕ => ((j + 1 : ℝ)⁻¹ * δ⁻¹) ^ 2) atTop (𝓝 ((0 * δ⁻¹) ^ 2)) :=
          ((tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const _).pow 2
        have h4 := ENNReal.Tendsto.mul_const (b := I) (ENNReal.tendsto_ofReal h3) (Or.inr (hI i c))
        simpa using h4
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hb)
  by_cases ha0 : a = 0
  · left
    filter_upwards [ha] with x hx hxO
    have h1 := hx hxO
    rw [ha0, hg] at h1
    by_contra h2
    have h3 : 0 < u (withSpin σ x) := lt_of_le_of_ne (hu0 _) (Ne.symm h2)
    simp [h3] at h1
  · right
    filter_upwards [ha] with x hx hxO
    have h1 := hx hxO
    by_contra h2
    rw [hg] at h1
    simp only [h2, ite_false] at h1
    exact ha0 h1.symm

/-! ### Proportionality -/

/-- The function `(a - c b)₊`. -/
noncomputable def subP (c : ℝ) (w : ℂ) : ℝ := max (w.re - c * w.im) 0

lemma lipschitz_subP (c : ℝ) : LipschitzWith (Real.toNNReal (1 + |c|)) (subP c) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  unfold subP
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h1 := Complex.abs_re_le_norm (x - y)
  have h2 := Complex.abs_im_le_norm (x - y)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  have e : x.re - c * x.im - (y.re - c * y.im) = (x.re - y.re) - c * (x.im - y.im) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, add_mul, one_mul]
  gcongr

lemma hasFDerivAt_subP {c : ℝ} {w : ℂ} (h : 0 < w.re - c * w.im) :
    HasFDerivAt (subP c) (Complex.reCLM - c • Complex.imCLM) w := by
  have h1 : HasFDerivAt (fun w : ℂ => w.re - c * w.im) (Complex.reCLM - c • Complex.imCLM) w :=
    Complex.reCLM.hasFDerivAt.sub (Complex.imCLM.hasFDerivAt.const_mul c)
  refine h1.congr_of_eventuallyEq ?_
  have hc : Continuous fun w : ℂ => w.re - c * w.im := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with x hx
  exact max_eq_left hx.le

/-- **Proportionality.** If `u > 0` almost everywhere on `O`, `u ∂f = f ∂u` and `∂ log(u/v) ∈ L²(O)`, then `f` is
proportional to `u` on `O`. -/
theorem proportional {f u v : (Fin n → Pt d q) → ℝ} (hf : ConfReg f) (hu : ConfReg u) (hv : ConfReg v)
    {σ : Fin n → Fin q} {O : Set (Fin n → X d)} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hv0 : ∀ x ∈ O, ∃ r > 0, ∃ δ > 0, ∀ᵐ y : Fin n → X d, y ∈ Metric.ball x r → δ < v (withSpin σ y))
    (hu0 : ∀ᵐ x : Fin n → X d, x ∈ O → 0 < u (withSpin σ x))
    (hI : ∀ i c, ∫⁻ z in overSet σ O, ENNReal.ofReal
      ((v z * pd i c u z - u z * pd i c v z) ^ 2 / u z ^ 2) ∂(confMeas d q (Fin n)) ≠ ∞)
    (hfu : ∀ i c, ∀ᵐ z ∂(confMeas d q (Fin n)), z ∈ overSet σ O →
      u z * pd i c f z = f z * pd i c u z) :
    ∃ a, ∀ᵐ x : Fin n → X d, x ∈ O → f (withSpin σ x) = a * u (withSpin σ x) := by
  have hOm : MeasurableSet (overSet (d := d) σ O) := measurableSet_overSet σ hO.measurableSet
  have hu1 : ∀ᵐ z ∂(confMeas d q (Fin n)), z ∈ overSet σ O → 0 < u z := by
    rw [ae_conf]
    intro σ'
    by_cases hσ : σ' = σ
    · subst hσ
      filter_upwards [hu0] with y hy hy'
      exact hy (withSpin_mem.1 hy')
    · exact Eventually.of_forall fun y hy => absurd hy.1 hσ
  -- dichotomy for every rational number
  have key : ∀ a : ℚ, (∀ᵐ x : Fin n → X d, x ∈ O → f (withSpin σ x) ≤ a * u (withSpin σ x)) ∨
      ∀ᵐ x : Fin n → X d, x ∈ O → a * u (withSpin σ x) < f (withSpin σ x) := by
    intro a
    set U : (Fin n → Pt d q) → ℝ := subP a ∘ Flow.cpl f u with hU
    have hUr : ConfReg U := fun i c => ((hf i c).cpl (hu i c)).comp
      (lipschitz_subP a).continuous.measurable (S := univ) (fun _ => mem_univ _) (mem_univ _)
      (by simp [subP]) (lipschitz_subP a).lipschitzOnWith
    have hUz : ∀ z, U z = max (f z - a * u z) 0 := fun z => rfl
    have hI' : ∀ i c, ∫⁻ z in overSet σ O, ENNReal.ofReal
        ((v z * pd i c U z - U z * pd i c v z) ^ 2 / U z ^ 2) ∂(confMeas d q (Fin n)) ≠ ∞ := by
      intro i c
      refine ne_top_of_le_ne_top (hI i c) (lintegral_mono_ae ?_)
      rw [ae_restrict_iff' hOm]
      filter_upwards [hu1, hfu i c, Flow.deriv_comp (S := univ) ((hf i c).cpl (hu i c))
        (fun _ => mem_univ _) (hUr i c), (hf i c).deriv_cpl (hu i c)] with z a1 a2 a3 a4 hz
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases h : 0 < f z - a * u z
      · have h0 := a1 hz
        have h1 := a2 hz
        have h2 : pd i c U z = pd i c f z - a * pd i c u z := by
          have := a3 _ (hasFDerivAt_subP (w := Flow.cpl f u z) h).hasFDerivWithinAt
          rw [a4] at this
          simpa using this
        have h3 : U z = f z - a * u z := by rw [hUz]; exact max_eq_left h.le
        have h4 : pd i c f z = f z * pd i c u z / u z := by
          rw [eq_div_iff h0.ne']; linarith
        rw [h2, h3, h4, div_le_div_iff₀ (by positivity) (by positivity)]
        apply le_of_eq
        field_simp
      · have h3 : U z = 0 := by rw [hUz]; exact max_eq_right (not_lt.1 h)
        rw [h3]; simp; positivity
    rcases zero_one hUr hv (fun z => by rw [hUz]; exact le_max_right _ _) hO hOc hv0 hI' with h | h
    · left
      filter_upwards [h] with x hx hxO
      have := hx hxO
      rw [hUz] at this
      have h1 := le_max_left (f (withSpin σ x) - a * u (withSpin σ x)) 0
      linarith
    · right
      filter_upwards [h] with x hx hxO
      have := hx hxO
      rw [hUz] at this
      rcases lt_max_iff.1 this with h1 | h1
      · linarith
      · exact absurd h1 (lt_irrefl _)
  -- the common ratio
  have good : ∀ᵐ x : Fin n → X d, ∀ a : ℚ,
      ((∀ᵐ x : Fin n → X d, x ∈ O → f (withSpin σ x) ≤ a * u (withSpin σ x)) →
        x ∈ O → f (withSpin σ x) ≤ a * u (withSpin σ x)) ∧
      ((∀ᵐ x : Fin n → X d, x ∈ O → a * u (withSpin σ x) < f (withSpin σ x)) →
        x ∈ O → a * u (withSpin σ x) < f (withSpin σ x)) := by
    rw [ae_all_iff]
    intro a
    refine Filter.Eventually.and ?_ ?_
    · by_cases h : ∀ᵐ x : Fin n → X d, x ∈ O → f (withSpin σ x) ≤ a * u (withSpin σ x)
      · filter_upwards [h] with x hx _ using hx
      · exact Eventually.of_forall fun x h' => absurd h' h
    · by_cases h : ∀ᵐ x : Fin n → X d, x ∈ O → a * u (withSpin σ x) < f (withSpin σ x)
      · filter_upwards [h] with x hx _ using hx
      · exact Eventually.of_forall fun x h' => absurd h' h
  by_cases hex : ∃ x ∈ O, 0 < u (withSpin σ x) ∧ ∀ a : ℚ,
      ((∀ᵐ x : Fin n → X d, x ∈ O → f (withSpin σ x) ≤ a * u (withSpin σ x)) →
        x ∈ O → f (withSpin σ x) ≤ a * u (withSpin σ x)) ∧
      ((∀ᵐ x : Fin n → X d, x ∈ O → a * u (withSpin σ x) < f (withSpin σ x)) →
        x ∈ O → a * u (withSpin σ x) < f (withSpin σ x))
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [hu0, good] with x h1 h2 hxO
    exact absurd ⟨x, hxO, h1 hxO, h2⟩ hex
  obtain ⟨x₀, hx₀, hux₀, hg₀⟩ := hex
  refine ⟨f (withSpin σ x₀) / u (withSpin σ x₀), ?_⟩
  filter_upwards [hu0, good] with x h1 h2 hxO
  have h3 := h1 hxO
  rw [← div_eq_iff h3.ne']
  have cmp : ∀ {y y' : Fin n → X d}, y ∈ O → y' ∈ O → 0 < u (withSpin σ y) → 0 < u (withSpin σ y') →
      (∀ a : ℚ, ((∀ᵐ x : Fin n → X d, x ∈ O → f (withSpin σ x) ≤ a * u (withSpin σ x)) →
        y ∈ O → f (withSpin σ y) ≤ a * u (withSpin σ y)) ∧
      ((∀ᵐ x : Fin n → X d, x ∈ O → a * u (withSpin σ x) < f (withSpin σ x)) →
        y ∈ O → a * u (withSpin σ y) < f (withSpin σ y))) →
      (∀ a : ℚ, ((∀ᵐ x : Fin n → X d, x ∈ O → f (withSpin σ x) ≤ a * u (withSpin σ x)) →
        y' ∈ O → f (withSpin σ y') ≤ a * u (withSpin σ y')) ∧
      ((∀ᵐ x : Fin n → X d, x ∈ O → a * u (withSpin σ x) < f (withSpin σ x)) →
        y' ∈ O → a * u (withSpin σ y') < f (withSpin σ y'))) →
      f (withSpin σ y) / u (withSpin σ y) ≤ f (withSpin σ y') / u (withSpin σ y') := by
    intro y y' hy hy' hu hu' hg hg'
    by_contra hlt
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (not_le.1 hlt)
    rcases key a with h | h
    · have := (hg a).1 h hy
      rw [← div_le_iff₀ hu] at this
      linarith
    · have := (hg' a).2 h hy'
      rw [← lt_div_iff₀ hu'] at this
      linarith
  exact le_antisymm (cmp hxO hx₀ h3 hux₀ h2 hg₀) (cmp hx₀ hxO hux₀ h3 hg₀ h2)

/-- Proportionality to a function which is locally bounded from below. -/
theorem proportional' {f v : (Fin n → Pt d q) → ℝ} (hf : ConfReg f) (hv : ConfReg v)
    {σ : Fin n → Fin q} {O : Set (Fin n → X d)} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hv0 : ∀ x ∈ O, ∃ r > 0, ∃ δ > 0, ∀ᵐ y : Fin n → X d, y ∈ Metric.ball x r → δ < v (withSpin σ y))
    (hfv : ∀ i c, ∀ᵐ z ∂(confMeas d q (Fin n)), z ∈ overSet σ O →
      v z * pd i c f z = f z * pd i c v z) :
    ∃ a, ∀ᵐ x : Fin n → X d, x ∈ O → f (withSpin σ x) = a * v (withSpin σ x) := by
  refine proportional hf hv hv hO hOc hv0 ?_ (fun i c => by simp) hfv
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxO : x ∈ O := by by_contra h2; exact hx fun h3 => absurd h3 h2
  obtain ⟨r, hr, δ, hδ, h1⟩ := hv0 x hxO
  refine ⟨{y | ¬ (y ∈ O → 0 < v (withSpin σ y))} ∩ Metric.ball x r,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr), ?_⟩
  refine measure_mono_null ?_ (ae_iff.1 h1)
  rintro y ⟨hy, hy'⟩ h2
  exact hy fun _ => hδ.trans (h2 hy')

end GCOT
