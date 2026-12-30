import GCOT.Glaw
import GCOT.Normalized

/-!
# Averaging over the second system

The cutoff `β(x, Y)` is averaged over the configurations `Y` of the whole grand-canonical state. With
`Z(x) = E_Y β(x,Y)²`, the function `b(x,Y) = β(x,Y)/√Z(x)` satisfies `E_Y b(x,Y)² = 1` for all `x`,
and therefore the cross terms in the gradient of `G(X) b(xᵢ, Y)` cancel in average.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-- The assumptions on the length `ℓ`: it is bounded from below and Lipschitz, and the ball of
radius `2ℓ(x)` around `x` contains at most `κ < 1` particles in average. -/
structure GC.Scale (Γ : GC d q s) (ℓ : X d → ℝ) (m κ : ℝ) (L : ℝ≥0) : Prop where
  tot : Γ.tot = 1
  pos : 0 < m
  le : ∀ x, m ≤ ℓ x
  lip : LipschitzWith L ℓ
  nonneg : 0 ≤ κ
  lt_one : κ < 1
  dens : ∀ x, Γ.dens (Metric.ball x (2 * ℓ x)) ≤ ENNReal.ofReal κ

/-- The average `Z(x)` of `β(x,Y)²`. -/
noncomputable def GC.Zr (Γ : GC d q s) (ℓ : X d → ℝ) (x : X d) : ℝ :=
  ∫ c : Cfg d, bet ℓ x c.2 ^ 2 ∂Γ.glaw

/-- The weight `1/√Z(x)`. -/
noncomputable def GC.gZ (Γ : GC d q s) (ℓ : X d → ℝ) (x : X d) : ℝ := gS (Γ.Zr ℓ) x

/-- The normalized cutoff `b(x,Y)`. -/
noncomputable def GC.bn (Γ : GC d q s) (ℓ : X d → ℝ) {K : ℕ} (x : X d) (y : Fin K → X d) : ℝ :=
  bet ℓ x y * Γ.gZ ℓ x

namespace GC.Scale

variable {Γ : GC d q s} {ℓ : X d → ℝ} {m κ : ℝ} {L : ℝ≥0}

lemma ell_pos (h : Γ.Scale ℓ m κ L) (x : X d) : 0 < ℓ x := h.pos.trans_le (h.le x)

lemma prob (h : Γ.Scale ℓ m κ L) : IsProbabilityMeasure Γ.glaw := Γ.isProbabilityMeasure_glaw h.tot

lemma continuous_bet (h : Γ.Scale ℓ m κ L) (K : ℕ) :
    Continuous fun p : X d × (Fin K → X d) => bet ℓ p.1 p.2 := (bl_bet h.pos h.le h.lip).continuous

lemma measurable_bet (h : Γ.Scale ℓ m κ L) (x : X d) : Measurable fun c : Cfg d => bet ℓ x c.2 :=
  measurable_of_mk fun K =>
    ((h.continuous_bet K).comp (continuous_const.prodMk continuous_id)).measurable

lemma integrable_bet_sq (h : Γ.Scale ℓ m κ L) (x : X d) :
    Integrable (fun c : Cfg d => bet ℓ x c.2 ^ 2) Γ.glaw := by
  have := h.prob
  refine Integrable.of_bound ((h.measurable_bet x).pow_const 2).aestronglyMeasurable 1
    (Eventually.of_forall fun c => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_bet_le_one _ _)

lemma ofReal_Zr (h : Γ.Scale ℓ m κ L) (x : X d) :
    ENNReal.ofReal (Γ.Zr ℓ x) = ∫⁻ c : Cfg d, ENNReal.ofReal (bet ℓ x c.2 ^ 2) ∂Γ.glaw :=
  ofReal_integral_eq_lintegral_ofReal (h.integrable_bet_sq x)
    (Eventually.of_forall fun _ => sq_nonneg _)

/-- The probability of having a particle at a distance less than `2ℓ(x)` from `x`. -/
lemma prob_lt_one (h : Γ.Scale ℓ m κ L) (x : X d) :
    ∫⁻ c : Cfg d, (if bet ℓ x c.2 < 1 then 1 else 0) ∂Γ.glaw ≤ ENNReal.ofReal κ := by
  refine le_trans ?_ (h.dens x)
  have hB : MeasurableSet (Metric.ball x (2 * ℓ x)) := measurableSet_ball
  have hm : Measurable ((Metric.ball x (2 * ℓ x)).indicator (1 : X d → ℝ≥0∞)) :=
    measurable_one.indicator hB
  rw [← lintegral_indicator_one hB, ← Γ.lintegral_glaw_sum hm]
  refine lintegral_mono fun c => ?_
  beta_reduce
  split_ifs with h1
  · obtain ⟨k, hk⟩ := exists_of_bet_lt_one h.ell_pos h1
    have h2 : (Metric.ball x (2 * ℓ x)).indicator (1 : X d → ℝ≥0∞) (c.2 k) = 1 :=
      Set.indicator_of_mem (by rw [Metric.mem_ball, dist_comm]; exact hk) _
    rw [← h2]
    exact Finset.single_le_sum (f := fun k => (Metric.ball x (2 * ℓ x)).indicator
      (1 : X d → ℝ≥0∞) (c.2 k)) (fun _ _ => bot_le) (Finset.mem_univ k)
  · exact bot_le

lemma Zr_ge (h : Γ.Scale ℓ m κ L) (x : X d) : 1 - κ ≤ Γ.Zr ℓ x := by
  have := h.prob
  have h0 : 0 ≤ Γ.Zr ℓ x := integral_nonneg fun _ => sq_nonneg _
  have hms : MeasurableSet {c : Cfg d | bet ℓ x c.2 < 1} :=
    measurableSet_lt (h.measurable_bet x) measurable_const
  have hm : Measurable fun c : Cfg d => (if bet ℓ x c.2 < 1 then 1 else 0 : ℝ≥0∞) :=
    Measurable.ite hms measurable_const measurable_const
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Γ.Zr ℓ x) + ENNReal.ofReal κ := by
    calc (1 : ℝ≥0∞) = ∫⁻ _c : Cfg d, 1 ∂Γ.glaw := by simp
      _ ≤ ∫⁻ c : Cfg d, (ENNReal.ofReal (bet ℓ x c.2 ^ 2) + if bet ℓ x c.2 < 1 then 1 else 0)
            ∂Γ.glaw := by
          refine lintegral_mono fun c => ?_
          beta_reduce
          split_ifs with h1
          · exact le_add_self
          · have : bet ℓ x c.2 = 1 := le_antisymm (bet_le_one _ _) (not_lt.1 h1)
            rw [this]; simp
      _ = _ := lintegral_add_right _ hm
      _ ≤ _ := by rw [h.ofReal_Zr]; gcongr; exact h.prob_lt_one x
  rw [← ENNReal.ofReal_add h0 h.nonneg, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg h0 h.nonneg)] at h1
  linarith

lemma kap_pos (h : Γ.Scale ℓ m κ L) : 0 < 1 - κ := by linarith [h.lt_one]

lemma Zr_pos (h : Γ.Scale ℓ m κ L) (x : X d) : 0 < Γ.Zr ℓ x := h.kap_pos.trans_le (h.Zr_ge x)

lemma lip_Zr (h : Γ.Scale ℓ m κ L) : LipschitzWith (2 * ((2 + 4 * L) / m)).toNNReal (Γ.Zr ℓ) := by
  have := h.prob
  have hm := h.pos
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  unfold GC.Zr
  rw [← integral_sub (h.integrable_bet_sq x) (h.integrable_bet_sq x')]
  refine (norm_integral_le_of_norm_le_const (C := 2 * ((2 + 4 * L) / m) * dist x x')
    (Eventually.of_forall fun c => ?_)).trans (by simp)
  have h1 := abs_bet_sub_le h.pos h.le h.lip (x, c.2) (x', c.2)
  have h2 : dist (x, c.2) (x', c.2) = dist x x' := by simp [Prod.dist_eq]
  rw [h2] at h1
  simp only at h1
  rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, mul_assoc 2]
  refine mul_le_mul ?_ h1 (abs_nonneg _) (by norm_num)
  refine (abs_add_le _ _).trans ?_
  linarith [abs_bet_le_one (ℓ := ℓ) x c.2, abs_bet_le_one (ℓ := ℓ) x' c.2]

lemma bl_gZ (h : Γ.Scale ℓ m κ L) : BL (Γ.gZ ℓ) := bl_gS h.kap_pos h.Zr_ge h.lip_Zr

lemma gZ_sq (h : Γ.Scale ℓ m κ L) (x : X d) : Γ.gZ ℓ x ^ 2 = (Γ.Zr ℓ x)⁻¹ := gS_sq h.Zr_pos x

lemma gZ_pos (h : Γ.Scale ℓ m κ L) (x : X d) : 0 < Γ.gZ ℓ x := by
  unfold GC.gZ gS; exact inv_pos.2 (Real.sqrt_pos.2 (h.Zr_pos x))

lemma gZ_sq_le (h : Γ.Scale ℓ m κ L) (x : X d) : Γ.gZ ℓ x ^ 2 ≤ (1 - κ)⁻¹ := by
  rw [h.gZ_sq]; exact inv_anti₀ h.kap_pos (h.Zr_ge x)

lemma bl_bn (h : Γ.Scale ℓ m κ L) (K : ℕ) :
    BL fun p : X d × (Fin K → X d) => Γ.bn ℓ p.1 p.2 :=
  (bl_bet h.pos h.le h.lip).mul (h.bl_gZ.comp LipschitzWith.prod_fst)

lemma measurable_bn (h : Γ.Scale ℓ m κ L) (x : X d) : Measurable fun c : Cfg d => Γ.bn ℓ x c.2 :=
  (h.measurable_bet x).mul_const _

/-- The normalization `E_Y b(x,Y)² = 1`. -/
lemma norm_bn (h : Γ.Scale ℓ m κ L) (x : X d) :
    ∫⁻ c : Cfg d, ENNReal.ofReal (Γ.bn ℓ x c.2 ^ 2) ∂Γ.glaw = 1 := by
  unfold GC.bn
  simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_mul_const _ ((h.measurable_bet x).pow_const 2).ennreal_ofReal, ← h.ofReal_Zr,
    ← ENNReal.ofReal_mul (h.Zr_pos x).le, h.gZ_sq, mul_inv_cancel₀ (h.Zr_pos x).ne',
    ENNReal.ofReal_one]

/-- The increments of `b` in the first variable are bounded uniformly in `Y`. -/
lemma exists_bn_sub_le (h : Γ.Scale ℓ m κ L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (y : Fin K → X d) x x',
    |Γ.bn ℓ x y - Γ.bn ℓ x' y| ≤ dist x x' * C := by
  obtain ⟨⟨Lg, hLg⟩, M, hM⟩ := h.bl_gZ
  have hm := h.pos
  refine ⟨|M| * ((2 + 4 * L) / m) + Lg, by positivity, fun K y x x' => ?_⟩
  unfold GC.bn
  have e : bet ℓ x y * Γ.gZ ℓ x - bet ℓ x' y * Γ.gZ ℓ x'
      = Γ.gZ ℓ x * (bet ℓ x y - bet ℓ x' y) + bet ℓ x' y * (Γ.gZ ℓ x - Γ.gZ ℓ x') := by ring
  have h1 := abs_bet_sub_le h.pos h.le h.lip (x, y) (x', y)
  have h2 : dist (x, y) (x', y) = dist x x' := by simp [Prod.dist_eq]
  rw [h2] at h1
  have h3 := hLg.dist_le_mul x x'
  rw [Real.dist_eq] at h3
  rw [e]
  calc _ ≤ |Γ.gZ ℓ x| * |bet ℓ x y - bet ℓ x' y| + |bet ℓ x' y| * |Γ.gZ ℓ x - Γ.gZ ℓ x'| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul (Γ.gZ ℓ x), abs_mul (bet ℓ x' y)]
    _ ≤ |M| * ((2 + 4 * L) / m * dist x x') + 1 * (Lg * dist x x') :=
        add_le_add (mul_le_mul ((hM x).trans (le_abs_self _)) h1 (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul (abs_bet_le_one _ _) h3 (abs_nonneg _) zero_le_one)
    _ = _ := by ring

/-! ### The averaged gradient -/

/-- The points at which everything is differentiable. -/
def Good (Γ : GC d q s) (ℓ : X d → ℝ) (x : X d) : Prop :=
  DifferentiableAt ℝ (Γ.gZ ℓ) x ∧
    ∀ᵐ c : Cfg d ∂Γ.glaw, DifferentiableAt ℝ (fun p : X d × (Fin c.1 → X d) => bet ℓ p.1 p.2) (x, c.2)

lemma ae_good (h : Γ.Scale ℓ m κ L) : ∀ᵐ x : X d, Good Γ ℓ x := by
  have h1 : ∀ᵐ x : X d, DifferentiableAt ℝ (Γ.gZ ℓ) x :=
    h.bl_gZ.1.choose_spec.ae_differentiableAt
  have h2 : ∀ K : ℕ, ∀ᵐ x : X d, ∀ᵐ y : Fin K → X d,
      DifferentiableAt ℝ (fun p : X d × (Fin K → X d) => bet ℓ p.1 p.2) (x, y) := by
    intro K
    have i1 : (volume : Measure (Fin K → X d)).IsAddHaarMeasure := by
      rw [volume_pi]; infer_instance
    have i2 : ((volume : Measure (X d)).prod (volume : Measure (Fin K → X d))).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure _ _
    exact Measure.ae_ae_of_ae_prod (bl_bet h.pos h.le h.lip).1.choose_spec.ae_differentiableAt
  filter_upwards [h1, ae_all_iff.2 h2] with x h3 h4
  exact ⟨h3, Γ.ae_glaw fun K => (Γ K).plaw_ac.ae_le (h4 K)⟩

/-- The derivative of `b(x,Y)` in the direction of the coordinate `c` of `x`. -/
noncomputable def dbn (Γ : GC d q s) (ℓ : X d → ℝ) (x : X d) (c : Fin d) (a : Cfg d) : ℝ :=
  lineDeriv ℝ (fun x' => Γ.bn ℓ x' a.2) x (coord c)

/-- The derivative of `β(x,Y)` in the direction of the coordinate `c` of `x`. -/
noncomputable def dbet (ℓ : X d → ℝ) (x : X d) (c : Fin d) (a : Cfg d) : ℝ :=
  lineDeriv ℝ (fun x' => bet ℓ x' a.2) x (coord c)

lemma hasLineDeriv_bet {x : X d} {K : ℕ} {y : Fin K → X d}
    (hd : DifferentiableAt ℝ (fun p : X d × (Fin K → X d) => bet ℓ p.1 p.2) (x, y)) (c : Fin d) :
    HasLineDerivAt ℝ (fun x' => bet ℓ x' y)
      (lineDeriv ℝ (fun p : X d × (Fin K → X d) => bet ℓ p.1 p.2) (x, y) (dirB K (.inl c)))
      x (coord c) := by
  have h1 := (hd.lineDifferentiableAt (v := dirB K (.inl c))).hasLineDerivAt
  unfold HasLineDerivAt at h1 ⊢
  simpa [dirB] using h1

lemma bn_derivs {x : X d} (hg : DifferentiableAt ℝ (Γ.gZ ℓ) x) {K : ℕ} {y : Fin K → X d}
    (hd : DifferentiableAt ℝ (fun p : X d × (Fin K → X d) => bet ℓ p.1 p.2) (x, y)) (c : Fin d) :
    HasLineDerivAt ℝ (fun x' => Γ.bn ℓ x' y)
      (dbet ℓ x c ⟨K, y⟩ * Γ.gZ ℓ x + bet ℓ x y * lineDeriv ℝ (Γ.gZ ℓ) x (coord c)) x (coord c) := by
  have h1 := hasLineDeriv_bet hd c
  have h2 := (hg.lineDifferentiableAt (v := coord c)).hasLineDerivAt
  have e : dbet ℓ x c ⟨K, y⟩
      = lineDeriv ℝ (fun p : X d × (Fin K → X d) => bet ℓ p.1 p.2) (x, y) (dirB K (.inl c)) :=
    h1.lineDeriv
  rw [e]
  unfold HasLineDerivAt at h1 h2 ⊢
  have := h1.fun_mul h2
  simpa [GC.bn] using this

/-- The cross term cancels in average. -/
lemma lintegral_bn_dbn (h : Γ.Scale ℓ m κ L) {x : X d} (hx : Good Γ ℓ x) (c : Fin d) (A B : ℝ) :
    ∫⁻ a : Cfg d, ‖A * Γ.bn ℓ x a.2 + B * dbn Γ ℓ x c a‖ₑ ^ 2 ∂Γ.glaw
      = ‖A‖ₑ ^ 2 + ‖B‖ₑ ^ 2 * ∫⁻ a, ‖dbn Γ ℓ x c a‖ₑ ^ 2 ∂Γ.glaw := by
  have := h.prob
  obtain ⟨C, hC0, hC⟩ := h.exists_bn_sub_le
  obtain ⟨M, hM⟩ := h.bl_gZ.2
  have hbd : ∀ a : Cfg d, |Γ.bn ℓ x a.2| ≤ |M| := fun a => by
    unfold GC.bn
    rw [abs_mul]
    calc _ ≤ 1 * |Γ.gZ ℓ x| := by gcongr; exact abs_bet_le_one _ _
      _ ≤ _ := by rw [one_mul]; exact (hM x).trans (le_abs_self _)
  have key := lintegral_sq_normalized (κ := Γ.glaw)
    (φ := fun t (a : Cfg d) => Γ.bn ℓ (x + t • coord c) a.2) (φ' := dbn Γ ℓ x c) (G := fun _ => C)
    (fun t => (h.measurable_bn _).aemeasurable) ?_ (memLp_const C) ?_ ?_ ?_ A B
  · simp only [zero_smul, add_zero] at key
    rw [key]
    have e : ∫⁻ a : Cfg d, ‖Γ.bn ℓ x a.2‖ₑ ^ 2 ∂Γ.glaw = 1 := by
      rw [← h.norm_bn x]
      refine lintegral_congr fun a => ?_
      rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]
    rw [e, mul_one]
  · simp only [zero_smul, add_zero]
    exact MemLp.of_bound (h.measurable_bn x).aestronglyMeasurable |M| (Eventually.of_forall hbd)
  · intro t _
    refine Eventually.of_forall fun a => ?_
    have h1 := hC a.1 a.2 (x + t • coord c) (x + (0 : ℝ) • coord c)
    have h2 : dist (x + t • coord c) (x + (0 : ℝ) • (coord c : X d)) = |t| := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, zero_smul, sub_zero, norm_smul]; simp
    rwa [h2] at h1
  · filter_upwards [hx.2] with a ha
    have h1 := bn_derivs hx.1 ha c
    have h2 : dbn Γ ℓ x c a = _ := h1.lineDeriv
    rw [h2]
    exact h1
  · intro t _
    beta_reduce
    rw [h.norm_bn, h.norm_bn]

/-- `E_Y |∂_c b|² ≤ Z⁻¹ E_Y |∂_c β|²`. -/
lemma lintegral_dbn_le (h : Γ.Scale ℓ m κ L) {x : X d} (hx : Good Γ ℓ x) (c : Fin d) :
    ∫⁻ a, ‖dbn Γ ℓ x c a‖ₑ ^ 2 ∂Γ.glaw
      ≤ ENNReal.ofReal (Γ.gZ ℓ x ^ 2) * ∫⁻ a, ‖dbet ℓ x c a‖ₑ ^ 2 ∂Γ.glaw := by
  have hg := h.gZ_pos x
  set g' := lineDeriv ℝ (Γ.gZ ℓ) x (coord c) with hg'
  have h1 := h.lintegral_bn_dbn hx c (-(g' / Γ.gZ ℓ x)) 1
  rw [eNorm_one, one_pow, one_mul] at h1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ‖-(g' / Γ.gZ ℓ x)‖ₑ ^ 2 + ∫⁻ a, ‖dbn Γ ℓ x c a‖ₑ ^ 2 ∂Γ.glaw := le_add_self
    _ = _ := h1.symm
    _ = _ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hx.2] with a ha
      have h2 : dbn Γ ℓ x c a = _ := (bn_derivs hx.1 ha c).lineDeriv
      have e : -(g' / Γ.gZ ℓ x) * Γ.bn ℓ x a.2 + 1 * dbn Γ ℓ x c a = Γ.gZ ℓ x * dbet ℓ x c a := by
        rw [h2]; unfold GC.bn; rw [← hg']; field_simp; ring
      rw [e, eNorm_mul, mul_pow]
      congr 1
      rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]

end GC.Scale

end GCOT
