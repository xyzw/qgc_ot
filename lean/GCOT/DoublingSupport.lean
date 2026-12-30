import GCOT.Doubling
import GCOT.Riesz

/-!
# Compactness of the support for asymptotically doubling costs

The conclusion of `thm:support_asymp_doubling` (ii) and the Riesz application of `thm:support_asymp_doubling`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-- The constant of the additional localization of the fermions at a variable scale. -/
noncomputable def Stat.bV (s : Stat) (d : ℕ) : ℝ≥0∞ :=
  match s with
  | .boson => 0
  | .fermion => cF d

lemma Stat.bV_ne_top (s : Stat) : s.bV d ≠ ∞ := by
  cases s
  · exact ENNReal.zero_ne_top
  · exact cF_ne_top

/-- The transfer inequality at a variable scale, for both statistics. -/
theorem transferBound_var {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q s} (h : Γ.IsMinimizer ħ w) {ℓ : X d → ℝ} {m : ℝ}
    (hℓ : LipschitzWith (1 / 16 : ℝ≥0) ℓ) (hm : 0 < m) (hmℓ : ∀ x, m ≤ ℓ x) :
    Γ.TransferBound ħ w ℓ (s.bV d) := by
  cases s
  · exact transferBound_boson hw hwe h _
  · exact transferBound_fermion hw hwe h hℓ hm hmℓ

/-- The bound `(ρ(ℝ^d) A₁ + ħ² A₂ (1 + b/4)) / (1-κ)`. -/
noncomputable def GC.supB (Γ : GC d q s) (ħ : ℝ) (w : X d → ℝ≥0∞) (C r R₀ Λ κ : ℝ) (b : ℝ≥0∞) :
    ℝ≥0∞ :=
  ENNReal.ofReal ((1 - κ)⁻¹) * (Γ.dens Set.univ * LongRange.A1 w C r R₀
    + ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal (LongRange.A2 w C r R₀ Λ) * (1 + b / 4)))

namespace LongRange

variable [NeZero d] {w : X d → ℝ≥0∞} {C R r R₀ Λ : ℝ} {Γ : GC d q s} {ħ κ : ℝ}

/-- The right side of the weighted diagonal estimate. -/
lemma rhs_bound (h : LongRange w C R r R₀ Λ) (hκ0 : 1 / 2 ≤ κ) (hκ1 : κ < 1) (b : ℝ≥0∞) {L : ℝ}
    {x : X d} (hd : DifferentiableAt ℝ (etaL (gw w R₀) R₀ L) x) :
    ENNReal.ofReal (etaL (gw w R₀) R₀ L x ^ 2) * Γ.diagB ħ w (ellV r R₀) κ (1 / 16) b x
      + ENNReal.ofReal (ħ ^ 2) * gradSq (etaL (gw w R₀) R₀ L) x ≤ Γ.supB ħ w C r R₀ Λ κ b := by
  have hz : 0 < 1 - κ := by linarith
  have hℓ : 0 < ellV r R₀ x := h.r_pos.trans_le (le_ellV r R₀ x)
  obtain ⟨k1, k2⟩ := h.kin_bound (L := L) x
  have p1 := h.pot_bound (L := L) x
  have g1 := gradSq_etaL_le h.gw_mono gw_nonneg h.R0_pos hd
  set η2 := etaL (gw w R₀) R₀ L x ^ 2 with hη2
  have hη0 : 0 ≤ η2 := sq_nonneg _
  set A := A2 w C r R₀ Λ with hA
  set D := gradB w R₀ L x with hD
  set Q := η2 / ellV r R₀ x ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hA0 : 0 ≤ A := by linarith
  have hD0 : 0 ≤ D := by rw [hD]; unfold gradB; split_ifs <;> positivity
  have t2 : ENNReal.ofReal η2 * ENNReal.ofReal ((1 + (1 + 4 * ((1 / 16 : ℝ≥0) : ℝ)) ^ 2) * κ
        / ((1 - κ) * ellV r R₀ x ^ 2)) + gradSq (etaL (gw w R₀) R₀ L) x
      ≤ ENNReal.ofReal ((1 - κ)⁻¹) * ENNReal.ofReal A := by
    refine (add_le_add_right g1 _).trans ?_
    change _ + ENNReal.ofReal D ≤ _
    rw [← ENNReal.ofReal_mul hη0, ← ENNReal.ofReal_add (by positivity) hD0,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e16 : ((1 / 16 : ℝ≥0) : ℝ) = 1 / 16 := by norm_num
    have e : η2 * ((1 + (1 + 4 * ((1 / 16 : ℝ≥0) : ℝ)) ^ 2) * κ / ((1 - κ) * ellV r R₀ x ^ 2))
        = (1 - κ)⁻¹ * (κ * ((1 + (1 + 4 * (1 / 16)) ^ 2) * Q)) := by
      rw [e16, hQ]; field_simp
    have e2 : D = (1 - κ)⁻¹ * ((1 - κ) * D) := by field_simp
    have e3 : (1 - κ)⁻¹ * (κ * ((1 + (1 + 4 * (1 / 16)) ^ 2) * Q)) + D
        = (1 - κ)⁻¹ * (κ * ((1 + (1 + 4 * (1 / 16)) ^ 2) * Q) + (1 - κ) * D) := by
      rw [mul_add, ← e2]
    rw [e, e3]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hz.le)
    nlinarith
  have t3 : ENNReal.ofReal η2 * (b * ENNReal.ofReal (1 / ellV r R₀ x ^ 2))
      ≤ ENNReal.ofReal ((1 - κ)⁻¹) * (ENNReal.ofReal A * (b / 4)) := by
    have e4 : (b / 4 : ℝ≥0∞) = b * ENNReal.ofReal (1 / 4) := by
      rw [ENNReal.div_eq_inv_mul, mul_comm, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    calc _ = b * ENNReal.ofReal Q := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul hη0, mul_one_div]
      _ ≤ b * ENNReal.ofReal ((1 - κ)⁻¹ * (A * (1 / 4))) := by
          gcongr
          have h2 : 2 ≤ (1 - κ)⁻¹ := by
            rw [le_inv_comm₀ (by norm_num) hz]; linarith
          nlinarith
      _ = _ := by
          rw [e4, ENNReal.ofReal_mul (inv_nonneg.2 hz.le), ENNReal.ofReal_mul hA0]; ring
  unfold GC.diagB GC.supB
  calc _ = ENNReal.ofReal ((1 - κ)⁻¹) * (Γ.dens Set.univ *
          (ENNReal.ofReal η2 * supW w (ellV r R₀ x)))
        + ENNReal.ofReal (ħ ^ 2) * ((ENNReal.ofReal η2 * ENNReal.ofReal
          ((1 + (1 + 4 * ((1 / 16 : ℝ≥0) : ℝ)) ^ 2) * κ / ((1 - κ) * ellV r R₀ x ^ 2))
            + gradSq (etaL (gw w R₀) R₀ L) x)
          + ENNReal.ofReal η2 * (b * ENNReal.ofReal (1 / ellV r R₀ x ^ 2))) := by ring
    _ ≤ ENNReal.ofReal ((1 - κ)⁻¹) * (Γ.dens Set.univ * A1 w C r R₀)
        + ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal ((1 - κ)⁻¹) * ENNReal.ofReal A
          + ENNReal.ofReal ((1 - κ)⁻¹) * (ENNReal.ofReal A * (b / 4))) := by gcongr
    _ = _ := by ring

/-- The variable length is admissible. -/
lemma scale (h : LongRange w C R r R₀ Λ) (htot : Γ.tot = 1) (hκ0 : 1 / 2 ≤ κ) (hκ1 : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ)
    (hfar : Γ.dens (Metric.ball 0 (R₀ / 2))ᶜ ≤ 2⁻¹) : Γ.Scale (ellV r R₀) r κ (1 / 16) := by
  refine ⟨htot, h.r_pos, le_ellV r R₀, lip_ellV r R₀, by linarith, hκ1, fun x => ?_⟩
  rcases le_or_gt ‖x‖ R₀ with hx | hx
  · have e : ellV r R₀ x = r := by unfold ellV; rw [max_eq_right (by linarith)]; simp
    rw [e]; exact hρ x
  · have e : ellV r R₀ x = r + (‖x‖ - R₀) / 16 := by unfold ellV; rw [max_eq_left (by linarith)]
    calc _ ≤ Γ.dens (Metric.ball 0 (R₀ / 2))ᶜ := by
          refine measure_mono fun y hy => ?_
          rw [Metric.mem_ball, dist_eq_norm, e] at hy
          rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
          have h1 : ‖x‖ - ‖y‖ ≤ ‖y - x‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le x y
          linarith [h.R0_r]
      _ ≤ 2⁻¹ := hfar
      _ = ENNReal.ofReal (1 / 2) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal hκ0

/-- The bound on the support, for a state satisfying the transfer inequality. -/
theorem support_le (h : LongRange w C R r R₀ Λ) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hκ0 : 1 / 2 ≤ κ) (hS : Γ.Scale (ellV r R₀) r κ (1 / 16)) {b : ℝ≥0∞}
    (hT : Γ.TransferBound ħ w (ellV r R₀) b) {n : ℕ} (hn : n ∈ Γ.supp) :
    (n : ℝ≥0∞) ≤ 1 + 2 * Γ.supB ħ w C r R₀ Λ κ b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp
  set K := Γ.supB ħ w C r R₀ Λ κ b with hK
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn1.ne'
  have i1 : (volume : Measure (X d)).IsAddHaarMeasure := inferInstance
  have hR := h.R0_pos
  -- the estimate for a finite `L`
  have step1 : ∀ L, R₀ ≤ L → ∫⁻ x, ((nBall L x * (nBall L x - 1) : ℕ) : ℝ≥0∞) ∂(Γ n).plaw
      ≤ 2 * (n * (Γ n).trace * K) := by
    intro L hL
    have hbl : BL (etaL (d := d) (gw w R₀) R₀ L) := bl_etaL h.gw_mono gw_nonneg hR hL
    have key := hS.weighted_diagonal hw hT (N := n)
      (G := fun i x => etaL (gw w R₀) R₀ L (x i)) (fun i => hbl.comp (LipschitzWith.eval i))
      fun π i x => rfl
    have hae : ∀ᵐ x : X d, DifferentiableAt ℝ (etaL (gw w R₀) R₀ L) x :=
      hbl.1.choose_spec.ae_differentiableAt
    have hae' : ∀ i : Fin n, ∀ᵐ x ∂(Γ n).plaw, DifferentiableAt ℝ (etaL (gw w R₀) R₀ L) (x i) :=
      fun i => (Γ n).plaw_ac.ae_le
        ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n => (volume : Measure (X d))) i).ae
          hae)
    have hmm : ∀ i, Measurable fun x : Fin n → X d =>
        ENNReal.ofReal (etaL (gw w R₀) R₀ L (x i) ^ 2) * selfP w i x := fun i => by
      have a1 := hbl.continuous.measurable
      have a2 := measurable_selfP hw i
      fun_prop
    calc _ ≤ ∫⁻ x, 2 * ∑ i, ENNReal.ofReal (etaL (gw w R₀) R₀ L (x i) ^ 2) * selfP w i x
            ∂(Γ n).plaw := lintegral_mono fun x => h.sum_lower hwe L x
      _ = 2 * ∑ i, ∫⁻ x, ENNReal.ofReal (etaL (gw w R₀) R₀ L (x i) ^ 2) * selfP w i x
            ∂(Γ n).plaw := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum _ fun i _ => hmm i]
      _ ≤ 2 * ∑ _i : Fin n, (Γ n).trace * K := by
          refine mul_le_mul_right (key.trans (Finset.sum_le_sum fun i _ => ?_)) _
          calc _ ≤ ∫⁻ _x, K ∂(Γ n).plaw := by
                refine lintegral_mono_ae ?_
                filter_upwards [hae' i] with x hx
                rw [gradSqP_one]
                exact h.rhs_bound hκ0 hS.lt_one b hx
            _ = _ := by rw [lintegral_const, Comp.plaw_univ, mul_comm]
      _ = _ := by simp; ring
  -- the limit `L → ∞`
  have hmeas : ∀ L : ℝ, Measurable fun x : Fin n → X d =>
      ((nBall L x * (nBall L x - 1) : ℕ) : ℝ≥0∞) := by
    intro L
    have h1 : Measurable fun x : Fin n → X d => nBall L x := by
      have e : (fun x : Fin n → X d => nBall L x) = fun x => ∑ i, if ‖x i‖ ≤ L then 1 else 0 := by
        ext1 x; simp [nBall]
      rw [e]
      exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite
        (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const
    exact (measurable_of_countable (fun k : ℕ => ((k * (k - 1) : ℕ) : ℝ≥0∞))).comp h1
  have hlim : ∀ x : Fin n → X d, Tendsto (fun k : ℕ =>
      ((nBall (R₀ + k) x * (nBall (R₀ + k) x - 1) : ℕ) : ℝ≥0∞)) atTop
        (𝓝 ((n * (n - 1) : ℕ) : ℝ≥0∞)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have : nBall (R₀ + k) x = n := by
      unfold nBall
      rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
      intro i _
      have h1 : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
      linarith [norm_le_pi_norm x i]
    rw [this]
  have step2 : ∫⁻ _x, ((n * (n - 1) : ℕ) : ℝ≥0∞) ∂(Γ n).plaw ≤ 2 * (n * (Γ n).trace * K) := by
    calc _ = ∫⁻ x, liminf (fun k : ℕ =>
            ((nBall (R₀ + k) x * (nBall (R₀ + k) x - 1) : ℕ) : ℝ≥0∞)) atTop ∂(Γ n).plaw :=
          lintegral_congr fun x => (hlim x).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le fun k => hmeas _
      _ ≤ _ := liminf_le_of_le ⟨0, Eventually.of_forall fun _ => bot_le⟩ fun a ha => by
          obtain ⟨k, hk⟩ := ha.exists
          exact hk.trans (step1 _ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  rw [lintegral_const, Comp.plaw_univ] at step2
  have h3 : ((n - 1 : ℕ) : ℝ≥0∞) ≤ 2 * K := by
    have h4 : (n : ℝ≥0∞) * (Γ n).trace * ((n - 1 : ℕ) : ℝ≥0∞) ≤ n * (Γ n).trace * (2 * K) := by
      calc _ = ((n * (n - 1) : ℕ) : ℝ≥0∞) * (Γ n).trace := by push_cast; ring
        _ ≤ _ := step2
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_iff_right (mul_ne_zero hn0 hn)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (Γ n).trace_ne_top)).1 h4
  calc (n : ℝ≥0∞) = ((1 + (n - 1) : ℕ) : ℝ≥0∞) := by congr 1; omega
    _ = 1 + ((n - 1 : ℕ) : ℝ≥0∞) := by push_cast; rfl
    _ ≤ _ := by gcongr

end LongRange

/-- **Support for asymptotically doubling costs** (`thm:support_asymp_doubling` (ii)), for bosons
and fermions: all the `n` in the support of a minimizer satisfy
`n ≤ 1 + 2/min(1-κ, 1/2) · (ρ(ℝ^d) A₁ + ħ² A₂ (1 + b/4))`, with `b = 0` for bosons. -/
theorem support_asymp_doubling [NeZero d] {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q s} (hΓ : Γ.IsMinimizer ħ w) {C R r R₀ Λ κ : ℝ}
    (h : LongRange w C R r R₀ Λ) (hκ1 : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ)
    (hfar : Γ.dens (Metric.ball 0 (R₀ / 2))ᶜ ≤ 2⁻¹) {n : ℕ} (hn : n ∈ Γ.supp) :
    (n : ℝ≥0∞) ≤ 1 + 2 * Γ.supB ħ w C r R₀ Λ (max κ (1 / 2)) (s.bV d) := by
  have h1 : max κ (1 / 2) < 1 := max_lt hκ1 (by norm_num)
  have hS := h.scale (Γ := Γ) hΓ.tot_eq (le_max_right κ (1 / 2)) h1
    (fun x => (hρ x).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) hfar
  exact h.support_le hw hwe (le_max_right _ _) hS
    (transferBound_var hw hwe hΓ (LongRange.lip_ellV r R₀) h.r_pos (LongRange.le_ellV r R₀)) hn

lemma GC.supB_ne_top [NeZero d] {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞} {C R r R₀ Λ κ : ℝ}
    (h : LongRange w C R r R₀ Λ) (hΓ : Γ.dens Set.univ ≠ ∞) {b : ℝ≥0∞} (hb : b ≠ ∞) :
    Γ.supB ħ w C r R₀ Λ κ b ≠ ∞ := by
  have h1 : LongRange.A1 w C r R₀ ≠ ∞ := by
    unfold LongRange.A1
    refine (max_lt ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 ?_)).ne
    exact ENNReal.div_ne_top h.sup_fin (h.inf_ne_zero _)
  unfold GC.supB
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hΓ h1, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩))⟩)
  exact ENNReal.div_ne_top hb (by norm_num)

/-- The support is finite. -/
theorem finite_support_asymp_doubling [NeZero d] {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q s} (hΓ : Γ.IsMinimizer ħ w) {C R r R₀ Λ κ : ℝ}
    (h : LongRange w C R r R₀ Λ) (hκ1 : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ)
    (hfar : Γ.dens (Metric.ball 0 (R₀ / 2))ᶜ ≤ 2⁻¹) : Γ.supp.Finite := by
  set T := 1 + 2 * Γ.supB ħ w C r R₀ Λ (max κ (1 / 2)) (s.bV d) with hT
  have hTt : T ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by norm_num)
    (GC.supB_ne_top h hΓ.dens_fin (Stat.bV_ne_top s))⟩
  refine (Set.finite_Iic ⌊T.toReal⌋₊).subset fun n hn => ?_
  have h1 := support_asymp_doubling hw hwe hΓ h hκ1 hρ hfar hn
  refine Set.mem_Iic.2 (Nat.le_floor ?_)
  have := ENNReal.toReal_mono hTt h1
  simpa using this

end GCOT
