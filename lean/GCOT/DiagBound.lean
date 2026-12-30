import GCOT.Diagonal

/-!
# The diagonal estimate for minimizers

Part (i) of `thm:support_asymp_doubling`, i.e. the weighted estimate `eq:weighted_diagonal_estimate`, and its
special case `eq:diagonal_estimate`, for bosons and fermions.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-- The **weighted diagonal estimate** with the constant `B`: for all the sectors `N` and all the
families `Gᵢ` of bounded Lipschitz functions, where `Gᵢ` is symmetric in the particles `j ≠ i`,
`∑ᵢ E_N[Gᵢ² ∑_{j≠i} w(xᵢ-xⱼ)] ≤ ∑ᵢ E_N[B Gᵢ² + ħ² |∇Gᵢ|²]`. -/
def GC.DiagBound (Γ : GC d q s) (ħ : ℝ) (w : X d → ℝ≥0∞) (B : ℝ≥0∞) : Prop :=
  ∀ (N : ℕ) (G : Fin N → (Fin N → X d) → ℝ), (∀ i, BL (G i)) → EquivG G →
    ∑ i, ∫⁻ x, ENNReal.ofReal (G i x ^ 2) * selfP w i x ∂(Γ N).plaw
      ≤ ∑ i, ∫⁻ x, ENNReal.ofReal (G i x ^ 2) * B
          + ENNReal.ofReal (ħ ^ 2) * gradSqP (G i) x ∂(Γ N).plaw

/-- The constant `B_{ρ,r} = (ρ(ℝ^d) M(r) + 2κħ²/r²)/(1-κ) + bħ²/r²` of the paper. -/
noncomputable def GC.Bdiag (Γ : GC d q s) (ħ : ℝ) (w : X d → ℝ≥0∞) (r κ : ℝ) (b : ℝ≥0∞) : ℝ≥0∞ :=
  (Γ.dens Set.univ * supW w r + ENNReal.ofReal (2 * κ * ħ ^ 2 / r ^ 2)) / ENNReal.ofReal (1 - κ)
    + b * ENNReal.ofReal (ħ ^ 2 / r ^ 2)

/-- The constant `b`: `0` for bosons and `4 λ₁(B₁)` for fermions. -/
noncomputable def Stat.bC (s : Stat) (d : ℕ) : ℝ≥0∞ :=
  match s with
  | .boson => 0
  | .fermion => 4 * lam1 d

lemma Stat.bC_ne_top (s : Stat) : s.bC d ≠ ∞ := by
  cases s
  · exact ENNReal.zero_ne_top
  · exact ENNReal.mul_ne_top (by norm_num) lam1_ne_top

/-- The transfer inequality at a constant scale, for both statistics. -/
theorem transferBound_const {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q s} (h : Γ.IsMinimizer ħ w) {r : ℝ} (hr : 0 < r) :
    Γ.TransferBound ħ w (fun _ => r) (s.bC d) := by
  cases s
  · exact transferBound_boson hw hwe h _
  · exact transferBound_fermion_const hw hwe h hr

lemma GC.Bdiag_ne_top {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞} {r κ : ℝ} {b : ℝ≥0∞}
    (hΓ : Γ.dens Set.univ ≠ ∞) (hM : supW w r ≠ ∞) (hκ : κ < 1) (hb : b ≠ ∞) :
    Γ.Bdiag ħ w r κ b ≠ ∞ := by
  unfold GC.Bdiag
  refine ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hΓ hM, ENNReal.ofReal_ne_top⟩) ?_, ENNReal.mul_ne_top hb ENNReal.ofReal_ne_top⟩
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith

lemma GC.diagB_const {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞} {r κ : ℝ} {b : ℝ≥0∞} (hr : 0 < r)
    (hκ : κ < 1) (x : X d) :
    Γ.diagB ħ w (fun _ => r) κ 0 b x = Γ.Bdiag ħ w r κ b := by
  have h1 : 0 < 1 - κ := by linarith
  unfold GC.diagB GC.Bdiag
  rw [ENNReal.div_eq_inv_mul, ENNReal.ofReal_inv_of_pos h1, mul_add, mul_add, ← add_assoc,
    mul_comm (Γ.dens Set.univ)]
  congr 1
  · congr 1
    rw [← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (inv_nonneg.2 h1.le)]
    congr 1
    simp only [NNReal.coe_zero]
    field_simp
    ring
  · rw [mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg _), mul_one_div]

/-- **The weighted diagonal estimate for minimizers** (`eq:weighted_diagonal_estimate`), for bosons
and fermions. -/
theorem diagBound {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {Γ : GC d q s} (h : Γ.IsMinimizer ħ w) {r κ : ℝ} (hr : 0 < r) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) :
    Γ.DiagBound ħ w (Γ.Bdiag ħ w r κ (s.bC d)) := by
  have hS : Γ.Scale (fun _ => r) r κ 0 :=
    ⟨h.tot_eq, hr, fun _ => le_rfl, LipschitzWith.const r, hκ0, hκ, hρ⟩
  intro N G hG hGe
  have := hS.weighted_diagonal hw (transferBound_const hw hwe h hr) hG hGe
  simp_rw [GC.diagB_const hr hκ] at this
  exact this

/-! ### The interaction of a particle with its companions -/

lemma Comp.lintegral_plaw_pair {n : ℕ} (C : Comp d q s n) {φ : X d × X d → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∑ i, ∫⁻ x, ∑ j ∈ Finset.univ.erase i, φ (x i, x j) ∂C.plaw = ∫⁻ p, φ p ∂C.pair := by
  unfold Comp.plaw Comp.pair
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ j, Measurable fun x : Fin n → X d => φ (x i, x j) := fun j => by fun_prop
  rw [lintegral_finsetSum_measure, lintegral_finsetSum _ fun j _ => h1 j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_map (h1 j) measurable_pos, lintegral_map hφ (by fun_prop)]
  rfl

lemma Comp.lintegral_plaw_oneSum {n : ℕ} (C : Comp d q s n) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∑ i, ∫⁻ x, φ (x i) ∂C.plaw = ∫⁻ x, φ x ∂C.dens := by
  rw [← C.lintegral_plaw_sum hφ, lintegral_finsetSum _ fun i _ => by fun_prop]

lemma gradSqP_const {n : ℕ} (c : ℝ) (x : Fin n → X d) : gradSqP (fun _ => c) x = 0 := by
  unfold gradSqP
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun c _ => ?_
  simp [lineDeriv]

/-- A weight depending on the position of the particle only. -/
lemma gradSqP_one {n : ℕ} {f : X d → ℝ} {i : Fin n} (x : Fin n → X d) :
    gradSqP (fun x : Fin n → X d => f (x i)) x = gradSq f (x i) := by
  unfold gradSqP gradSq
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun c _ => ?_
    congr 2
    unfold lineDeriv
    congr 1
    ext1 t
    simp [dirP]
  · intro j _ hj
    refine Finset.sum_eq_zero fun c _ => ?_
    have : (fun t : ℝ => f ((x + t • dirP j c) i)) = fun _ => f (x i) := by
      ext1 t; simp [dirP, hj.symm]
    unfold lineDeriv
    rw [this]; simp
  · simp

variable {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞} {B : ℝ≥0∞}

/-- **The diagonal estimate** (`eq:diagonal_estimate`), unnormalized. -/
theorem GC.DiagBound.pair_le (h : Γ.DiagBound ħ w B) (hw : Measurable w) (N : ℕ) :
    ∫⁻ p, w (p.1 - p.2) ∂(Γ N).pair ≤ N * (Γ N).trace * B := by
  have h1 := h N (fun _ _ => 1) (fun _ => BL.const 1) fun _ _ _ => rfl
  simp only [one_pow, ENNReal.ofReal_one, one_mul, gradSqP_const, mul_zero, add_zero,
    lintegral_const, Comp.plaw_univ] at h1
  have h2 := (Γ N).lintegral_plaw_pair (φ := fun p => w (p.1 - p.2)) (by fun_prop)
  unfold selfP at h1
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  simp; ring

lemma norm_aux {a c e : ℝ≥0∞} (h0 : a ≠ 0) (ht : a ≠ ∞) (h : c ≤ e * a) : a⁻¹ * c ≤ e := by
  calc a⁻¹ * c ≤ a⁻¹ * (e * a) := by gcongr
    _ = (a⁻¹ * a) * e := by ring
    _ = e := by rw [ENNReal.inv_mul_cancel h0 ht, one_mul]

/-- **The diagonal estimate** (`eq:diagonal_estimate`): for `N ≥ 1` in the support,
`(1/N) ∬ w(x-y) ρ⁽²⁾_N(x,y) dx dy ≤ B`. -/
theorem GC.DiagBound.diagonal (h : Γ.DiagBound ħ w B) (hw : Measurable w) {N : ℕ}
    (hN : N ∈ Γ.supp) (hN1 : 1 ≤ N) : (N : ℝ≥0∞)⁻¹ * ∫⁻ p, w (p.1 - p.2) ∂(Γ.npair N) ≤ B := by
  unfold GC.npair
  rw [lintegral_smul_measure, smul_eq_mul]
  refine norm_aux (by exact_mod_cast (by omega : N ≠ 0)) (ENNReal.natCast_ne_top N) ?_
  refine norm_aux hN (Γ N).trace_ne_top ?_
  refine (h.pair_le hw N).trans (le_of_eq ?_)
  ring

/-- The weighted estimate for a function of the position of one particle:
`∬ f(x)² w(x-y) ρ⁽²⁾_N(x,y) dx dy ≤ ∫ (B f² + ħ²|∇f|²) ρ_N`. -/
theorem GC.DiagBound.one_body (h : Γ.DiagBound ħ w B) (hw : Measurable w) {f : X d → ℝ} (hf : BL f)
    (N : ℕ) :
    ∫⁻ p, ENNReal.ofReal (f p.1 ^ 2) * w (p.1 - p.2) ∂(Γ.npair N)
      ≤ ∫⁻ x, (ENNReal.ofReal (f x ^ 2) * B + ENNReal.ofReal (ħ ^ 2) * ‖fderiv ℝ f x‖ₑ ^ 2)
          ∂(Γ.ndens N) := by
  have hfm := hf.continuous.measurable
  have h1 := h N (fun i x => f (x i)) (fun i => hf.comp (LipschitzWith.eval i)) fun π i x => rfl
  simp_rw [gradSqP_one] at h1
  have h2 := (Γ N).lintegral_plaw_pair (φ := fun p => ENNReal.ofReal (f p.1 ^ 2) * w (p.1 - p.2))
    (by fun_prop)
  have hgm : Measurable (gradSq f) := by
    unfold gradSq
    exact Finset.measurable_fun_sum _ fun c _ =>
      (measurable_lineDeriv hf.continuous).eNorm.pow_const 2
  have h3 := (Γ N).lintegral_plaw_oneSum (φ := fun x => ENNReal.ofReal (f x ^ 2) * B
    + ENNReal.ofReal (ħ ^ 2) * gradSq f x) (by fun_prop)
  unfold selfP at h1
  simp_rw [Finset.mul_sum] at h1
  rw [h2, h3] at h1
  have h4 : ∫⁻ x, (ENNReal.ofReal (f x ^ 2) * B + ENNReal.ofReal (ħ ^ 2) * gradSq f x) ∂(Γ N).dens
      = ∫⁻ x, (ENNReal.ofReal (f x ^ 2) * B + ENNReal.ofReal (ħ ^ 2) * ‖fderiv ℝ f x‖ₑ ^ 2)
          ∂(Γ N).dens := by
    refine lintegral_congr_ae ?_
    filter_upwards [(Γ N).dens_ac.ae_le (gradSq_ae_eq hf.1.choose_spec)] with x hx
    rw [hx]
  rw [h4] at h1
  unfold GC.npair GC.ndens
  rw [lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  gcongr

/-- Companions at a small distance: `m(ε) ∬_{|x-y| ≤ ε} ρ⁽²⁾_N ≤ N B`. -/
theorem GC.DiagBound.close_pairs (h : Γ.DiagBound ħ w B) (hw : Measurable w) {N : ℕ}
    (hN : N ∈ Γ.supp) (ε : ℝ) :
    infW w ε * Γ.npair N {p | ‖p.1 - p.2‖ ≤ ε} ≤ N * B := by
  have hms : MeasurableSet {p : X d × X d | ‖p.1 - p.2‖ ≤ ε} :=
    measurableSet_le (by fun_prop) measurable_const
  have h1 : infW w ε * (Γ N).pair {p | ‖p.1 - p.2‖ ≤ ε} ≤ N * B * (Γ N).trace := by
    calc _ = ∫⁻ p, {p : X d × X d | ‖p.1 - p.2‖ ≤ ε}.indicator (fun _ => infW w ε) p ∂(Γ N).pair := by
          rw [lintegral_indicator hms, setLIntegral_const]
      _ ≤ ∫⁻ p, w (p.1 - p.2) ∂(Γ N).pair := by
          refine lintegral_mono fun p => ?_
          by_cases hp : p ∈ {p : X d × X d | ‖p.1 - p.2‖ ≤ ε}
          · rw [Set.indicator_of_mem hp]; exact infW_le w hp
          · rw [Set.indicator_of_notMem hp]; exact bot_le
      _ ≤ _ := (h.pair_le hw N).trans (le_of_eq (by ring))
  unfold GC.npair
  rw [smul_apply, smul_eq_mul, mul_left_comm]
  exact norm_aux hN (Γ N).trace_ne_top h1

end GCOT
