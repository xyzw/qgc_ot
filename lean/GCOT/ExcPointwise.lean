import GCOT.LocalLap
import GCOT.Random

/-!
# The pointwise bound on the excess in an external potential (`thm:exc_pointwise`)

If `Γ*` minimizes `E_ħ(Γ) + ∫ v ρ_Γ` without any constraint on the density, and if `ρ > 0` is of class `C²` on the open
set `U`, then almost everywhere on `U`
`ħ² Θ_{Γ*}/ρ + ∫ w(x-y) ρ⁽²⁾(x,y)/ρ(x) dy ≤ ħ² Δ√ρ/√ρ - v`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace Laplacian

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-! ### Testing with squares of Lipschitz functions -/

lemma setLIntegral_le_of_test {F G : X d → ℝ≥0∞} (_hF : Measurable F) (hG : Measurable G) {U : Set (X d)} (hU : IsOpen U)
    (hGf : ∀ K, IsCompact K → K ⊆ U → ∫⁻ x in K, G x ≠ ∞)
    (h : ∀ a : X d → ℝ, BL a → HasCompactSupport a → tsupport a ⊆ U →
      ∫⁻ x, ENNReal.ofReal (a x ^ 2) * F x ≤ ∫⁻ x, ENNReal.ofReal (a x ^ 2) * G x) {K : Set (X d)} (hK : IsCompact K)
    (hKU : K ⊆ U) : ∫⁻ x in K, F x ≤ ∫⁻ x in K, G x := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hT : IsCompact (Metric.cthickening δ K) := hK.cthickening
  set D : ℕ → ℝ := fun n => δ / ((n : ℝ) + 1) with hD
  have hDp : ∀ n, 0 < D n := fun n => by positivity
  have hDδ : ∀ n, D n ≤ δ := fun n => div_le_self hδ.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set a : ℕ → X d → ℝ := fun n x => (thickenedIndicator (hDp n) K x : ℝ) with ha
  have ha1 : ∀ n x, a n x ≤ 1 := fun n x => by exact_mod_cast thickenedIndicator_le_one (hDp n) K x
  have ha0 : ∀ n x, 0 ≤ a n x := fun n x => NNReal.coe_nonneg _
  have haK : ∀ n, ∀ x ∈ K, a n x = 1 := fun n x hx => by
    have := thickenedIndicator_one (hDp n) K hx
    simp only [ha]; rw [this]; rfl
  have hout : ∀ n, ∀ x, x ∉ Metric.cthickening δ K → a n x = 0 := fun n x hx => by
    have := thickenedIndicator_zero (hDp n) K (x := x) fun h => hx
      (Metric.cthickening_mono (hDδ n) K (Metric.thickening_subset_cthickening _ _ h))
    simp only [ha]; rw [this]; rfl
  have hBL : ∀ n, BL (a n) := fun n => by
    refine ⟨⟨_, LipschitzWith.of_dist_le_mul fun x y =>
      (lipschitzWith_thickenedIndicator (hDp n) K).dist_le_mul x y⟩, 1, fun x => ?_⟩
    rw [abs_of_nonneg (ha0 n x)]; exact ha1 n x
  have hcs : ∀ n, HasCompactSupport (a n) := fun n => HasCompactSupport.intro hT (hout n)
  have hts : ∀ n, tsupport (a n) ⊆ U := fun n => by
    refine (closure_minimal (fun x hx => ?_) hT.isClosed).trans hδU
    by_contra hx'; exact hx (hout n x hx')
  have hmsq : ∀ n, Measurable fun x => ENNReal.ofReal (a n x ^ 2) := fun n =>
    ((hBL n).continuous.measurable.pow_const 2).ennreal_ofReal
  have hlim : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (a n x ^ 2) * G x) atTop (𝓝 (∫⁻ x in K, G x)) := by
    rw [← lintegral_indicator hK.measurableSet]
    refine tendsto_lintegral_of_dominated_convergence ((Metric.cthickening δ K).indicator G) (fun n => (hmsq n).mul hG)
      (fun n => Eventually.of_forall fun x => ?_) ?_ (Eventually.of_forall fun x => ?_)
    · show ENNReal.ofReal (a n x ^ 2) * G x ≤ _
      by_cases hx : x ∈ Metric.cthickening δ K
      · rw [indicator_of_mem hx]
        refine mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 ?_)
        exact pow_le_one₀ (ha0 n x) (ha1 n x)
      · rw [hout n x hx]; simp
    · rw [lintegral_indicator hT.measurableSet]; exact hGf _ hT hδU
    · by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [haK n x hx]; simp
      · rw [indicator_of_notMem hx]
        -- the functions vanish for `n` large
        have hxc : x ∉ closure K := by rwa [hK.isClosed.closure_eq]
        have hpos : 0 < Metric.infDist x K ∨ K = ∅ := by
          rcases K.eq_empty_or_nonempty with h0 | h0
          · exact Or.inr h0
          · exact Or.inl ((hK.isClosed.notMem_iff_infDist_pos h0).1 hx)
        have hD0 : Tendsto D atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
          rw [mul_zero] at this
          exact this.congr fun n => by rw [hD]; ring
        refine tendsto_const_nhds.congr' ?_
        rcases hpos with h1 | h1
        · filter_upwards [hD0.eventually (gt_mem_nhds h1)] with n hn
          have h2 : x ∉ Metric.thickening (D n) K := fun h3 => by
            rw [Metric.mem_thickening_iff_infDist_lt] at h3
            · exact absurd h3 (not_lt.2 hn.le)
            · by_contra h4
              rw [not_nonempty_iff_eq_empty] at h4
              rw [h4, Metric.infDist_empty] at h1; exact lt_irrefl _ h1
          have := thickenedIndicator_zero (hDp n) K h2
          simp only [ha]; rw [this]; simp
        · refine Eventually.of_forall fun n => ?_
          have := thickenedIndicator_zero (hDp n) K (x := x) (by rw [h1, Metric.thickening_empty]; exact notMem_empty x)
          simp only [ha]; rw [this]; simp
  refine ge_of_tendsto' hlim fun n => le_trans ?_ (h (a n) (hBL n) (hcs n) (hts n))
  rw [← lintegral_indicator hK.measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, haK n x hx]; simp
  · rw [indicator_of_notMem hx]; exact zero_le

/-- An inequality tested with the squares of all the Lipschitz functions of compact support in `U` is true almost
everywhere on `U`. -/
theorem ae_le_of_test {F G : X d → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) {U : Set (X d)} (hU : IsOpen U)
    (hGf : ∀ K, IsCompact K → K ⊆ U → ∫⁻ x in K, G x ≠ ∞)
    (h : ∀ a : X d → ℝ, BL a → HasCompactSupport a → tsupport a ⊆ U →
      ∫⁻ x, ENNReal.ofReal (a x ^ 2) * F x ≤ ∫⁻ x, ENNReal.ofReal (a x ^ 2) * G x) : ∀ᵐ x, x ∈ U → F x ≤ G x := by
  set T : Set (X d) := U ∩ {x | G x < F x} with hT
  have hTm : MeasurableSet T := hU.measurableSet.inter (measurableSet_lt hG hF)
  have h0 : volume T = 0 := by
    by_contra hne
    obtain ⟨K, hKT, hK, hK0⟩ := hTm.exists_lt_isCompact (pos_iff_ne_zero.2 hne)
    have hKU : K ⊆ U := hKT.trans inter_subset_left
    have h1 := setLIntegral_le_of_test hF hG hU hGf h hK hKU
    have h2 : ∫⁻ x in K, G x < ∫⁻ x in K, F x :=
      setLIntegral_strict_mono hK.measurableSet hK0.ne' hF (hGf K hK hKU) (Eventually.of_forall fun x hx => (hKT hx).2)
    exact absurd h1 (not_le.2 h2)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxU
  by_contra h1
  exact hx ⟨hxU, not_le.1 h1⟩

/-! ### The interaction with the other particles -/

/-- The pair density `ρ⁽²⁾(x,y)`, as a function. -/
noncomputable def GC.rho2 (Γ : GC d q s) : X d × X d → ℝ≥0∞ := Γ.pairS.rnDeriv (volume.prod volume)

/-- The function `∫ w(x-y) ρ⁽²⁾(x,y) dy`. -/
noncomputable def GC.pairPot (Γ : GC d q s) (w : X d → ℝ≥0∞) (x : X d) : ℝ≥0∞ := ∫⁻ y, w (x - y) * Γ.rho2 (x, y)

instance (Γ : GC d q s) (n : ℕ) : IsFiniteMeasure (Γ n).pair := ⟨by
  rw [(Γ n).pair_univ]
  exact (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
    (Γ n).trace_ne_top).lt_top⟩

instance (Γ : GC d q s) : SFinite Γ.pairS := by unfold GC.pairS; infer_instance

lemma GC.pairS_ac (Γ : GC d q s) : Γ.pairS ≪ (volume : Measure (X d)).prod volume := by
  unfold GC.pairS
  exact Measure.absolutelyContinuous_sum_left fun n => (Γ n).pair_ac

lemma GC.pairS_eq (Γ : GC d q s) : Γ.pairS = (volume.prod volume).withDensity Γ.rho2 :=
  (Measure.withDensity_rnDeriv_eq _ _ Γ.pairS_ac).symm

lemma GC.measurable_rho2 (Γ : GC d q s) : Measurable Γ.rho2 := Measure.measurable_rnDeriv _ _

lemma GC.measurable_pairPot (Γ : GC d q s) {w : X d → ℝ≥0∞} (hw : Measurable w) : Measurable (Γ.pairPot w) :=
  Measurable.lintegral_prod_right' (f := fun p : X d × X d => w (p.1 - p.2) * Γ.rho2 p)
    ((hw.comp (measurable_fst.sub measurable_snd)).mul Γ.measurable_rho2)

lemma GC.lintegral_pairS (Γ : GC d q s) {w : X d → ℝ≥0∞} (hw : Measurable w) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p, φ p.1 * w (p.1 - p.2) ∂Γ.pairS = ∫⁻ x, φ x * Γ.pairPot w x := by
  have hwm : Measurable fun p : X d × X d => w (p.1 - p.2) := hw.comp (measurable_fst.sub measurable_snd)
  have hm : Measurable fun p : X d × X d => φ p.1 * w (p.1 - p.2) := (hφ.comp measurable_fst).mul hwm
  rw [Γ.pairS_eq, lintegral_withDensity_eq_lintegral_mul _ Γ.measurable_rho2 hm,
    lintegral_prod _ (Γ.measurable_rho2.mul hm).aemeasurable]
  refine lintegral_congr fun x => ?_
  unfold GC.pairPot
  have hm' : Measurable fun y => w (x - y) * Γ.rho2 (x, y) :=
    (hw.comp (measurable_const.sub measurable_id)).fun_mul (Γ.measurable_rho2.comp measurable_prodMk_left)
  rw [← lintegral_const_mul _ hm']
  refine lintegral_congr fun y => ?_
  show Γ.rho2 (x, y) * (φ x * w (x - y)) = φ x * (w (x - y) * Γ.rho2 (x, y))
  ring

/-! ### The theorem -/

section main

variable {ħ : ℝ} {w : X d → ℝ≥0∞} {v : X d → ℝ} {Γ : GC d q s}

lemma continuousOn_laplacian {U : Set (X d)} (hU : IsOpen U) {r : X d → ℝ} (hr : ContDiffOn ℝ 2 r U) :
    ContinuousOn (Δ r) U := by
  intro x hx
  obtain ⟨g, hg, -, h1⟩ := exists_c2_extension hU (isCompact_singleton (x := x)) (singleton_subset_iff.2 hx) hr
  rw [nhdsSet_singleton] at h1
  have h2 : Δ g =ᶠ[𝓝 x] Δ r := InnerProductSpace.laplacian_congr_nhds h1
  have h3 : Continuous (Δ g) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin d) ℝ)]
    refine continuous_finsetSum _ fun i _ => ?_
    exact (hg.continuous_iteratedFDeriv (m := 2) le_rfl).eval_const _
  exact (h3.continuousAt.congr h2).continuousWithinAt

/-- The tested inequality. -/
lemma GC.IsPotMin.tested (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hv : Measurable v)
    (h : Γ.IsPotMin ħ w v) {U : Set (X d)} (hU : IsOpen U) {r : X d → ℝ} (hr : ContDiffOn ℝ 2 r U)
    (hre : ∀ᵐ x, x ∈ U → Γ.sqrtD x = r x) {a : X d → ℝ} (ha : BL a) (hac : HasCompactSupport a) (haU : tsupport a ⊆ U) :
    ∫⁻ x, ENNReal.ofReal (a x ^ 2) * (ENNReal.ofReal (ħ ^ 2) * Γ.theta x
        + ENNReal.ofReal (ħ ^ 2) * ENNReal.ofReal (-(U.indicator (fun x => r x * Δ r x) x)) + Γ.pairPot w x
        + posV v x * ENNReal.ofReal (Γ.sqrtD x ^ 2))
      ≤ ∫⁻ x, ENNReal.ofReal (a x ^ 2) * (ENNReal.ofReal (ħ ^ 2) * ENNReal.ofReal (U.indicator (fun x => r x * Δ r x) x)
        + negV v x * ENNReal.ofReal (Γ.sqrtD x ^ 2)) := by
  classical
  obtain ⟨g, hg, hgc, hgr⟩ := exists_c2_extension hU hac haU hr
  have hgr' := eventually_nhdsSet_iff_forall.1 hgr
  have ha0 : ∀ x, x ∉ tsupport a → a x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hgx : ∀ x ∈ tsupport a, g x = r x := fun x hx => (hgr' x hx).self_of_nhds
  have hΔx : ∀ x ∈ tsupport a, Δ g x = Δ r x := fun x hx =>
    (InnerProductSpace.laplacian_congr_nhds (hgr' x hx)).self_of_nhds
  set Q : X d → ℝ := U.indicator fun x => r x * Δ r x with hQ
  have hQx : ∀ x, a x ^ 2 * g x * Δ g x = a x ^ 2 * Q x := by
    intro x
    by_cases hx : x ∈ tsupport a
    · rw [hQ, indicator_of_mem (haU hx), hgx x hx, hΔx x hx]; ring
    · rw [ha0 x hx]; ring
  have hcr : ContinuousOn (fun x => r x * Δ r x) U := hr.continuousOn.mul (continuousOn_laplacian hU hr)
  have hQm : Measurable Q := by
    have := hcr.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) hU.measurableSet
    rw [hQ]
    convert this using 1
    ext1 x
    simp [indicator, piecewise]
  have hF : ∀ c, (trFlow d (coord c)).Reg fun x => a x * Γ.sqrtD x := fun c =>
    (Γ.reg_sqrtD h.kin_fin h.dens_fin c).smul_bl ha.continuous.measurable ha.2.choose_spec
      fun t z => bl_shift ha.1.choose_spec c t z
  have hFe : (fun x => a x * Γ.sqrtD x) =ᵐ[volume] fun x => a x * g x := by
    filter_upwards [hre] with x hx
    by_cases hxa : x ∈ tsupport a
    · rw [hx (haU hxa), hgx x hxa]
    · rw [ha0 x hxa]; ring
  have key1 := weiz_ibp hg hgc ha hF hFe
  simp_rw [hQx] at key1
  have key2 := h.remove hħ hw hwe hv ha
  have hsm := Γ.measurable_sqrtD
  have ham : Measurable fun x => ENNReal.ofReal (a x ^ 2) := (ha.continuous.measurable.pow_const 2).ennreal_ofReal
  have hDm : Measurable fun x => ENNReal.ofReal (Γ.sqrtD x ^ 2) := (hsm.pow_const 2).ennreal_ofReal
  have hdens : ∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂Γ.dens = ∫⁻ x, φ x * ENNReal.ofReal (Γ.sqrtD x ^ 2) := by
    intro φ hφ
    conv_lhs => rw [Γ.dens_eq h.dens_fin]
    rw [lintegral_withDensity_eq_lintegral_mul _ hDm hφ]
    exact lintegral_congr fun x => mul_comm _ _
  have hgrad : ∫⁻ x, gradSq a x ∂Γ.dens = ∫⁻ x, gradSq a x * ENNReal.ofReal (g x ^ 2) := by
    rw [hdens _ (measurable_gradSq ha.continuous)]
    refine lintegral_congr_ae ?_
    filter_upwards [hre] with x hx
    by_cases hxa : x ∈ tsupport a
    · rw [hx (haU hxa), hgx x hxa]
    · have : gradSq a x = 0 := by
        unfold gradSq
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [lineDeriv_zero_of_notMem hxa]; simp
      rw [this, zero_mul, zero_mul]
  rw [Γ.lintegral_pairS hw ham, hgrad, hdens _ (ham.fun_mul (measurable_posV hv)),
    hdens _ (ham.fun_mul (measurable_negV hv))] at key2
  set E := ENNReal.ofReal (ħ ^ 2) with hE
  set R := ∫⁻ x, gradSq a x * ENNReal.ofReal (g x ^ 2) with hR
  set Pp := ∫⁻ x, ENNReal.ofReal (a x ^ 2 * Q x) with hPp
  set Pn := ∫⁻ x, ENNReal.ofReal (-(a x ^ 2 * Q x)) with hPn
  set W := weiz fun x => a x * Γ.sqrtD x with hW
  have hWf : W ≠ ∞ := ENNReal.sum_ne_top.2 fun c _ => (hF c).en
  have hPpf : Pp ≠ ∞ := by
    have h1 : Integrable fun x => a x ^ 2 * Q x := by
      obtain ⟨M, hM⟩ := ha.2
      obtain ⟨C, hC⟩ := hac.exists_bound_of_continuousOn (hcr.mono haU)
      refine integrable_of_bdd_supp ((ha.continuous.measurable.pow_const 2).mul hQm) (C := M ^ 2 * |C|) (fun x => ?_) hac
        fun x hx => by rw [ha0 x hx]; ring
      rw [abs_mul, abs_pow]
      by_cases hx : x ∈ tsupport a
      · refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hM x) 2) ?_ (abs_nonneg _) (sq_nonneg _)
        rw [hQ, indicator_of_mem (haU hx)]
        exact (hC x hx).trans (le_abs_self _)
      · rw [ha0 x hx]; simp; positivity
    exact h1.lintegral_lt_top.ne
  have hRf : R ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hWf, hPpf⟩) (by rw [key1]; exact le_self_add)
  have hERf : E * R ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRf
  have hEQ : ∀ f : X d → ℝ, ∀ x, ENNReal.ofReal (a x ^ 2) * ENNReal.ofReal (f x) = ENNReal.ofReal (a x ^ 2 * f x) :=
    fun f x => (ENNReal.ofReal_mul (sq_nonneg _)).symm
  have hPp' : Pp = ∫⁻ x, ENNReal.ofReal (a x ^ 2) * ENNReal.ofReal (Q x) := lintegral_congr fun x => (hEQ Q x).symm
  have hPn' : Pn = ∫⁻ x, ENNReal.ofReal (a x ^ 2) * ENNReal.ofReal (-Q x) := lintegral_congr fun x => by
    rw [hEQ fun x => -Q x]; congr 1; ring
  have hθ := Γ.measurable_theta
  have hpp := Γ.measurable_pairPot hw
  have hQp : Measurable fun x => ENNReal.ofReal (Q x) := hQm.ennreal_ofReal
  have hQn : Measurable fun x => ENNReal.ofReal (-Q x) := hQm.neg.ennreal_ofReal
  have hpv := measurable_posV hv
  have hnv := measurable_negV hv
  have e1 : ∫⁻ x, ENNReal.ofReal (a x ^ 2) * (E * Γ.theta x + E * ENNReal.ofReal (-Q x) + Γ.pairPot w x
        + posV v x * ENNReal.ofReal (Γ.sqrtD x ^ 2))
      = E * (∫⁻ x, ENNReal.ofReal (a x ^ 2) * Γ.theta x) + E * Pn + (∫⁻ x, ENNReal.ofReal (a x ^ 2) * Γ.pairPot w x)
        + ∫⁻ x, ENNReal.ofReal (a x ^ 2) * posV v x * ENNReal.ofReal (Γ.sqrtD x ^ 2) := by
    rw [hPn', ← lintegral_const_mul _ (ham.fun_mul hθ), ← lintegral_const_mul _ (ham.fun_mul hQn),
      ← lintegral_add_left ((ham.fun_mul hθ).const_mul E), ← lintegral_add_right _ (ham.fun_mul hpp),
      ← lintegral_add_right _ ((ham.fun_mul hpv).fun_mul hDm)]
    exact lintegral_congr fun x => by ring
  have e2 : ∫⁻ x, ENNReal.ofReal (a x ^ 2) * (E * ENNReal.ofReal (Q x) + negV v x * ENNReal.ofReal (Γ.sqrtD x ^ 2))
      = E * Pp + ∫⁻ x, ENNReal.ofReal (a x ^ 2) * negV v x * ENNReal.ofReal (Γ.sqrtD x ^ 2) := by
    rw [hPp', ← lintegral_const_mul _ (ham.fun_mul hQp), ← lintegral_add_left ((ham.fun_mul hQp).const_mul E)]
    exact lintegral_congr fun x => by ring
  rw [e1, e2]
  refine (ENNReal.add_le_add_iff_left hERf).1 ?_
  set A₁ := ∫⁻ x, ENNReal.ofReal (a x ^ 2) * Γ.theta x
  set A₂ := ∫⁻ x, ENNReal.ofReal (a x ^ 2) * Γ.pairPot w x
  set A₃ := ∫⁻ x, ENNReal.ofReal (a x ^ 2) * posV v x * ENNReal.ofReal (Γ.sqrtD x ^ 2)
  set A₄ := ∫⁻ x, ENNReal.ofReal (a x ^ 2) * negV v x * ENNReal.ofReal (Γ.sqrtD x ^ 2)
  calc E * R + (E * A₁ + E * Pn + A₂ + A₃) = (E * A₁ + E * (R + Pn)) + A₂ + A₃ := by ring
    _ = E * (A₁ + W) + A₂ + A₃ + E * Pp := by rw [← key1]; ring
    _ ≤ E * R + A₄ + E * Pp := add_le_add key2 le_rfl
    _ = _ := by ring

/-- **Pointwise bound in an external potential** (`thm:exc_pointwise`). Let `Γ` be a minimizer of `E_ħ(Γ) + ∫ v ρ_Γ`
without constraint on the density, and let `U` be an open set on which the density is a positive function `ρ` of class
`C²`. Then, almost everywhere on `U`,
`ħ² Θ_Γ/ρ + ∫ w(x-y) ρ⁽²⁾(x,y)/ρ(x) dy ≤ ħ² Δ√ρ/√ρ - v`. -/
theorem GC.IsPotMin.excess_pointwise (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hv : Measurable v)
    (h : Γ.IsPotMin ħ w v) {U : Set (X d)} (hU : IsOpen U) {ρ : X d → ℝ} (hρ0 : ∀ x ∈ U, 0 < ρ x) (hρ2 : ContDiffOn ℝ 2 ρ U)
    (hρ : Γ.dens.restrict U = (volume.restrict U).withDensity fun x => ENNReal.ofReal (ρ x)) :
    ∀ᵐ x, x ∈ U → Γ.theta x ≠ ∞ ∧ Γ.pairPot w x ≠ ∞ ∧
      ħ ^ 2 * ((Γ.theta x).toReal / ρ x) + (Γ.pairPot w x).toReal / ρ x
        ≤ ħ ^ 2 * (Δ (fun y => √(ρ y)) x / √(ρ x)) - v x := by
  classical
  set r : X d → ℝ := fun y => √(ρ y) with hr
  have hr2 : ContDiffOn ℝ 2 r U := hρ2.sqrt fun x hx => (hρ0 x hx).ne'
  have hsm := Γ.measurable_sqrtD
  have hDm : Measurable fun x => ENNReal.ofReal (Γ.sqrtD x ^ 2) := (hsm.pow_const 2).ennreal_ofReal
  have hDρ : ∀ᵐ x, x ∈ U → Γ.sqrtD x ^ 2 = ρ x := by
    rw [Γ.dens_eq h.dens_fin, restrict_withDensity hU.measurableSet,
      withDensity_eq_iff_of_sigmaFinite hDm.aemeasurable
        ((hρ2.continuousOn.aemeasurable hU.measurableSet).ennreal_ofReal)] at hρ
    filter_upwards [(ae_restrict_iff' hU.measurableSet).1 hρ] with x hx hxU
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (hρ0 x hxU).le).1 (hx hxU)
  have hre : ∀ᵐ x, x ∈ U → Γ.sqrtD x = r x := by
    filter_upwards [hDρ] with x hx hxU
    rw [hr]; simp only
    rw [← hx hxU, Real.sqrt_sq (Γ.sqrtD_nonneg x)]
  set Q : X d → ℝ := U.indicator fun x => r x * Δ r x with hQ
  have hcr : ContinuousOn (fun x => r x * Δ r x) U := hr2.continuousOn.mul (continuousOn_laplacian hU hr2)
  have hQm : Measurable Q := by
    have := hcr.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) hU.measurableSet
    rw [hQ]
    convert this using 1
    ext1 x
    simp [indicator, piecewise]
  set E := ENNReal.ofReal (ħ ^ 2) with hE
  have hθ := Γ.measurable_theta
  have hpp := Γ.measurable_pairPot hw
  have hpv := measurable_posV hv
  have hnv := measurable_negV hv
  have key := ae_le_of_test
    (F := fun x => E * Γ.theta x + E * ENNReal.ofReal (-Q x) + Γ.pairPot w x + posV v x * ENNReal.ofReal (Γ.sqrtD x ^ 2))
    (G := fun x => E * ENNReal.ofReal (Q x) + negV v x * ENNReal.ofReal (Γ.sqrtD x ^ 2))
    ((((hθ.const_mul E).add (hQm.neg.ennreal_ofReal.const_mul E)).add hpp).add (hpv.mul hDm))
    ((hQm.ennreal_ofReal.const_mul E).add (hnv.mul hDm)) hU ?_
    fun a ha hac haU => h.tested hħ hw hwe hv hU hr2 hre ha hac haU
  · filter_upwards [key, hDρ] with x h1 h2 hxU
    have h1 := h1 hxU
    have hρx := hρ0 x hxU
    simp only [hQ, indicator_of_mem hxU, h2 hxU, posV, negV] at h1
    set y := r x * Δ r x with hy
    have hRf : E * ENNReal.ofReal y + ENNReal.ofReal (-v x) * ENNReal.ofReal (ρ x) ≠ ∞ := by finiteness
    have hLf := ne_top_of_le_ne_top hRf h1
    have hE0 : E ≠ 0 := by rw [hE, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hθf : Γ.theta x ≠ ∞ := fun ht => by
      rw [ht, ENNReal.mul_top hE0, top_add, top_add, top_add] at hLf; exact hLf rfl
    have hPf : Γ.pairPot w x ≠ ∞ := fun ht => by
      rw [ht, add_top, top_add] at hLf; exact hLf rfl
    refine ⟨hθf, hPf, ?_⟩
    have h3 := (ENNReal.toReal_le_toReal hLf hRf).2 h1
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at h3
    simp only [ENNReal.toReal_mul, hE, ENNReal.toReal_ofReal (sq_nonneg ħ), ENNReal.toReal_ofReal hρx.le,
      ENNReal.toReal_ofReal'] at h3
    have h4 : max y 0 - max (-y) 0 = y := by
      rcases le_total 0 y with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have h5 : max (v x) 0 - max (-v x) 0 = v x := by
      rcases le_total 0 (v x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have h6 : ħ ^ 2 * (Γ.theta x).toReal + (Γ.pairPot w x).toReal ≤ ħ ^ 2 * y - v x * ρ x := by
      have e1 : ħ ^ 2 * y = ħ ^ 2 * max y 0 - ħ ^ 2 * max (-y) 0 := by rw [← mul_sub, h4]
      have e2 : v x * ρ x = max (v x) 0 * ρ x - max (-v x) 0 * ρ x := by rw [← sub_mul, h5]
      linarith
    have hrx : 0 < √(ρ x) := Real.sqrt_pos.2 hρx
    have h7 : y / ρ x = Δ r x / √(ρ x) := by
      rw [hy, div_eq_div_iff hρx.ne' hrx.ne']
      have : r x = √(ρ x) := rfl
      rw [this]
      linear_combination (Δ r x) * Real.mul_self_sqrt hρx.le
    calc _ = (ħ ^ 2 * (Γ.theta x).toReal + (Γ.pairPot w x).toReal) / ρ x := by ring
      _ ≤ (ħ ^ 2 * y - v x * ρ x) / ρ x := div_le_div_of_nonneg_right h6 hρx.le
      _ = ħ ^ 2 * (y / ρ x) - v x := by field_simp
      _ = _ := by rw [h7]
  · intro K hK hKU
    rw [lintegral_add_right _ (hnv.fun_mul hDm)]
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcr.mono hKU)
      refine ne_top_of_le_ne_top (b := ∫⁻ _ in K, E * ENNReal.ofReal C) ?_ (setLIntegral_mono measurable_const fun x hx => ?_)
      · rw [setLIntegral_const]
        exact ENNReal.mul_ne_top (by finiteness) hK.measure_lt_top.ne
      · rw [hQ, indicator_of_mem (hKU hx)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx))) _
    · refine ne_top_of_le_ne_top h.negV_fin ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_))
      conv_rhs => rw [Γ.dens_eq h.dens_fin]
      rw [lintegral_withDensity_eq_lintegral_mul _ hDm hnv]
      exact lintegral_congr fun x => mul_comm _ _

end main

end GCOT
