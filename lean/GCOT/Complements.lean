import GCOT.Consequences
import GCOT.UEGBall
import GCOT.Poisson

/-!
# Complements

Three statements which complete the results of other files:
* `riesz_truncated`: the truncated problem for Riesz costs (end of `thm:riesz_number_moments` (i));
* `exponential_diagonal_sector`: the suppression of the close pairs in each sector (first line of
  `eq:exponential_diagonal`);
* `str_identity_full`: `eq:str_identity` when one only assumes `√P_n ∈ H¹` for every `n`. Then the two sides can be
  infinite.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat} {ħ : ℝ}

/-- **The truncated problem for Riesz costs** (`thm:riesz_number_moments` (i)): if `ρ` is supported in a set of diameter
`D`, then `F^ħ_{≤K}(ρ) = F^ħ(ρ)` with `K = ⌊1 + B_{ρ,r} D^s⌋`. -/
theorem riesz_truncated {Γ : GC d q s} {r κ : ℝ} {e : ℝ} (he : 0 < e) (h : Γ.IsMinimizer ħ (riesz d e)) (hr : 0 < r)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ)
    {S : Set (X d)} (hS : MeasurableSet S) (h0 : Γ.dens Sᶜ = 0) {D : ℝ} (hD0 : 0 < D)
    (hD : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) :
    universalFon d q s ħ (riesz d e) {n | n ≤ ⌊1 + (Γ.Bdiag ħ (riesz d e) r κ (s.bC d)).toReal * D ^ e⌋₊} Γ.dens
      = GC.universalF d q s ħ (riesz d e) Γ.dens := by
  refine h.universalFon_eq fun n hn => ?_
  have hB := GC.Bdiag_ne_top (ħ := ħ) h.dens_fin (supW_riesz_ne_top he hr) hκ (Stat.bC_ne_top (d := d) s)
  have h1 := riesz_number_cutoff he h hr hκ0 hκ hρ hS h0 hD0 hD hn
  have hne : Γ.Bdiag ħ (riesz d e) r κ (s.bC d) * ENNReal.ofReal (D ^ e) ≠ ∞ := ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hne⟩) h1
  rw [ENNReal.toReal_natCast, ENNReal.toReal_add ENNReal.one_ne_top hne, ENNReal.toReal_one, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h2
  exact Nat.le_floor h2

/-- **Exponential suppression of close pairs** in one sector (`cor:exponential_diagonal`, first line):
`P_N(D_a) ≤ N B_{ρ,r} / δ · exp(-a √δ / ħ)`, where `P_N` is the law of the positions in the normalized component. -/
theorem exponential_diagonal_sector {Γ : GC d q s} {w : X d → ℝ≥0∞} {r κ : ℝ} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (h : Γ.IsMinimizer ħ w)
    (hħ : 0 < ħ) (hr : 0 < r) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) (hM : supW w r ≠ ∞) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ)
    (hm : Γ.Bdiag ħ w r κ (s.bC d) + ENNReal.ofReal δ ≤ infW w (2 * a)) {N : ℕ} (hN : N ∈ Γ.supp) :
    (Γ N).trace⁻¹ * (Γ N).plaw (closeSet d N a) ≤ N * Γ.Bdiag ħ w r κ (s.bC d)
      / ENNReal.ofReal δ * ENNReal.ofReal (Real.exp (-(a * √δ / ħ))) := by
  have hδ0 : ENNReal.ofReal δ ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hδ
  have key := (diagBound hw hwe h hr hκ0 hκ hρ).suppression hħ
    (GC.Bdiag_ne_top h.dens_fin hM hκ (Stat.bC_ne_top s)) ha hδ hm N
  have h1 := (ENNReal.mul_le_iff_le_inv hδ0 ENNReal.ofReal_ne_top).1 key
  have ht : (Γ N).trace⁻¹ * (Γ N).trace = 1 := ENNReal.inv_mul_cancel hN (Γ N).trace_ne_top
  set B := Γ.Bdiag ħ w r κ (s.bC d)
  set E := ENNReal.ofReal (Real.exp (-(a * √δ / ħ)))
  calc (Γ N).trace⁻¹ * (Γ N).plaw (closeSet d N a)
      ≤ (Γ N).trace⁻¹ * ((ENNReal.ofReal δ)⁻¹ * (N * (Γ N).trace * B * E)) := by gcongr
    _ = ((Γ N).trace⁻¹ * (Γ N).trace) * (N * B * (ENNReal.ofReal δ)⁻¹ * E) := by ring
    _ = _ := by rw [ht, one_mul, ENNReal.div_eq_inv_mul, mul_comm (ENNReal.ofReal δ)⁻¹]

/-! ### The identity with infinite energies -/

section inf

variable {f : X d → ℝ} {ρ : Measure (X d)}

/-- The square of the logarithmic derivative of `f`. -/
noncomputable def logSq (f : X d → ℝ) (c : Fin d) (x : X d) : ℝ := ((trFlow d (coord c)).deriv f x / f x) ^ 2

lemma measurable_logSq (hf : Measurable f) (c : Fin d) : Measurable (logSq f c) :=
  ((Flow.measurable_deriv _).div hf).pow_const 2

/-- The kinetic energy of one sector is controlled by its Fisher information and by `∫ ρ_n |∇ log √ρ|²`. -/
lemma sector_le (hf : SqrtDens f ρ) {Γ : GC d q s} (hd : Γ.dens = ρ) {n : ℕ} (hv : ConfReg (Γ n).amp)
    {u : (Fin n → Pt d q) → ℝ} (hu : ConfReg u) {α : ℝ} (hα0 : α ≠ 0) (hα : ∀ z, u z = α * ∏ j, f (z j).1) :
    (Γ.ampS n).kinetic ≤ 2 * fisher (Γ n).amp u + 2 * ∑ c, ∫⁻ x, ENNReal.ofReal (logSq f c x) ∂(Γ n).dens := by
  have hw := (Γ n).amp_wave
  have e0 : (Γ.ampS n).kinetic = ∑ i, ∑ c, (partFlow d q (Fin n) i (coord c)).energy (Γ n).amp := hw.kinetic
  have hdn : (Γ n).dens = hw.comp.dens := (Comp.dens_of_law (Γ n).amp_law).symm
  -- the last term as an integral over the configurations
  have e1 : ∀ c, ∫⁻ x, ENNReal.ofReal (logSq f c x) ∂(Γ n).dens
      = ∑ i, ∫⁻ z, ENNReal.ofReal ((Γ n).amp z ^ 2) * ENNReal.ofReal (logSq f c (z i).1) ∂(confMeas d q (Fin n)) := by
    intro c
    have hm : Measurable fun x => ENNReal.ofReal (logSq f c x) := (measurable_logSq hf.meas c).ennreal_ofReal
    rw [hdn]
    unfold Comp.dens
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmi : Measurable fun z : Fin n → Pt d q => (z i).1 := by fun_prop
    have hmw : Measurable fun z => ENNReal.ofReal ((Γ n).amp z ^ 2) := by have := hw.meas; fun_prop
    rw [lintegral_map hm hmi, hw.law]
    exact lintegral_withDensity_eq_lintegral_mul _ hmw (hm.comp hmi)
  have hT : MeasurableSet {x : X d | f x = 0} := hf.meas (measurableSet_singleton 0)
  have hT0 : Γ.dens {x : X d | f x = 0} = 0 := by
    rw [hd, hf.dens, withDensity_apply _ hT, setLIntegral_congr_fun hT (g := fun _ => 0)]
    · simp
    · intro x hx
      have : f x = 0 := hx
      simp [this]
  have hT1 : (Γ n).dens {x : X d | f x = 0} = 0 :=
    le_antisymm (le_trans (Measure.le_iff'.1 (Measure.le_sum (fun n => (Γ n).dens) n) _) hT0.le) zero_le
  have A5 := (Γ n).amp_zero hT hT1
  -- one derivative
  have key : ∀ i c, (partFlow d q (Fin n) i (coord c)).energy (Γ n).amp
      ≤ 2 * (∫⁻ z, fisherI (Γ n).amp u i c z ∂(confMeas d q (Fin n)))
        + 2 * ∫⁻ z, ENNReal.ofReal ((Γ n).amp z ^ 2) * ENNReal.ofReal (logSq f c (z i).1) ∂(confMeas d q (Fin n)) := by
    intro i c
    have mF := measurable_fisherI hw.meas (hu i c).meas i c
    rw [← (hv i c).lintegral_deriv, ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
      ← lintegral_add_left (mF.const_mul 2)]
    -- the derivative of `u`
    have A3 : ∀ᵐ z ∂(confMeas d q (Fin n)), pd i c u z * f (z i).1 = u z * (trFlow d (coord c)).deriv f (z i).1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
      have hmp := measurePreserving_insC (d := d) (q := q) i
      have hS : MeasurableSet {z : Fin (m + 1) → Pt d q | pd i c u z * f (z i).1
          = u z * (trFlow d (coord c)).deriv f (z i).1} := by
        have hmi : Measurable fun z : Fin (m + 1) → Pt d q => (z i).1 := by fun_prop
        exact measurableSet_eq_fun ((Flow.measurable_deriv _).mul (hf.meas.comp hmi))
          ((hu i c).meas.mul ((Flow.measurable_deriv _).comp hmi))
      rw [← hmp.map_eq]
      refine (ae_map_iff hmp.measurable.aemeasurable hS).2 ?_
      filter_upwards [deriv_refW i c hu hα hf.reg] with z hz
      have e3 : u (insC i z) = α * (∏ k, f (z.1.1 k).1) * f z.2 := by
        rw [hα, Fin.prod_univ_succAbove _ i]
        unfold insC
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        ring
      have e4 : ((insC i z) i).1 = z.2 := by unfold insC; simp
      rw [hz, e3, e4]; ring
    refine lintegral_mono_ae ?_
    filter_upwards [A3, A5, (hv i c).deriv_eq_zero] with z a3 a5 a6
    set v := (Γ n).amp z
    show ‖pd i c (Γ n).amp z‖ₑ ^ 2 ≤ 2 * fisherI (Γ n).amp u i c z + 2 * (ENNReal.ofReal (v ^ 2) * ENNReal.ofReal (logSq f c (z i).1))
    set v' := pd i c (Γ n).amp z
    by_cases h0 : ∃ j, f (z j).1 = 0
    · have h1 : v' = 0 := a6 (a5 h0)
      rw [h1]; simp
    · push Not at h0
      have hfi := h0 i
      have hu0 : u z ≠ 0 := by rw [hα]; exact mul_ne_zero hα0 (Finset.prod_ne_zero_iff.2 fun j _ => h0 j)
      unfold fisherI logSq
      set D := (trFlow d (coord c)).deriv f (z i).1
      have h2 : pd i c u z = u z * D / f (z i).1 := by field_simp; linarith
      rw [h2, Flow.enorm_real_sq, ← ENNReal.ofReal_mul (sq_nonneg _), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e5 : (u z * v' - v * (u z * D / f (z i).1)) ^ 2 / u z ^ 2 = (v' - v * (D / f (z i).1)) ^ 2 := by
        field_simp
      show v' ^ 2 ≤ 2 * ((u z * v' - v * (u z * D / f (z i).1)) ^ 2 / u z ^ 2) + 2 * (v ^ 2 * (D / f (z i).1) ^ 2)
      rw [e5]
      nlinarith [sq_nonneg (v' - 2 * (v * (D / f (z i).1)))]
  rw [e0]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => key i c).trans (le_of_eq ?_)
  simp_rw [e1]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

/-- `eq:str_identity` in full generality: for every `P` with the density `ρ` such that `√P_n ∈ H¹` for all `n`,
`∑ ∫ |∇√P_n|² = ∫ |∇√ρ|² + ¼ I(P | G_ρ)`, where both sides can be infinite. -/
theorem str_identity_full {G : GC d q .boson} (hG : G.IsCoherent f ρ) (hf : SqrtDens f ρ) {Γ : GC d q s}
    (hd : Γ.dens = ρ) (hv : ∀ n, ConfReg (Γ n).amp) : Γ.ampS.kinetic = weiz f + Γ.fisher G := by
  by_cases hk : Γ.ampS.kinetic = ∞
  swap
  · exact hG.identity hf hd hk
  have h1 : Γ.ampS.kinetic ≤ 2 * Γ.fisher G + 2 * ∑ c, ∫⁻ x, ENNReal.ofReal (logSq f c x) ∂ρ := by
    have h2 : ∑' n, ∑ c, ∫⁻ x, ENNReal.ofReal (logSq f c x) ∂(Γ n).dens = ∑ c, ∫⁻ x, ENNReal.ofReal (logSq f c x) ∂ρ := by
      rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hd]; unfold GC.dens; rw [lintegral_sum_measure]
    rw [← h2]
    unfold GC.fisher GC.kinetic
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
    exact tsum_le_tsum fun n => sector_le hf hd (hv n) (hG.amp_reg hf n) (hG.pos n).ne' (hG.amp n)
  have h3 : ∑ c, ∫⁻ x, ENNReal.ofReal (logSq f c x) ∂ρ ≠ ∞ := by
    refine ne_top_of_le_ne_top hf.weiz_ne_top ?_
    unfold weiz
    refine Finset.sum_le_sum fun c _ => ?_
    have hm := (measurable_logSq hf.meas c).ennreal_ofReal
    rw [← (hf.reg c).lintegral_deriv, hf.dens,
      lintegral_withDensity_eq_lintegral_mul _ (by have := hf.meas; fun_prop) hm]
    refine lintegral_mono fun x => ?_
    show ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (logSq f c x) ≤ ‖(trFlow d (coord c)).deriv f x‖ₑ ^ 2
    rw [← ENNReal.ofReal_mul (sq_nonneg _), Flow.enorm_real_sq]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold logSq
    by_cases h0 : f x = 0
    · rw [h0]; simp; positivity
    · refine le_of_eq ?_; field_simp
  have h4 : Γ.fisher G = ∞ := by
    by_contra h5
    rw [hk] at h1
    exact (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) h5, ENNReal.mul_ne_top (by simp) h3⟩) (top_le_iff.1 h1)
  rw [hk, h4, add_top]

end inf

end GCOT
