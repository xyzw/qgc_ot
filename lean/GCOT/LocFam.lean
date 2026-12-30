import GCOT.Transfer
import GCOT.Normalized

/-!
# One-particle transfer for fermions: localization of the marked particle

We multiply the amplitude of the transfer by a function `Φ(xᵢ, z)` which localizes the marked
particle in a region containing no particle of the second system, and integrate over `z`. This is
the last part of the proof of `thm:transfer_fermions`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- A continuous family `Φ(·, z)` of localization functions at the scale `ℓ`, with the localization
error `b / ℓ²`. -/
structure LocFam {d : ℕ} (ℓ : X d → ℝ) (b : ℝ≥0∞) (Φ : X d → X d → ℝ) : Prop where
  bl : BL fun p : X d × X d => Φ p.1 p.2
  supp : ∀ x₀, ∃ R, ∀ x z, dist x x₀ ≤ 1 → Φ x z ≠ 0 → dist z x₀ ≤ R
  norm : ∀ x, ∫⁻ z, ENNReal.ofReal (Φ x z ^ 2) = 1
  excl : ∀ x y z, Φ x z ≠ 0 → Φ y z ≠ 0 → dist x y < ℓ x
  grad : ∀ᵐ x, ∑ c, ∫⁻ z, ‖lineDeriv ℝ (fun x => Φ x z) x (coord c)‖ₑ ^ 2
    ≤ b * ENNReal.ofReal (1 / ℓ x ^ 2)

lemma enorm_real_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]

namespace LocFam

variable {d : ℕ} {ℓ : X d → ℝ} {b : ℝ≥0∞} {Φ : X d → X d → ℝ}

lemma bl_left (h : LocFam ℓ b Φ) (z : X d) : BL fun x => Φ x z :=
  h.bl.comp (h := fun x => (x, z)) (L := 1) (LipschitzWith.prodMk_right z)

/-- For almost every `x` and `z`, `Φ(·, z)` has a derivative at `x`. -/
lemma ae_diff (h : LocFam ℓ b Φ) : ∀ᵐ x, ∀ c : Fin d, ∀ᵐ z,
    LineDifferentiableAt ℝ (fun x => Φ x z) x (coord c) := by
  refine ae_all_iff.2 fun c => ?_
  obtain ⟨L, hL⟩ := h.bl.1
  have h1 := hL.ae_lineDifferentiableAt (μ := (volume : Measure (X d)).prod volume) (coord c, 0)
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx
  filter_upwards [hx] with z hz
  unfold LineDifferentiableAt at hz ⊢
  simpa using hz

/-- The squared gradient of the localized amplitude, averaged over the localization. -/
lemma loc_grad (h : LocFam ℓ b Φ) {ι : Type} [Fintype ι] [DecidableEq ι] {u : (ι → X d) → ℝ}
    (hu : BL u) (i : ι) :
    ∀ᵐ x : ι → X d, ∫⁻ z, gradSqP (fun x => Φ (x i) z * u x) x
      ≤ gradSqP u x + b * ENNReal.ofReal (u x ^ 2 / ℓ (x i) ^ 2) := by
  have hq : QuasiMeasurePreserving (fun x : ι → X d => x i) volume volume :=
    Measure.quasiMeasurePreserving_eval (fun _ : ι => (volume : Measure (X d))) i
  obtain ⟨Lu, hLu⟩ := hu.1
  obtain ⟨L, hL⟩ := h.bl.1
  obtain ⟨M, hM⟩ := h.bl.2
  have hud : ∀ᵐ x : ι → X d, ∀ (m : ι) (c : Fin d), LineDifferentiableAt ℝ u x (dirP m c) :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun c => hLu.ae_lineDifferentiableAt (μ := volume) _
  have hΦm : ∀ x, Measurable (Φ x) := fun x =>
    h.bl.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  filter_upwards [hud, hq.ae h.ae_diff, hq.ae h.grad] with x h1 h2 h3
  have hone : ∫⁻ z, ‖Φ (x i) z‖ₑ ^ 2 = 1 := by simp_rw [enorm_real_sq]; exact h.norm _
  -- one direction
  have main : ∀ (m : ι) (c : Fin d),
      ∫⁻ z, ‖lineDeriv ℝ (fun x => Φ (x i) z * u x) x (dirP m c)‖ₑ ^ 2
        = ‖lineDeriv ℝ u x (dirP m c)‖ₑ ^ 2 + if m = i then
          ‖u x‖ₑ ^ 2 * ∫⁻ z, ‖lineDeriv ℝ (fun x => Φ x z) (x i) (coord c)‖ₑ ^ 2 else 0 := by
    intro m c
    have d1 : HasDerivAt (fun t : ℝ => u (x + t • dirP m c)) (lineDeriv ℝ u x (dirP m c)) 0 :=
      (h1 m c).hasLineDerivAt
    by_cases hmi : m = i
    · subst hmi
      rw [ite_eq_left rfl]
      have hxt : ∀ t : ℝ, (x + t • dirP m c) m = x m + t • coord c := by
        intro t; simp [dirP]
      -- the normalized family
      set φ : ℝ → X d → ℝ := fun t z => Φ (x m + t • coord c) z with hφ
      set φ' : X d → ℝ := fun z => lineDeriv ℝ (fun x => Φ x z) (x m) (coord c) with hφ'
      have hφ0 : φ 0 = Φ (x m) := by ext1 z; simp [hφ]
      obtain ⟨R, hR⟩ := h.supp (x m)
      set G : X d → ℝ := (Metric.closedBall (x m) R).indicator fun _ => (L : ℝ) with hG
      have hdist : ∀ t : ℝ, |t| ≤ 1 → dist (x m + t • coord c) (x m) ≤ 1 := by
        intro t ht
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul]; simpa using ht
      have hGm : MemLp G 2 volume :=
        memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _
          (Or.inr measure_closedBall_lt_top.ne)
      have hzero : ∀ t : ℝ, |t| ≤ 1 → ∀ z, z ∉ Metric.closedBall (x m) R → φ t z = 0 := by
        intro t ht z hz
        by_contra hcon
        exact hz (Metric.mem_closedBall.2 (hR _ z (hdist t ht) hcon))
      have hL2 : MemLp (φ 0) 2 volume := by
        have : MemLp ((Metric.closedBall (x m) R).indicator fun _ => M) 2 (volume : Measure (X d)) :=
          memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _
            (Or.inr measure_closedBall_lt_top.ne)
        refine this.mono' (hΦm _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ Metric.closedBall (x m) R
        · rw [Set.indicator_of_mem hz]; exact hM (_, z)
        · rw [Set.indicator_of_notMem hz, hzero 0 (by simp) z hz]; simp
      have key := lintegral_sq_normalized (κ := (volume : Measure (X d))) (φ := φ) (φ' := φ')
        (G := G) (fun t => (hΦm _).aemeasurable) hL2 hGm
        (fun t ht => Eventually.of_forall fun z => by
          by_cases hz : z ∈ Metric.closedBall (x m) R
          · rw [hG, Set.indicator_of_mem hz, hφ]
            have := hL.norm_sub_le (x m + t • coord c, z) (x m + (0 : ℝ) • coord c, z)
            refine this.trans (le_of_eq ?_)
            rw [Prod.norm_def]
            simp [norm_smul, mul_comm]
          · rw [hzero t ht z hz, hzero 0 (by simp) z hz]
            simp [hG, hz])
        (by
          filter_upwards [h2 c] with z hz using hz.hasLineDerivAt)
        (fun t _ => by simp only [hφ]; rw [h.norm, h.norm])
        (lineDeriv ℝ u x (dirP m c)) (u x)
      have hone' : ∫⁻ z, ‖φ 0 z‖ₑ ^ 2 = 1 := by rw [hφ0]; exact hone
      rw [hone', mul_one] at key
      rw [← key]
      refine lintegral_congr_ae ?_
      filter_upwards [h2 c] with z hz
      have d2 : HasDerivAt (fun t : ℝ => Φ (x m + t • coord c) z) (φ' z) 0 := hz.hasLineDerivAt
      have d3 : HasLineDerivAt ℝ (fun x => Φ (x m) z * u x)
          (φ' z * u x + Φ (x m) z * lineDeriv ℝ u x (dirP m c)) x (dirP m c) := by
        have := d2.mul d1
        simp only [zero_smul, add_zero] at this
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp only [Pi.mul_apply, hxt]
      rw [d3.lineDeriv, hφ0]
      congr 2; ring
    · rw [ite_eq_right hmi, add_zero]
      have hxt : ∀ t : ℝ, (x + t • dirP m c) i = x i := by
        intro t; simp [dirP, Ne.symm hmi]
      have e : ∀ z, lineDeriv ℝ (fun x => Φ (x i) z * u x) x (dirP m c)
          = Φ (x i) z * lineDeriv ℝ u x (dirP m c) := by
        intro z
        have d3 : HasLineDerivAt ℝ (fun x => Φ (x i) z * u x)
            (Φ (x i) z * lineDeriv ℝ u x (dirP m c)) x (dirP m c) := by
          refine (d1.const_mul (Φ (x i) z)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
          simp only [hxt]
        exact d3.lineDeriv
      simp_rw [e, eNorm_mul, mul_pow]
      rw [lintegral_mul_const _ ((hΦm _).eNorm.pow_const 2), hone, one_mul]
  -- the sum over the directions
  have hmeas : ∀ (m : ι) (c : Fin d), Measurable fun z =>
      ‖lineDeriv ℝ (fun x => Φ (x i) z * u x) x (dirP m c)‖ₑ ^ 2 := by
    intro m c
    have hc : Continuous fun p : (ι → X d) × X d => Φ (p.1 i) p.2 * u p.1 :=
      (h.bl.continuous.comp (f := fun p : (ι → X d) × X d => (p.1 i, p.2)) (by fun_prop)).mul
        (hu.continuous.comp continuous_fst)
    have h4 := (measurable_lineDeriv (𝕜 := ℝ) (v := ((dirP m c, 0) : (ι → X d) × X d)) hc).comp
      (measurable_const.prodMk measurable_id : Measurable fun z : X d => (x, z))
    have e : (fun z => lineDeriv ℝ (fun x => Φ (x i) z * u x) x (dirP m c))
        = (lineDeriv ℝ (fun p : (ι → X d) × X d => Φ (p.1 i) p.2 * u p.1) · (dirP m c, 0))
          ∘ (fun z => (x, z)) := by
      ext1 z
      simp [lineDeriv]
    rw [← e] at h4
    exact h4.eNorm.pow_const 2
  unfold gradSqP
  rw [lintegral_finsetSum _ fun m _ => Finset.measurable_fun_sum _ fun c _ => hmeas m c]
  simp_rw [lintegral_finsetSum _ fun c _ => hmeas _ c, main, Finset.sum_add_distrib]
  gcongr
  rw [Finset.sum_eq_single i (fun m _ hm => by simp [hm]) (by simp)]
  simp only [ite_true]
  rw [← Finset.mul_sum]
  calc _ ≤ ‖u x‖ₑ ^ 2 * (b * ENNReal.ofReal (1 / ℓ (x i) ^ 2)) := by gcongr
    _ = _ := by
        rw [enorm_real_sq, mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 2; ring

end LocFam

/-- **One-particle transfer for fermions** (`thm:transfer_fermions`), for a given family of
localization functions. -/
theorem LocFam.transferBound {d q : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) {ℓ : X d → ℝ}
    {b : ℝ≥0∞} {Φ : X d → X d → ℝ} (hΦ : LocFam ℓ b Φ) : Γ.TransferBound ħ w ℓ b := by
  intro N K u hu he hv
  set J := Γ.jlaw N K with hJ
  set v : X d → Fin N → (Fin N ⊕ Fin K → X d) → ℝ := fun z i x => Φ (x (Sum.inl i)) z * u i x with hv'
  have hev : ∀ i : Fin N ⊕ Fin K, LipschitzWith 1 fun x : Fin N ⊕ Fin K → X d => x i := fun i =>
    LipschitzWith.eval i
  have key : ∀ z, _ := fun z => transfer_fermion_excl hw hwe h N K (u := v z)
    (fun i => ((hΦ.bl_left z).comp (hev (Sum.inl i))).mul (hu i))
    (fun π σ i x => by
      simp only [hv']
      rw [he π σ i x]; rfl)
    (U := fun y => Φ y z ≠ 0)
    (fun i x hx => ⟨left_ne_zero_of_mul hx, fun k hk =>
      right_ne_zero_of_mul hx (hv i x k (hΦ.excl _ _ z (left_ne_zero_of_mul hx) hk))⟩)
  -- measurability
  have hΦc := hΦ.bl.continuous
  have hum : ∀ i, Measurable fun x => ENNReal.ofReal (u i x ^ 2) := fun i =>
    ((hu i).continuous.measurable.pow_const 2).ennreal_ofReal
  have hvc : ∀ i, Continuous fun p : X d × (Fin N ⊕ Fin K → X d) => v p.1 i p.2 := fun i =>
    (hΦc.comp (f := fun p : X d × (Fin N ⊕ Fin K → X d) => (p.2 (Sum.inl i), p.1))
      (by fun_prop)).mul ((hu i).continuous.comp continuous_snd)
  -- averaging a potential term
  have hpot : ∀ i (H : (Fin N ⊕ Fin K → X d) → ℝ≥0∞), Measurable H →
      ∫⁻ z, ∫⁻ x, ENNReal.ofReal (v z i x ^ 2) * H x ∂J
        = ∫⁻ x, ENNReal.ofReal (u i x ^ 2) * H x ∂J := by
    intro i H hH
    have hm : Measurable fun p : X d × (Fin N ⊕ Fin K → X d) =>
        ENNReal.ofReal (v p.1 i p.2 ^ 2) * H p.2 :=
      ((hvc i).measurable.pow_const 2).ennreal_ofReal.mul (hH.comp measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun x => ?_
    have hx : Measurable fun z => ENNReal.ofReal (Φ (x (Sum.inl i)) z ^ 2) :=
      ((hΦc.measurable.comp (measurable_const.prodMk measurable_id)).pow_const 2).ennreal_ofReal
    have e : ∀ z, ENNReal.ofReal (v z i x ^ 2) * H x
        = ENNReal.ofReal (Φ (x (Sum.inl i)) z ^ 2) * (ENNReal.ofReal (u i x ^ 2) * H x) := by
      intro z
      simp only [hv']
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    simp_rw [e]
    rw [lintegral_mul_const _ hx, hΦ.norm, one_mul]
  have m1 : ∀ i, Measurable fun x : Fin N ⊕ Fin K → X d => selfP w i (x ∘ Sum.inl) := fun i =>
    (measurable_selfP hw i).comp (by fun_prop)
  have m2 : ∀ i, Measurable fun x : Fin N ⊕ Fin K → X d => mutP w (x (Sum.inl i)) (x ∘ Sum.inr) :=
    fun i => (measurable_mutP (K := K) hw).comp (f := fun x : Fin N ⊕ Fin K → X d =>
      (x (Sum.inl i), x ∘ Sum.inr)) (by fun_prop)
  have mgr : ∀ i, Measurable fun p : X d × (Fin N ⊕ Fin K → X d) => gradSqP (v p.1 i) p.2 := by
    intro i
    unfold gradSqP
    refine Finset.measurable_fun_sum _ fun m _ => Finset.measurable_fun_sum _ fun c _ => ?_
    have h4 := measurable_lineDeriv (𝕜 := ℝ)
      (v := ((0, dirP m c) : X d × (Fin N ⊕ Fin K → X d))) (hvc i)
    have e : (fun p : X d × (Fin N ⊕ Fin K → X d) => lineDeriv ℝ (v p.1 i) p.2 (dirP m c))
        = (lineDeriv ℝ (fun p : X d × (Fin N ⊕ Fin K → X d) => v p.1 i p.2) · (0, dirP m c)) := by
      ext1 p; simp [lineDeriv]
    rw [← e] at h4
    exact h4.eNorm.pow_const 2
  -- averaging the gradient term
  have hgrad : ∀ i, ∫⁻ z, ∫⁻ x, gradSqP (v z i) x ∂J
      ≤ ∫⁻ x, gradSqP (u i) x + b * ENNReal.ofReal (u i x ^ 2 / ℓ (x (Sum.inl i)) ^ 2) ∂J := by
    intro i
    rw [lintegral_lintegral_swap (mgr i).aemeasurable]
    exact lintegral_mono_ae (Γ.jlaw_ac.ae_le (hΦ.loc_grad (hu i) (Sum.inl i)))
  -- integration over the localization
  have hz := lintegral_mono (μ := (volume : Measure (X d))) key
  have i1 : ∀ i, Measurable fun z => ∫⁻ x, ENNReal.ofReal (v z i x ^ 2)
      * selfP w i (x ∘ Sum.inl) ∂J := fun i => by
    have hm : Measurable fun p : X d × (Fin N ⊕ Fin K → X d) =>
        ENNReal.ofReal (v p.1 i p.2 ^ 2) * selfP w i (p.2 ∘ Sum.inl) :=
      ((hvc i).measurable.pow_const 2).ennreal_ofReal.mul ((m1 i).comp measurable_snd)
    exact hm.lintegral_prod_right'
  have i2 : ∀ i, Measurable fun z => ∫⁻ x, ENNReal.ofReal (v z i x ^ 2)
      * mutP w (x (Sum.inl i)) (x ∘ Sum.inr) ∂J := fun i => by
    have hm : Measurable fun p : X d × (Fin N ⊕ Fin K → X d) =>
        ENNReal.ofReal (v p.1 i p.2 ^ 2) * mutP w (p.2 (Sum.inl i)) (p.2 ∘ Sum.inr) :=
      ((hvc i).measurable.pow_const 2).ennreal_ofReal.mul ((m2 i).comp measurable_snd)
    exact hm.lintegral_prod_right'
  have i3 : ∀ i, Measurable fun z => ∫⁻ x, gradSqP (v z i) x ∂J := fun i =>
    (mgr i).lintegral_prod_right'
  rw [lintegral_finsetSum _ fun i _ => i1 i,
    lintegral_add_left (Finset.measurable_fun_sum _ fun i _ => i2 i),
    lintegral_finsetSum _ fun i _ => i2 i, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun i _ => i3 i] at hz
  simp_rw [hpot _ _ (m1 _), hpot _ _ (m2 _)] at hz
  refine hz.trans ?_
  gcongr with i
  exact hgrad i

end GCOT
