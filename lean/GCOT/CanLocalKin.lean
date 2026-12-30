import GCOT.CanLocalSlice

/-!
# Kinetic cost of a continuous localization on a single particle

Differentiate each fixed-center product along a coordinate and then integrate
the center. The normalization cancels both real and imaginary cross terms.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option maxHeartbeats 1100000

namespace GCOT.CanLocal

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    {Φ : X d → X d → ℝ} {b : ℝ≥0∞} {r : ℝ} {g : P × (ι → Pt d q) → ℂ}

lemma ae_mark {p : X d → Prop} (i : ι) (hp : ∀ᵐ x, p x) :
    ∀ᵐ z ∂(μ.prod (confMeas d q ι)), p (z.2 i).1 := by
  have hq : QuasiMeasurePreserving (fun x : ι → X d => x i) volume volume :=
    Measure.quasiMeasurePreserving_eval (fun _ : ι => (volume : Measure (X d))) i
  exact ae_pos μ (hq.ae hp)

omit [Fintype ι] in
lemma line_mask (i k : ι) (c : Fin d) (x : ι → X d) (a : X d) :
    lineDeriv ℝ (fun y : ι → X d => Φ (y i) a) x (dirP k c) =
      if k = i then D Φ c (x i) a else 0 := by
  by_cases h : k = i
  · subst k
    simp [D, lineDeriv, dirP]
  · simp [lineDeriv, dirP, h, Ne.symm h]

lemma mask_direction (h : LocFam (fun _ => r) b Φ) (i k : ι) (c : Fin d)
    (hg : ((partFlow d q ι k (coord c)).prodRight μ).Reg g) :
    ((partFlow d q ι k (coord c)).prodRight ((volume : Measure (X d)).prod μ)).energy
        (packed (mask Φ i g)) =
      ((partFlow d q ι k (coord c)).prodRight μ).energy g +
        ∫⁻ z, ‖g z‖ₑ ^ 2 * (if k = i then ∫⁻ a, ‖D Φ c (z.2 i).1 a‖ₑ ^ 2 else 0)
          ∂(μ.prod (confMeas d q ι)) := by
  set τ := (partFlow d q ι k (coord c)).prodRight μ with hτ
  let v := mask Φ i g
  let H : X d → P × (ι → Pt d q) → ℝ≥0∞ := fun a z =>
    ‖(if k = i then D Φ c (z.2 i).1 a else 0) • g z + Φ (z.2 i).1 a • τ.deriv g z‖ₑ ^ 2
  have hm : Measurable (Function.uncurry H) := by
    have mp : Measurable fun z : X d × P × (ι → Pt d q) => ((z.2.2 i).1, z.1) := by fun_prop
    have mD : Measurable fun z : X d × P × (ι → Pt d q) =>
        if k = i then D Φ c (z.2.2 i).1 z.1 else 0 := by
      split_ifs
      · exact (meas_D h c).comp mp
      · exact measurable_zero
    exact ((mD.smul (hg.meas.comp measurable_snd)).add
      ((h.bl.continuous.measurable.comp mp).smul
        ((Flow.measurable_deriv (τ := τ) g).comp measurable_snd))).eNorm.pow_const 2
  have he : ∀ a, τ.energy (v a) = ∫⁻ z, H a z ∂(μ.prod (confMeas d q ι)) := by
    intro a
    have hu : BL (fun y : ι → X d => Φ (y i) a) :=
      (h.bl_left a).comp (LipschitzWith.eval i)
    have hv : τ.Reg (v a) := hu.reg μ k c hg
    rw [← hv.lintegral_deriv]
    refine lintegral_congr_ae ?_
    filter_upwards [hg.deriv_smul (G := fun z => Φ (z.2 i).1 a) hv,
      hu.hasDerivAt (q := q) μ k c] with z hz hd
    have hd' := hz _ hd
    rw [line_mask] at hd'
    exact congrArg (fun t : ℂ => ‖t‖ₑ ^ 2) hd'
  rw [packed_energy μ volume (meas_mask h i hg.meas)]
  change (∫⁻ a, τ.energy (v a)) = _
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable, ← hg.lintegral_deriv,
    ← lintegral_add_left ((Flow.measurable_deriv (τ := τ) g).eNorm.pow_const 2)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mark (q := q) μ i h.ae_diff] with z hz
  by_cases hki : k = i
  · simp only [H, ite_eq_left hki]
    exact local_complex h (hz c) (τ.deriv g z) (g z)
  · have ma : Measurable (Φ (z.2 i).1) :=
      h.bl.continuous.measurable.comp (measurable_const.prodMk measurable_id)
    simp only [H, ite_eq_right hki, zero_smul, zero_add, mul_zero, add_zero, eNorm_smul, mul_pow]
    rw [lintegral_mul_const _ (ma.eNorm.pow_const 2), norm_center h, one_mul]

lemma mask_one (h : LocFam (fun _ => r) b Φ) (i k : ι) (hg : Measurable g)
    (hfin : mass μ g ≠ ∞) :
    kinOne ((volume : Measure (X d)).prod μ) k (packed (mask Φ i g)) ≤
      kinOne μ k g + if k = i then b * ENNReal.ofReal (1 / r ^ 2) * mass μ g else 0 := by
  by_cases hk : kinOne μ k g = ∞
  · simp [hk]
  have hdir := fun c => mask_direction μ h i k c (kinOne_reg μ hg hfin k hk c)
  unfold kinOne
  simp_rw [hdir, Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  by_cases hki : k = i
  · simp only [ite_eq_left hki]
    have hm : ∀ c : Fin d, Measurable fun z : P × (ι → Pt d q) =>
        ‖g z‖ₑ ^ 2 * ∫⁻ a, ‖D Φ c (z.2 i).1 a‖ₑ ^ 2 := by
      intro c
      exact (hg.eNorm.pow_const 2).mul
        (((meas_D h c).eNorm.pow_const 2).lintegral_prod_right'.comp
          (measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)))
    rw [← lintegral_finsetSum _ fun c _ => hm c, mass,
      ← lintegral_const_mul _ (hg.eNorm.pow_const 2)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mark (q := q) μ i h.grad] with z hz
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_left hz _
  · simp [hki]

lemma mask_kin (h : LocFam (fun _ => r) b Φ) (i : ι) (hg : Measurable g)
    (hfin : mass μ g ≠ ∞) :
    kin ((volume : Measure (X d)).prod μ) (packed (mask Φ i g)) ≤
      kin μ g + b * ENNReal.ofReal (1 / r ^ 2) * mass μ g := by
  unfold kin
  refine (Finset.sum_le_sum fun k _ => mask_one μ h i k hg hfin).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  simp

end GCOT.CanLocal

