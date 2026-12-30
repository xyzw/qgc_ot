import GCOT.CanLocalNorm

/-!
# Integration over a localization center

A branch may depend measurably on a center even when its state label already
contains auxiliary variables. Both the expectations and the kinetic energy
are integrals over the center, with the other labels fixed.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option maxHeartbeats 900000

namespace GCOT.CanLocal

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    {A : Type} [MeasurableSpace A] (ν : Measure A) [SFinite ν]
    {v : A → P × (ι → Pt d q) → ℂ}

def packed (v : A → P × (ι → Pt d q) → ℂ) (z : (A × P) × (ι → Pt d q)) :=
  v z.1.1 (z.1.2, z.2)

omit [Fintype ι] [DecidableEq ι] in
lemma measurable_packed (hv : Measurable (Function.uncurry v)) : Measurable (packed v) :=
  hv.comp MeasurableEquiv.prodAssoc.measurable

omit [DecidableEq ι] [SFinite ν] in
lemma packed_expect (hv : Measurable (Function.uncurry v))
    {O : (ι → Pt d q) → ℝ≥0∞} (hO : Measurable O) :
    expect (ν.prod μ) (packed v) O = ∫⁻ a, expect μ (v a) O ∂ν := by
  have hm : Measurable fun z : A × P × (ι → Pt d q) => O z.2.2 * ‖v z.1 z.2‖ₑ ^ 2 :=
    (hO.comp (measurable_snd.comp measurable_snd)).mul (hv.eNorm.pow_const 2)
  unfold expect
  have he := (measurePreserving_prodAssoc ν μ (confMeas d q ι)).lintegral_comp hm
  rw [lintegral_prod _ hm.aemeasurable] at he
  exact he

lemma packed_energy (hv : Measurable (Function.uncurry v)) (i : ι) (c : Fin d) :
    ((partFlow d q ι i (coord c)).prodRight (ν.prod μ)).energy (packed v) =
      ∫⁻ a, ((partFlow d q ι i (coord c)).prodRight μ).energy (v a) ∂ν := by
  let τ := (partFlow d q ι i (coord c)).prodRight μ
  let τ' := (partFlow d q ι i (coord c)).prodRight (ν.prod μ)
  have h := (τ.prodRight ν).energy_comp τ' (measurePreserving_prodAssoc ν μ (confMeas d q ι))
    (fun _ _ => rfl) hv
  exact h.trans (Flow.lintegral_energy_slice (τ := τ) ν hv).symm

lemma packed_kin (hv : Measurable (Function.uncurry v)) :
    kin (ν.prod μ) (packed v) = ∫⁻ a, kin μ (v a) ∂ν := by
  have hm : ∀ i (c : Fin d), Measurable fun a =>
      ((partFlow d q ι i (coord c)).prodRight μ).energy (v a) := by
    intro i c
    let τ := (partFlow d q ι i (coord c)).prodRight μ
    refine Measurable.iSup fun k => ?_
    have hq : Measurable fun z : A × P × (ι → Pt d q) =>
        ‖v z.1 (τ.act (step k) z.2) - v z.1 z.2‖ₑ ^ 2 :=
      ((hv.comp (measurable_fst.prodMk ((τ.mp _).measurable.comp measurable_snd))).sub hv).eNorm.pow_const 2
    exact hq.lintegral_prod_right'.const_mul _
  unfold kin kinOne
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun c _ => hm i c]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ fun c _ => hm i c]
  exact Finset.sum_congr rfl fun c _ => packed_energy μ ν hv i c

variable {Φ : X d → X d → ℝ} {b : ℝ≥0∞} {r : ℝ} {g : P × (ι → Pt d q) → ℂ}

noncomputable def mask (Φ : X d → X d → ℝ) (i : ι) (g : P × (ι → Pt d q) → ℂ)
    (a : X d) (z : P × (ι → Pt d q)) := Φ (z.2 i).1 a • g z

omit [Fintype ι] [DecidableEq ι] in
lemma meas_mask (h : LocFam (fun _ => r) b Φ) (i : ι) (hg : Measurable g) :
    Measurable (Function.uncurry (mask Φ i g)) := by
  have hm : Measurable fun z : X d × P × (ι → Pt d q) => Φ (z.2.2 i).1 z.1 :=
    h.bl.continuous.measurable.comp
      ((measurable_fst.comp ((measurable_pi_apply i).comp
        (measurable_snd.comp measurable_snd))).prodMk measurable_fst)
  exact hm.smul (hg.comp measurable_snd)

omit [DecidableEq ι] in
lemma mask_expect (h : LocFam (fun _ => r) b Φ) (i : ι) (hg : Measurable g)
    {O : (ι → Pt d q) → ℝ≥0∞} (hO : Measurable O) :
    ∫⁻ a, expect μ (mask Φ i g a) O = expect μ g O := by
  have hm : Measurable fun z : X d × P × (ι → Pt d q) => O z.2.2 * ‖mask Φ i g z.1 z.2‖ₑ ^ 2 :=
    (hO.comp (measurable_snd.comp measurable_snd)).mul ((meas_mask h i hg).eNorm.pow_const 2)
  unfold expect
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hma : Measurable (Φ (z.2 i).1) :=
    h.bl.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  simp_rw [mask, eNorm_smul, mul_pow]
  rw [lintegral_const_mul _ ((hma.eNorm.pow_const 2).mul_const _),
    lintegral_mul_const _ (hma.eNorm.pow_const 2), norm_center h, one_mul]

end GCOT.CanLocal
