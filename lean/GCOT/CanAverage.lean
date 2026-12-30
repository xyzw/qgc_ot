import GCOT.CanRate

/-! # Removing the auxiliary fermionic localization of the incoming particle -/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
set_option maxHeartbeats 1200000

namespace GCOT.CanEx
variable {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {C : Comp d q s N}

variable {r R p : ℝ} {χ : X d → ℝ} {Φ : X d → X d → ℝ} {b B : ℝ≥0∞}

lemma mean_grad (C : Comp d q s N) (hχ : BL χ) (hΦ : LocFam (fun _ => r) b Φ) :
    ∫⁻ z, ∫⁻ x, gradSq (fun x => Φ x z * χ x) x ∂C.dens ≤
      (∫⁻ x, gradSq χ x ∂C.dens) + b * ENNReal.ofReal (1 / r ^ 2) * (∫⁻ x, wt χ x ∂C.dens) := by
  let v := fun z x => Φ x z * χ x
  have hc : Continuous fun p : X d × X d => v p.1 p.2 :=
    (hΦ.bl.continuous.comp continuous_swap).mul (hχ.continuous.comp continuous_snd)
  have hm : Measurable fun p : X d × X d => gradSq (v p.1) p.2 := by
    unfold gradSq
    refine Finset.measurable_fun_sum _ fun c _ => ?_
    have h4 := measurable_lineDeriv (𝕜 := ℝ) (v := ((0, coord c) : X d × X d)) hc
    have e : (fun p : X d × X d => lineDeriv ℝ (v p.1) p.2 (coord c))
        = (lineDeriv ℝ (fun p : X d × X d => v p.1 p.2) · (0, coord c)) := by
      ext1 p; simp [lineDeriv]
    rw [← e] at h4
    exact h4.eNorm.pow_const 2
  have hG : BL fun x : Fin 1 → X d => χ (x 0) := hχ.comp (LipschitzWith.eval _)
  have h2 := hΦ.loc_grad hG 0
  have h3 := ((measurePreserving_funUnique (volume : Measure (X d)) (Fin 1)).symm
      (MeasurableEquiv.funUnique (Fin 1) (X d))).quasiMeasurePreserving.ae h2
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul _ (meas_wt hχ),
    ← lintegral_add_left (measurable_gradSq hχ.continuous)]
  refine lintegral_mono_ae ?_
  filter_upwards [C.dens_ac.ae_le h3] with x hx
  have e : (MeasurableEquiv.funUnique (Fin 1) (X d)).symm x = fun _ => x := rfl
  rw [e, gradSqP_one] at hx
  have he (z) : gradSqP (fun y : Fin 1 → X d => Φ (y 0) z * χ (y 0)) (fun _ => x) =
      gradSq (fun y => Φ y z * χ y) x := gradSqP_one (f := fun y => Φ y z * χ y) (i := 0) _
  simp_rw [he] at hx
  rw [mul_assoc, wt, ← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_eq_div]
  exact hx

lemma average (hw : Measurable w) (hχ : BL χ) (hΦ : LocFam (fun _ => r) b Φ)
    (h : ∀ z, Bound C ħ w B (fun x => Φ x z * χ x)) :
    Bound C ħ w (B + b * ENNReal.ofReal (ħ ^ 2 / r ^ 2)) χ := by
  let v := fun z x => Φ x z * χ x
  have hc : Continuous fun p : X d × X d => v p.1 p.2 :=
    (hΦ.bl.continuous.comp continuous_swap).mul (hχ.continuous.comp continuous_snd)
  have hvm : Measurable fun p : X d × X d => wt (v p.1) p.2 := (hc.measurable.pow_const 2).ennreal_ofReal
  have havg : ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] (p : Y → X d) (_ : Measurable p)
      (H : Y → ℝ≥0∞), Measurable H →
      ∫⁻ z, ∫⁻ y, wt (v z) (p y) * H y ∂ν = ∫⁻ y, wt χ (p y) * H y ∂ν := by
    intro Y _ ν _ p hp H hH
    have hm : Measurable fun a : X d × Y => wt (v a.1) (p a.2) * H a.2 :=
      (hvm.comp (measurable_fst.prodMk (hp.comp measurable_snd))).mul (hH.comp measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun y => ?_
    have hx : Measurable fun z => ENNReal.ofReal (Φ (p y) z ^ 2) :=
      ((hΦ.bl.continuous.measurable.comp (measurable_const.prodMk measurable_id)).pow_const 2).ennreal_ofReal
    have h0 (z) : wt (v z) (p y) * H y = ENNReal.ofReal (Φ (p y) z ^ 2) * (wt χ (p y) * H y) := by
      unfold wt v
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    simp_rw [h0]
    rw [lintegral_mul_const _ hx, hΦ.norm, one_mul]
  have ht : Measurable fun z => ∫⁻ x, wt (v z) x * (GC.single N C).theta x :=
    (hvm.mul ((GC.single N C).measurable_theta.comp measurable_snd)).lintegral_prod_right'
  have hρ : Measurable fun z => ∫⁻ x, wt (v z) x ∂C.dens := hvm.lintegral_prod_right'
  have hρ' : ∫⁻ z, ∫⁻ x, wt (v z) x ∂C.dens = ∫⁻ x, wt χ x ∂C.dens := by
    simpa using havg C.dens id measurable_id (fun _ => 1) measurable_const
  have : IsFiniteMeasure C.pair := ⟨by
    rw [Comp.pair_univ]
    exact (ENNReal.mul_ne_top (by finiteness) C.trace_ne_top).lt_top⟩
  have hp := havg C.pair Prod.fst measurable_fst (fun p => w (p.1 - p.2))
    (hw.comp (measurable_fst.sub measurable_snd))
  have ht' := havg (volume : Measure (X d)) id measurable_id _ (GC.single N C).measurable_theta
  have h0 : ∀ z, ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, wt (v z) x * (GC.single N C).theta x) +
      (∫⁻ p, wt (v z) p.1 * w (p.1 - p.2) ∂C.pair) ≤
      B * (∫⁻ x, wt (v z) x ∂C.dens) + ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, gradSq (v z) x ∂C.dens) := h
  have hz := lintegral_mono (μ := (volume : Measure (X d))) h0
  simp only [id_eq] at ht'
  rw [lintegral_add_left (ht.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ht', hp,
    lintegral_add_left (hρ.const_mul _), lintegral_const_mul _ hρ, hρ',
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hz
  have he : ENNReal.ofReal (ħ ^ 2 / r ^ 2) =
      ENNReal.ofReal (ħ ^ 2) * ENNReal.ofReal (1 / r ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  unfold Bound
  rw [he]
  exact hz.trans ((add_le_add le_rfl (mul_le_mul_right (mean_grad C hχ hΦ) _)).trans (le_of_eq (by ring)))

lemma optimize (C : Comp d q s N) (hχ : BL χ)
    (h : ∀ f : X d → ℝ, DirBall f → Bound C ħ w
      (B + 4 * (∫⁻ v, gradSq f v) * ENNReal.ofReal (ħ ^ 2 / r ^ 2)) χ) :
    Bound C ħ w (B + 4 * lam1 d * ENNReal.ofReal (ħ ^ 2 / r ^ 2)) χ := by
  let M := ∫⁻ x, wt χ x ∂C.dens
  have hM : M ≠ ∞ := by
    obtain ⟨K,hK⟩ := hχ.2
    have h1 : M ≤ (∫⁻ _ : X d, ENNReal.ofReal (K ^ 2) ∂C.dens) := by
      refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK x) _
    rw [lintegral_const, Comp.dens_univ] at h1
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by finiteness) C.trace_ne_top)) h1
  have he : 4 * lam1 d * ENNReal.ofReal (ħ ^ 2 / r ^ 2) * M =
      ⨅ f : {f : X d → ℝ // DirBall f}, 4 * (∫⁻ v, gradSq f.1 v) * ENNReal.ofReal (ħ ^ 2 / r ^ 2) * M := by
    simp_rw [mul_assoc]
    let c := ENNReal.ofReal (ħ ^ 2 / r ^ 2) * M
    have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
    unfold lam1
    rw [← ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
    congr 1
    rcases eq_or_ne c 0 with h0 | h0
    · unfold c at h0
      simp [h0]
    · exact ENNReal.iInf_mul_of_ne h0 hc
  unfold Bound
  rw [add_mul, he, ENNReal.add_iInf, ENNReal.iInf_add]
  refine le_iInf fun f => ?_
  rw [← add_mul]
  exact h _ f.2

end GCOT.CanEx
