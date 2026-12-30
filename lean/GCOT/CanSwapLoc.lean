import GCOT.CanSwapTrial

/-!
# Localization on opposite sides of a canonical swap

The same localization estimate applies to either incoming particle. Apply it
twice, using independent centers, then optimize the normalized bump.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option maxHeartbeats 800000

namespace GCOT
namespace CanSwap

variable {d q N : ℕ} {s : Stat} {C : Comp d q s N} {ħ : ℝ} {w : X d → ℝ≥0∞} {r : ℝ}
  {u : Fin N × Fin N → (Fin N ⊕ Fin N → X d) → ℝ}

lemma localize {b B : ℝ≥0∞} {Φ : X d → X d → ℝ} (hΦ : LocFam (fun _ => r) b Φ)
    (hw : Measurable w) (hu : ∀ i, BL (u i)) (mark : Fin N × Fin N → Fin N ⊕ Fin N)
    (h : ∀ z, Bound C.swapLaw ħ w (fun i x => Φ (x (mark i)) z * u i x) B) :
    Bound C.swapLaw ħ w u (B + b * ENNReal.ofReal (ħ ^ 2 / r ^ 2)) := by
  set J := C.swapLaw with hJ
  set v : X d → Fin N × Fin N → (Fin N ⊕ Fin N → X d) → ℝ :=
    fun z i x => Φ (x (mark i)) z * u i x with hv'
  have key : ∀ z, Bound J ħ w (v z) B := h
  unfold Bound at key ⊢
  -- measurability
  have hΦc := hΦ.bl.continuous
  have hum : ∀ i, Measurable fun x => ENNReal.ofReal (u i x ^ 2) := fun i =>
    ((hu i).continuous.measurable.pow_const 2).ennreal_ofReal
  have hvc : ∀ i, Continuous fun p : X d × (Fin N ⊕ Fin N → X d) => v p.1 i p.2 := fun i =>
    (hΦc.comp (f := fun p : X d × (Fin N ⊕ Fin N → X d) => (p.2 (mark i), p.1))
      (by fun_prop)).mul ((hu i).continuous.comp continuous_snd)
  -- averaging a potential term
  have hpot : ∀ i (H : (Fin N ⊕ Fin N → X d) → ℝ≥0∞), Measurable H →
      ∫⁻ z, ∫⁻ x, ENNReal.ofReal (v z i x ^ 2) * H x ∂J
        = ∫⁻ x, ENNReal.ofReal (u i x ^ 2) * H x ∂J := by
    intro i H hH
    have hm : Measurable fun p : X d × (Fin N ⊕ Fin N → X d) =>
        ENNReal.ofReal (v p.1 i p.2 ^ 2) * H p.2 :=
      ((hvc i).measurable.pow_const 2).ennreal_ofReal.mul (hH.comp measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun x => ?_
    have hx : Measurable fun z => ENNReal.ofReal (Φ (x (mark i)) z ^ 2) :=
      ((hΦc.measurable.comp (measurable_const.prodMk measurable_id)).pow_const 2).ennreal_ofReal
    have e : ∀ z, ENNReal.ofReal (v z i x ^ 2) * H x
        = ENNReal.ofReal (Φ (x (mark i)) z ^ 2) * (ENNReal.ofReal (u i x ^ 2) * H x) := by
      intro z
      simp only [hv']
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    simp_rw [e]
    rw [lintegral_mul_const _ hx, hΦ.norm, one_mul]
  have m1 : ∀ i : Fin N × Fin N, Measurable fun x : Fin N ⊕ Fin N → X d => selfP w i.1 (x ∘ Sum.inl) := fun i =>
    (measurable_selfP hw i.1).comp (by fun_prop)
  have mgr : ∀ i, Measurable fun p : X d × (Fin N ⊕ Fin N → X d) => gradSqP (v p.1 i) p.2 := by
    intro i
    unfold gradSqP
    refine Finset.measurable_fun_sum _ fun m _ => Finset.measurable_fun_sum _ fun c _ => ?_
    have h4 := measurable_lineDeriv (𝕜 := ℝ)
      (v := ((0, dirP m c) : X d × (Fin N ⊕ Fin N → X d))) (hvc i)
    have e : (fun p : X d × (Fin N ⊕ Fin N → X d) => lineDeriv ℝ (v p.1 i) p.2 (dirP m c))
        = (lineDeriv ℝ (fun p : X d × (Fin N ⊕ Fin N → X d) => v p.1 i p.2) · (0, dirP m c)) := by
      ext1 p; simp [lineDeriv]
    rw [← e] at h4
    exact h4.eNorm.pow_const 2
  -- averaging the gradient term
  have hgrad : ∀ i, ∫⁻ z, ∫⁻ x, gradSqP (v z i) x ∂J
      ≤ ∫⁻ x, gradSqP (u i) x + b * ENNReal.ofReal (u i x ^ 2 / r ^ 2) ∂J := by
    intro i
    rw [lintegral_lintegral_swap (mgr i).aemeasurable]
    exact lintegral_mono_ae (C.swapLaw_ac.ae_le (hΦ.loc_grad (hu i) (mark i)))
  -- integration over the localization
  have hz := lintegral_mono (μ := (volume : Measure (X d))) key
  have i1 : ∀ i, Measurable fun z => ∫⁻ x, ENNReal.ofReal (v z i x ^ 2)
      * selfP w i.1 (x ∘ Sum.inl) ∂J := fun i => by
    have hm : Measurable fun p : X d × (Fin N ⊕ Fin N → X d) =>
        ENNReal.ofReal (v p.1 i p.2 ^ 2) * selfP w i.1 (p.2 ∘ Sum.inl) :=
      ((hvc i).measurable.pow_const 2).ennreal_ofReal.mul ((m1 i).comp measurable_snd)
    exact hm.lintegral_prod_right'
  have i2 : ∀ i, Measurable fun z => ∫⁻ x, ENNReal.ofReal (v z i x ^ 2) * B ∂J :=
    fun i => (((hvc i).measurable.pow_const 2).ennreal_ofReal.mul_const B).lintegral_prod_right'
  have i3 : ∀ i, Measurable fun z => ∫⁻ x, gradSqP (v z i) x ∂J := fun i =>
    (mgr i).lintegral_prod_right'
  rw [lintegral_finsetSum _ fun i _ => i1 i,
    lintegral_add_left (Finset.measurable_fun_sum _ fun i _ => i2 i),
    lintegral_finsetSum _ fun i _ => i2 i, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun i _ => i3 i] at hz
  simp_rw [hpot _ _ (m1 _), hpot _ (fun _ => B) measurable_const] at hz
  refine hz.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (add_le_add le_rfl (mul_le_mul_right (hgrad i) _)).trans (le_of_eq ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left ((hum i).mul_const B), ← lintegral_add_left ((hum i).mul_const _)]
  refine lintegral_congr fun x => ?_
  have e : ENNReal.ofReal (ħ ^ 2) * ENNReal.ofReal (u i x ^ 2 / r ^ 2) =
      ENNReal.ofReal (u i x ^ 2) * ENNReal.ofReal (ħ ^ 2 / r ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; ring
  rw [mul_add, mul_left_comm (ENNReal.ofReal (ħ ^ 2)) b, e]; ring

lemma fermion_family {C : Comp d q .fermion N} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (h : C.IsCanonical ħ w) (hu : ∀ i, BL (u i))
    (he : SwapEquivar u) (hv : SwapSep r u) {b : ℝ≥0∞} {Φ : X d → X d → ℝ}
    (hΦ : LocFam (fun _ => r) b Φ) :
    Bound C.swapLaw ħ w u (2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r +
      2 * b * ENNReal.ofReal (ħ ^ 2 / r ^ 2)) := by
  rw [mul_assoc 2 b, two_mul (b * _), ← add_assoc]
  refine localize hΦ hw hu (fun i => Sum.inl i.1) ?_
  intro z
  have hvb : ∀ i : Fin N × Fin N, BL fun x => Φ (x (Sum.inl i.1)) z * u i x := fun i =>
    ((hΦ.bl_left z).comp (LipschitzWith.eval _)).mul (hu i)
  refine localize hΦ hw hvb (fun i => Sum.inr i.2) ?_
  intro z'
  apply fermion_excl hw hwe h
    (U := fun x => Φ x z ≠ 0) (V := fun x => Φ x z' ≠ 0)
  · exact fun i => ((hΦ.bl_left z').comp (LipschitzWith.eval _)).mul (hvb i)
  · intro π σ i x
    simp only [he π σ i x, Function.comp_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr, Sum.map_inl]
  · intro i x hx
    exact hv i x (right_ne_zero_of_mul (right_ne_zero_of_mul hx))
  · intro i x hx
    have hx' := right_ne_zero_of_mul hx
    exact ⟨left_ne_zero_of_mul hx', fun k hk hφ =>
      not_lt.mpr ((hv i x (right_ne_zero_of_mul hx')).1 k hk)
        (hΦ.excl _ _ z (left_ne_zero_of_mul hx') hφ)⟩
  · intro i x hx
    have hx' := right_ne_zero_of_mul (right_ne_zero_of_mul hx)
    exact ⟨left_ne_zero_of_mul hx, fun k hk hφ =>
      not_lt.mpr ((hv i x hx').2 k hk)
        (hΦ.excl _ _ z' (left_ne_zero_of_mul hx) hφ)⟩

end CanSwap
end GCOT


