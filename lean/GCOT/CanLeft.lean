import GCOT.ExcFermi
import GCOT.CanSwapGeom

/-!
# Kinetic energy of the unexchanged branch

Only the second group of this branch is retained. Its left kinetic energy
can be subtracted from the full IMS bound. The normalization over the right
configuration is independent of the left one. The error is quadratic in the
size of the variation and hence disappears in the first variation.
-/
open MeasureTheory
open scoped ENNReal NNReal

set_option maxHeartbeats 800000
namespace GCOT.CanRepair

private lemma polar (a b : ℂ) (u v : ℝ) {K : ℝ≥0∞}
    (h : ENNReal.ofReal ((u-v)^2) ≤ K) :
    ENNReal.ofReal (u^2) * ‖a‖ₑ^2 + ENNReal.ofReal (v^2) * ‖b‖ₑ^2 +
      (ENNReal.ofReal (u^2) + ENNReal.ofReal (v^2)) * ‖a-b‖ₑ^2 ≤
    ENNReal.ofReal (v^2) * ‖a‖ₑ^2 + ENNReal.ofReal (u^2) * ‖b‖ₑ^2 +
      (2 * ‖(u:ℂ)*a - (v:ℂ)*b‖ₑ^2 + K * ‖a-b‖ₑ^2) := by
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_left h _)))
  simp only [Flow.enorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_ofNat (n := 2)]
  simp only [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh : 0 ≤ (u-v)^2 * (‖a‖^2 + ‖b‖^2) := by positivity
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hh ⊢
  nlinarith only [hh]

lemma averaged_lower {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {u v : Y → ℝ} {c K : ℝ≥0∞} (hc : c ≠ ∞) (hu : Measurable u) (hv : Measurable v)
    (hu' : ∫⁻ y, ENNReal.ofReal (u y ^ 2) ∂ν = c) (hv' : ∫⁻ y, ENNReal.ofReal (v y ^ 2) ∂ν = c)
    (hd : ∀ y, ENNReal.ofReal ((u y - v y)^2) ≤ K) (a b : ℂ) (hν : ν Set.univ = 1) :
    c * ‖a-b‖ₑ^2 ≤ (∫⁻ y, ‖(u y:ℂ)*a - (v y:ℂ)*b‖ₑ^2 ∂ν) + K * ‖a-b‖ₑ^2 := by
  have m := (hu.pow_const 2).ennreal_ofReal
  have n := (hv.pow_const 2).ennreal_ofReal
  have l : Measurable fun y => ‖(u y : ℂ) * a - (v y : ℂ) * b‖ₑ^2 := (((Complex.measurable_ofReal.comp hu).mul_const a).sub
    ((Complex.measurable_ofReal.comp hv).mul_const b)).eNorm.pow_const 2
  have t := lintegral_mono (μ := ν) fun y => polar a b (u y) (v y) (hd y)
  rw [lintegral_add_left ((m.mul_const _).fun_add (n.mul_const _)),
      lintegral_add_left ((n.mul_const _).fun_add (m.mul_const _)),
      lintegral_add_left (m.mul_const _), lintegral_add_left (n.mul_const _),
      lintegral_add_left (l.const_mul 2), lintegral_const_mul _ l, lintegral_const, hν, mul_one,
      lintegral_mul_const _ (m.fun_add n), lintegral_add_left m,
      lintegral_mul_const _ m, lintegral_mul_const _ n,
      lintegral_mul_const _ n, lintegral_mul_const _ m, hu', hv'] at t
  have hf : c * ‖a‖ₑ^2 + c * ‖b‖ₑ^2 ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hc (by finiteness), ENNReal.mul_ne_top hc (by finiteness)⟩
  have ht := (ENNReal.add_le_add_iff_left hf).1 t
  rw [← two_mul, mul_assoc] at ht
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).1
  rw [mul_add]
  exact ht.trans (add_le_add le_rfl (by rw [two_mul]; exact le_self_add))

variable {d q N : ℕ} {s : Stat} {P : Type} [MeasurableSpace P]
  (ν : Measure P) [SFinite ν] (C : Comp d q s N)
  {V : P × (Fin N → Pt d q) → ℂ}

lemma kin_left (hV : Measurable V) (ht : C.trace = 1)
    {U : (Fin N ⊕ Fin N → X d) → ℝ} (hu : Measurable U) {c K : ℝ≥0∞} (hc : c ≠ ∞)
    (hn : ∀ x, ∫⁻ y, ENNReal.ofReal (U (joinP (x,y)) ^ 2) ∂C.plaw = c)
    (hd : ∀ x y, ENNReal.ofReal ((U x - U y)^2) ≤ K) :
    c * kin ν V ≤
      (∑ i, kinOne (ν.prod C.μ) (Sum.inl i)
        (fun z => (U (pos z.2) : ℂ) * tens V C.ψ z)) + K * kin ν V := by
  unfold kin kinOne
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold Flow.energy
  rw [ENNReal.mul_iSup]
  refine iSup_le fun k => le_trans ?_ (add_le_add (le_iSup _ k) (mul_le_mul_right (le_iSup _ k) _))
  unfold Flow.quot Flow.incr
  rw [mul_left_comm c, mul_left_comm K, ← mul_add]
  refine mul_le_mul_right ?_ _
  set τ := (partFlow d q (Fin N) i (coord j)).prodRight ν
  let A := P × (Fin N → Pt d q)
  let B := C.Ω × (Fin N → Pt d q)
  let u (x : A) (y : B) := U (joinP (pos x.2, pos y.2))
  let a (x : A) := τ.act (step k) x
  have ma : Measurable a := (τ.mp _).measurable
  let H (z : A × B) :=
    ‖(u (a z.1) z.2 : ℂ) * V (a z.1) - (u z.1 z.2 : ℂ) * V z.1‖ₑ^2 * ‖C.ψ z.2‖ₑ^2
  have mH : Measurable H := by
    have mu : Measurable (Function.uncurry u) :=
      hu.comp (measurable_joinP.comp ((measurable_pos.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_pos.comp (measurable_snd.comp measurable_snd))))
    have mu' : Measurable fun z : A × B => u (a z.1) z.2 :=
      mu.comp ((ma.comp measurable_fst).prodMk measurable_snd)
    exact ((((Complex.measurable_ofReal.comp mu').mul (hV.comp (ma.comp measurable_fst))).sub
      ((Complex.measurable_ofReal.comp mu).mul (hV.comp measurable_fst))).eNorm.pow_const 2).mul
      (C.measurable_sq.comp measurable_snd)
  have heq : ∀ z : Fin N ⊕ Fin N → Pt d q, pos z = joinP (pos (z ∘ Sum.inl), pos (z ∘ Sum.inr)) := by
    intro z; ext1 l; cases l <;> rfl
  have hI : (∫⁻ z, ‖(U (pos (moveOne (Sum.inl i) (step k • coord j) z.2)) : ℂ) *
        tens V C.ψ (z.1, moveOne (Sum.inl i) (step k • coord j) z.2)
        - (U (pos z.2) : ℂ) * tens V C.ψ z‖ₑ^2
        ∂((ν.prod C.μ).prod (confMeas d q (Fin N ⊕ Fin N)))) =
      ∫⁻ x, ∫⁻ y, H (x,y) ∂(C.μ.prod (confMeas d q (Fin N))) ∂(ν.prod (confMeas d q (Fin N))) := by
    refine Eq.trans (lintegral_congr fun z => ?_) (lintegral_unmix ν C.μ mH)
    have h := moveOne_inl_comp i (step k • coord j) z.2
    rw [heq (moveOne _ _ _), heq z.2]
    unfold tens
    rw [h.1, h.2, ← mul_assoc, ← mul_assoc, ← sub_mul, eNorm_mul, mul_pow]
    rfl
  change c * (∫⁻ x, ‖V (a x) - V x‖ₑ^2 ∂(ν.prod (confMeas d q (Fin N)))) ≤
    (∫⁻ z, ‖(U (pos (moveOne (Sum.inl i) (step k • coord j) z.2)) : ℂ) *
        tens V C.ψ (z.1, moveOne (Sum.inl i) (step k • coord j) z.2)
        - (U (pos z.2) : ℂ) * tens V C.ψ z‖ₑ^2
        ∂((ν.prod C.μ).prod (confMeas d q (Fin N ⊕ Fin N)))) + _
  have mD : Measurable fun x => ‖V (a x) - V x‖ₑ^2 := ((hV.comp ma).sub hV).eNorm.pow_const 2
  rw [hI, ← lintegral_const_mul c mD, ← lintegral_const_mul K (f := fun x => ‖V (τ.act (step k) x) - V x‖ₑ^2) mD,
    ← lintegral_add_left mH.lintegral_prod_right']
  refine lintegral_mono fun x => ?_
  have mx (t : A) : Measurable fun y => U (joinP (pos t.2,y)) :=
    hu.comp (measurable_joinP.comp measurable_prodMk_left)
  have hh := averaged_lower C.plaw hc (mx (a x)) (mx x) (hn _) (hn _) (fun _ => hd _ _)
    (V (a x)) (V x) (by simpa [Comp.plaw, Measure.map_apply measurable_pos MeasurableSet.univ,
      ← C.trace_eq_law] using ht)
  rw [C.lintegral_plaw (H := fun y =>
    ‖(U (joinP (pos (a x).2,y)) : ℂ)*V (a x) - (U (joinP (pos x.2,y)) : ℂ)*V x‖ₑ^2) ((((Complex.measurable_ofReal.comp (mx (a x))).mul_const _).sub
    ((Complex.measurable_ofReal.comp (mx x)).mul_const _)).eNorm.pow_const 2)] at hh
  exact hh

end GCOT.CanRepair

