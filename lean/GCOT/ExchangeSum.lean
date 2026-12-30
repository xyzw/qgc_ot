import GCOT.FermiExact

/-!
# Exchange energy of a grand-canonical state

The kernel is a sum over sectors. We justify integration of the double series
by bounding the sum of the absolute integrals by twice `mutW`.
No positive-type hypothesis on the interaction is used.
-/

open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate

namespace GCOT
noncomputable section

variable {d q n : ℕ} {s : Stat} {w : X d → ℝ≥0∞}

lemma Comp.measurable_ker (C : Comp d q s n) :
    Measurable (fun p : Pt d q × Pt d q => C.ker p.1 p.2) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    have h : Measurable (fun z : (Pt d q × Pt d q) × (C.Ω × (Fin n → Pt d q)) =>
        C.ψ (insO 0 (z.2, z.1.1)) * conj (C.ψ (insO 0 (z.2, z.1.2)))) :=
      (C.meas.comp ((measurable_insO 0).comp (by fun_prop))).mul
        (Complex.continuous_conj.measurable.comp
          (C.meas.comp ((measurable_insO 0).comp (by fun_prop))))
    exact measurable_const.mul
      (h.stronglyMeasurable.integral_prod_right' (ν := cfgM (ptMeas d q) C.μ n)).measurable

lemma Comp.measurable_spinDens (C : Comp d q s n) : Measurable C.spinDens :=
  (Complex.measurable_re.comp (C.measurable_ker.comp (measurable_id.prodMk measurable_id))).ennreal_ofReal

/-- Cauchy–Schwarz for the kernel, including the vacuum sector. -/
lemma Comp.ker_sq_le (C : Comp d q s n) :
    ∀ᵐ p ∂(ptMeas d q).prod (ptMeas d q),
      ‖C.ker p.1 p.2‖ₑ ^ 2 ≤ C.spinDens p.1 * C.spinDens p.2 := by
  cases n with
  | zero => simp [Comp.ker_zero]
  | succ n =>
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae C.spinDens_succ,
      Measure.quasiMeasurePreserving_snd.ae C.spinDens_succ] with p hx hy
    have hb : ∀ x, Measurable fun b => C.ψ (insO 0 (b, x)) :=
      fun x => C.meas.comp ((measurable_insO 0).comp measurable_prodMk_right)
    have h := enorm_integral_mul_sq_le (ν := cfgM (ptMeas d q) C.μ n)
      (hb p.1) (Complex.continuous_conj.measurable.comp (hb p.2))
    simp only [Function.comp_apply, RCLike.eNorm_conj] at h
    rw [hx, hy, C.ker_succ, eNorm_mul, mul_pow, ← ofReal_norm, Complex.norm_natCast,
      ENNReal.ofReal_natCast, mul_mul_mul_comm, ← sq]
    exact mul_le_mul_right h _

lemma mutW_sectors (Γ : GC d q s) (hw : Measurable w) :
    (∑' i : ℕ × ℕ, mutW w (Γ i.1).dens (Γ i.2).dens) = mutW w Γ.dens Γ.dens := by
  have hm : Measurable (fun p : X d × X d => w (p.1 - p.2)) := hw.comp (by fun_prop)
  rw [tsum_prod']
  unfold mutW GC.dens
  simp_rw [lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  exact (lintegral_tsum fun k => hm.lintegral_prod_right'.aemeasurable).symm

lemma mutW_spin (C : Comp d q s n) {k : ℕ} (D : Comp d q s k) (hw : Measurable w) :
    (∫⁻ p, w (p.1.1 - p.2.1) * (C.spinDens p.1 * D.spinDens p.2)
      ∂(ptMeas d q).prod (ptMeas d q)) = mutW w C.dens D.dens := by
  have hm : Measurable (fun p : X d × X d => w (p.1 - p.2)) := hw.comp (by fun_prop)
  have hc := C.measurable_spinDens
  have hd := D.measurable_spinDens
  rw [lintegral_prod _ (by fun_prop), mutW, C.lintegral_dens_ker hm.lintegral_prod_right']
  refine lintegral_congr fun x => ?_
  rw [D.lintegral_dens_ker (φ := fun y => w (x.1 - y)) (by fun_prop),
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ => by dsimp [Comp.spinDens]; ring

namespace GC

variable (Γ : GC d q s)

/-- Contribution of one sector to the full one-body kernel. -/
def weightedKer (n : ℕ) (x y : Pt d q) : ℂ := ((Γ n).trace.toReal : ℂ) * Γ.nker n x y

/-- The one-body kernel γ in `eq:indirect_total`. -/
def oneBodyKernel (x y : Pt d q) : ℂ := ∑' n, Γ.weightedKer n x y

lemma weightedKer_eq (hn : n ∈ Γ.supp) : Γ.weightedKer n = (Γ n).ker := by
  funext x y
  rw [weightedKer, nker, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (ENNReal.toReal_pos hn (Γ n).trace_ne_top).ne', Complex.ofReal_one, one_mul]

lemma weightedKer_sq_le (n : ℕ) :
    ∀ᵐ p ∂(ptMeas d q).prod (ptMeas d q), ‖Γ.weightedKer n p.1 p.2‖ₑ ^ 2 ≤
      (Γ n).spinDens p.1 * (Γ n).spinDens p.2 := by
  by_cases hn : n ∈ Γ.supp
  · rw [Γ.weightedKer_eq hn]; exact (Γ n).ker_sq_le
  · simp [weightedKer, show (Γ n).trace = 0 by simpa [mem_supp] using hn]

/-- Finite mean particle number suffices for absolute convergence of the
one-body kernel almost everywhere, independently of the interaction. -/
theorem weightedKer_summable (hd : Γ.dens univ ≠ ∞) :
    ∀ᵐ p ∂(ptMeas d q).prod (ptMeas d q),
      Summable fun n => Γ.weightedKer n p.1 p.2 := by
  have ht : ∀ᵐ x ∂ptMeas d q, (∑' n, (Γ n).spinDens x) < ∞ := by
    apply ae_lt_top (Measurable.tsum fun n => (Γ n).measurable_spinDens)
    rw [lintegral_tsum fun n => (Γ n).measurable_spinDens.aemeasurable]
    have e (n : ℕ) : (∫⁻ x, (Γ n).spinDens x ∂ptMeas d q) = (Γ n).dens univ := by
      simpa only [Comp.spinDens, lintegral_const, one_mul] using
        ((Γ n).lintegral_dens_ker (φ := fun _ => 1) measurable_const).symm
    simp_rw [e]
    rwa [dens, Measure.sum_apply _ MeasurableSet.univ] at hd
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae ht, ae_all_iff.mpr Γ.weightedKer_sq_le] with p hx hy h
  apply Summable.of_eNorm
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx.ne, hy.ne⟩) ?_
  rw [← tsum_add]
  refine tsum_le_tsum fun n => ?_
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, sq (_ + _)]
  exact (h n).trans (mul_le_mul' le_self_add le_add_self)

/-- The complex integrand before taking its real part. -/
def exchangeIntegrand (w : X d → ℝ≥0∞) (i : ℕ × ℕ) (p : Pt d q × Pt d q) : ℂ :=
  ((w (p.1.1 - p.2.1)).toReal : ℂ) * (Γ.weightedKer i.1 p.1 p.2 * Γ.weightedKer i.2 p.2 p.1)

lemma measurable_weightedKer (n : ℕ) :
    Measurable fun p : Pt d q × Pt d q => Γ.weightedKer n p.1 p.2 := by
  unfold weightedKer nker
  exact (measurable_const (a := ((Γ n).trace.toReal : ℂ))).mul
    ((measurable_const (a := (((Γ n).trace.toReal⁻¹ : ℝ) : ℂ))).mul (Γ n).measurable_ker)

private lemma measurable_exchange_aux (hw : Measurable w)
    {f g : Pt d q → Pt d q → ℂ}
    (hf : Measurable fun p : Pt d q × Pt d q => f p.1 p.2)
    (hg : Measurable fun p : Pt d q × Pt d q => g p.1 p.2) :
    Measurable fun p : Pt d q × Pt d q =>
      ((w (p.1.1 - p.2.1)).toReal : ℂ) * (f p.1 p.2 * g p.2 p.1) := by
  have h : Measurable (fun p : Pt d q × Pt d q => w (p.1.1 - p.2.1)) := by fun_prop
  exact h.ennreal_toReal.complex_ofReal.mul (hf.mul (hg.comp measurable_swap))

lemma measurable_exchangeIntegrand (hw : Measurable w) (i : ℕ × ℕ) :
    Measurable (Γ.exchangeIntegrand w i) :=
  measurable_exchange_aux hw (Γ.measurable_weightedKer i.1) (Γ.measurable_weightedKer i.2)

lemma exchangeIntegrand_le (hw : Measurable w) (n k : ℕ) :
    (∫⁻ p, ‖Γ.exchangeIntegrand w (n,k) p‖ₑ ∂(ptMeas d q).prod (ptMeas d q)) ≤
      mutW w (Γ n).dens (Γ k).dens + mutW w (Γ k).dens (Γ n).dens := by
  have hn := (Γ n).measurable_spinDens
  have hk := (Γ k).measurable_spinDens
  rw [← mutW_spin _ _ hw, ← mutW_spin _ _ hw, ← lintegral_add_left (by fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [Γ.weightedKer_sq_le n,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (Γ.weightedKer_sq_le k)]
    with p ha hb
  simp only [Prod.fst_swap, Prod.snd_swap] at hb
  simp only [exchangeIntegrand, eNorm_mul, ← mul_add]
  refine mul_le_mul' ?_ ?_
  · rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow, sq (_ + _)]
  refine (mul_le_mul' ha hb).trans ?_
  rw [mul_mul_mul_comm, mul_comm ((Γ n).spinDens p.2)]
  exact mul_le_mul' le_self_add le_add_self

lemma exchangeIntegrand_sum (hw : Measurable w) (hD : mutW w Γ.dens Γ.dens ≠ ∞) :
    (∑' i, ∫⁻ p, ‖Γ.exchangeIntegrand w i p‖ₑ ∂(ptMeas d q).prod (ptMeas d q)) ≠ ∞ := by
  have h := tsum_le_tsum (fun i : ℕ × ℕ => Γ.exchangeIntegrand_le hw i.1 i.2)
  have hs : (∑' i : ℕ × ℕ, mutW w (Γ i.2).dens (Γ i.1).dens) = mutW w Γ.dens Γ.dens := by
    rw [tsum_prod', tsum_comm, ← tsum_prod, mutW_sectors Γ hw]
  rw [tsum_add, mutW_sectors Γ hw, hs] at h
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hD,hD⟩) h

/-- Absolute integrability allows the two sector sums to pass through the exchange integral. -/
theorem excX_oneBodyKernel (hw : Measurable w) (hD : mutW w Γ.dens Γ.dens ≠ ∞) :
    excX w Γ.oneBodyKernel Γ.oneBodyKernel =
      ∑' i : ℕ × ℕ, excX w (Γ.weightedKer i.1) (Γ.weightedKer i.2) := by
  let μ := (ptMeas d q).prod (ptMeas d q)
  let F := Γ.exchangeIntegrand w
  have hm : ∀ i, Measurable (F i) := Γ.measurable_exchangeIntegrand hw
  have hf : (∑' i, ∫⁻ p, ‖F i p‖ₑ ∂μ) ≠ ∞ := Γ.exchangeIntegrand_sum hw hD
  have hsum : ∀ᵐ p ∂μ, Summable fun i => F i p := by
    have h : (∫⁻ p, ∑' i, ‖F i p‖ₑ ∂μ) ≠ ∞ := by
      rwa [lintegral_tsum fun i => (hm i).eNorm.aemeasurable]
    filter_upwards [ae_lt_top (Measurable.tsum fun i => (hm i).eNorm) h] with p hp
    exact Summable.of_eNorm hp.ne
  have hr : (∑' i, ∫⁻ p, ‖(F i p).re‖ₑ ∂μ) ≠ ∞ := by
    refine ne_top_of_le_ne_top hf (tsum_le_tsum fun i => lintegral_mono fun p => ?_)
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
  calc
    _ = ∫ p, ∑' i, (F i p).re ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hsum] with p hp
      rw [← Complex.re_tsum hp, hp.tsum_prod]
      simp only [F, exchangeIntegrand, tsum_mul_left, tsum_mul_right, oneBodyKernel,
        Complex.re_ofReal_mul]
    _ = ∑' i, ∫ p, (F i p).re ∂μ :=
      integral_tsum (fun i => (Complex.measurable_re.comp (hm i)).aestronglyMeasurable) hr
    _ = _ := by simp only [F, exchangeIntegrand, Complex.re_ofReal_mul, excX, μ]

end GC
end
end GCOT

