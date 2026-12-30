import GCOT.TripleResample

/-!
# Resampling estimate from the local spectral gap

For a single slice, expansion of the square identifies the resampling
cost with twice the local mass times the squared projection error.
Integrating the slice inequality gives the bound for a tagged coordinate.
-/

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

noncomputable section
namespace GCOT.Triple

variable {r : X 3 → ℝ} {B : Set (X 3)} {v : X 3 → ℂ}

private lemma variance_identity (hr : ∀ c, (trFlow 3 (coord c)).Reg r)
    (hv : ∀ c, (trFlow 3 (coord c)).Reg v) :
    (∫⁻ x in B, ∫⁻ y in B, ‖r y • v x - r x • v y‖ₑ ^ 2) +
        2 * ‖∫ x in B, (r x : ℂ) * v x‖ₑ ^ 2 =
      2 * (∫⁻ x in B, ‖r x‖ₑ ^ 2) * ∫⁻ x in B, ‖v x‖ₑ ^ 2 := by
  let β : Measure (X 3) := volume.restrict B
  let A (p : X 3 × X 3) := r p.2 • v p.1
  let C (p : X 3 × X 3) := r p.1 • v p.2
  have hA : Measurable A :=
    ((hr 0).meas.comp measurable_snd).smul ((hv 0).meas.comp measurable_fst)
  have hC : Measurable C :=
    ((hr 0).meas.comp measurable_fst).smul ((hv 0).meas.comp measurable_snd)
  have eA : (∫⁻ p, ‖A p‖ₑ ^ 2 ∂β.prod β) =
      (∫⁻ x in B, ‖v x‖ₑ ^ 2) * ∫⁻ x in B, ‖r x‖ₑ ^ 2 := by
    simp only [A, eNorm_smul, mul_pow]
    simp_rw [mul_comm (‖r _‖ₑ ^ 2)]
    exact lintegral_prod_mul ((hv 0).meas.eNorm.pow_const 2).aemeasurable
      ((hr 0).meas.eNorm.pow_const 2).aemeasurable
  have eC : (∫⁻ p, ‖C p‖ₑ ^ 2 ∂β.prod β) =
      (∫⁻ x in B, ‖r x‖ₑ ^ 2) * ∫⁻ x in B, ‖v x‖ₑ ^ 2 := by
    simp only [C, eNorm_smul, mul_pow]
    exact lintegral_prod_mul ((hr 0).meas.eNorm.pow_const 2).aemeasurable
      ((hv 0).meas.eNorm.pow_const 2).aemeasurable
  have hrf : ∫⁻ x in B, ‖r x‖ₑ ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (hr 0).sq (setLIntegral_le_lintegral _ _)
  have hvf : ∫⁻ x in B, ‖v x‖ₑ ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (hv 0).sq (setLIntegral_le_lintegral _ _)
  have LA := Flow.memLp_two hA (eA.trans_ne (ENNReal.mul_ne_top hvf hrf))
  have LC := Flow.memLp_two hC (eC.trans_ne (ENNReal.mul_ne_top hrf hvf))
  let b : ℂ := ∫ x in B, (r x : ℂ) * v x
  have e : ⟪LA.toLp A, LC.toLp C⟫_ℂ = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_toLp LA LC]
    have hp (p : X 3 × X 3) : (starRingEnd ℂ) (A p) * C p =
        (starRingEnd ℂ) ((r p.1 : ℂ) * v p.1) * ((r p.2 : ℂ) * v p.2) := by
      simp only [A, C, Complex.real_smul, map_mul, Complex.conj_ofReal]
      ring
    simp_rw [hp]
    rw [integral_prod_mul (fun x => (starRingEnd ℂ) ((r x : ℂ) * v x))
      (fun y => (r y : ℂ) * v y), integral_conj, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have eq : ‖LA.toLp A - LC.toLp C‖ ^ 2 + 2 * ‖b‖ ^ 2 =
      ‖LA.toLp A‖ ^ 2 + ‖LC.toLp C‖ ^ 2 := by
    rw [@norm_sub_sq ℂ _ _ _ _ (LA.toLp A) (LC.toLp C), e]
    rw [show RCLike.re (((‖b‖ ^ 2 : ℝ) : ℂ)) = ‖b‖ ^ 2 from Complex.ofReal_re _]
    ring
  have h := congrArg ENNReal.ofReal eq
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ← Flow.enorm_sq_eq_ofReal b, ← MemLp.toLp_sub, Flow.norm_toLp_two,
    ENNReal.ofReal_add (by positivity) (by positivity), Flow.norm_toLp_two,
    Flow.norm_toLp_two, eA, eC, lintegral_prod _ ((hA.sub hC).eNorm.pow_const 2).aemeasurable] at h
  exact h.trans (by ring)

private lemma slice_resample (hr : ∀ c, (trFlow 3 (coord c)).Reg r)
    (hB : MeasurableSet B) (hne : 0 < ∫⁻ x in B, ‖r x‖ₑ ^ 2)
    (hv : ∀ c, (trFlow 3 (coord c)).Reg v) {γ : ℝ≥0∞}
    (hgfin : γ ≠ ∞) (hγ : γ ≤ gap r B) :
    (∫⁻ x in B, ∫⁻ y in B, ‖r y • v x - r x • v y‖ₑ ^ 2) * γ ≤
      2 * (∫⁻ x in B, ‖r x‖ₑ ^ 2) * gapNum r B v := by
  let R := ∫⁻ x in B, ‖r x‖ₑ ^ 2
  let b : ℂ := ∫ x in B, (r x : ℂ) * v x
  let c : ℂ := ∫ x, (uB r B x : ℂ) * v x
  have ht : R ≠ ∞ := ne_top_of_le_ne_top (hr 0).sq (setLIntegral_le_lintegral _ _)
  have ec : c = ((√R.toReal)⁻¹ : ℝ) * b := by
    unfold c b
    rw [← integral_const_mul, ← integral_indicator hB]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : x ∈ B
    · simp only [uB, indicator_of_mem h, R, Complex.ofReal_mul, mul_assoc]
    · simp [uB, h]
  have ec' : R * ‖c‖ₑ ^ 2 = ‖b‖ₑ ^ 2 := by
    rw [ec, eNorm_mul, mul_pow, ← mul_assoc, enorm_ofReal', Flow.enorm_real_sq,
      inv_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hne.ne' ht), ENNReal.ofReal_toReal ht,
      ENNReal.mul_inv_cancel hne.ne' ht, one_mul]
  refine (ENNReal.add_le_add_iff_right (a := 2 * ‖b‖ₑ ^ 2 * γ) (by finiteness)).mp ?_
  rw [← add_mul, variance_identity hr hv]
  calc
    _ = 2 * R * (γ * ∫⁻ x in B, ‖v x‖ₑ ^ 2) := by unfold R; ring
    _ ≤ 2 * R * (gapNum r B v + γ * ‖c‖ₑ ^ 2) :=
      mul_le_mul_right (gap_slice hr hB hne.ne' hv hγ) _
    _ = _ := by rw [← ec']; unfold R; ring

variable {P ι : Type} [MeasurableSpace P] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma measurable_resample_cost (i : ι) {u : P × (ι → Pt 3 1) → ℂ}
    (hu : Measurable u) (hr : Measurable r) (hB : MeasurableSet B) :
    Measurable fun z : P × (ι → Pt 3 1) =>
      ∫⁻ y in B, B.indicator (1 : X 3 → ℝ≥0∞) (z.2 i).1 *
        ‖r y • u z - r (z.2 i).1 • u (z.1, Function.update z.2 i (y,0))‖ₑ ^ 2 := by
  have h := measurable_resample (P := P) i
  exact (((measurable_const.indicator hB).comp h.snd).mul
    ((((hr.comp measurable_snd).smul (hu.comp measurable_fst)).sub
      ((hr.comp h.snd).smul (hu.comp h.fst))).eNorm.pow_const 2)).lintegral_prod_right'

omit [Fintype ι] in
lemma lintegral_reinsert_cost {m : ℕ} (e : ι ≃ Fin (m+1)) (i : ι) {u : P × (ι → Pt 3 1) → ℂ}
    (hB : MeasurableSet B) (p : P × (Fin m → Pt 3 1) × Fin 1) :
    (∫⁻ x, ∫⁻ y in B, B.indicator (1 : X 3 → ℝ≥0∞) ((reinsert e i (p,x)).2 i).1 *
      ‖r y • u (reinsert e i (p,x)) - r ((reinsert e i (p,x)).2 i).1 •
        u ((reinsert e i (p,x)).1, Function.update (reinsert e i (p,x)).2 i (y,0))‖ₑ ^ 2) =
    ∫⁻ x in B, ∫⁻ y in B,
      ‖r y • u (reinsert e i (p,x)) - r x • u (reinsert e i (p,y))‖ₑ ^ 2 := by
  rw [← lintegral_indicator hB]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ B <;> simp [h, reinsert_self, reinsert_update]

/-- Resampling one position inside B costs at most twice the mass of B
times the local Dirichlet form divided by the spectral gap. -/
theorem resample_bound (μ : Measure P) [SFinite μ] (i : ι) {u : P × (ι → Pt 3 1) → ℂ}
    (hu : Swap.Regular μ u) (hr : ∀ c, (trFlow 3 (coord c)).Reg r)
    (hB : MeasurableSet B) (hne : 0 < ∫⁻ x in B, ‖r x‖ₑ ^ 2)
    {γ : ℝ≥0∞} (hg : 0 < γ) (hgfin : γ ≠ ∞) (hγ : γ ≤ gap r B) :
    (∫⁻ z, ∫⁻ y in B, B.indicator (1 : X 3 → ℝ≥0∞) (z.2 i).1 *
      ‖r y • u z - r (z.2 i).1 • u (z.1, Function.update z.2 i (y,0))‖ₑ ^ 2
        ∂volume ∂μ.prod (confMeas 3 1 ι)) ≤
      2 * (∫⁻ x in B, ‖r x‖ₑ ^ 2) * G μ r B u i / γ := by
  let e := labels i
  let η := restM 3 1 (Fintype.card ι - 1) μ
  let F := reinsert (P := P) e i
  let K (c : Fin 3) (z : P × (ι → Pt 3 1)) :=
    B.indicator (1 : X 3 → ℝ≥0∞) (z.2 i).1 * ‖centered μ r u i c z‖ₑ ^ 2
  have hF := measurePreserving_reinsert μ e i
  have hK (c : Fin 3) : Measurable (K c) :=
    ((measurable_const.indicator hB).comp
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))).mul
      ((measurable_centered μ (hr 0).meas hu.meas i c).eNorm.pow_const 2)
  have eG : G μ r B u i =
      ∫⁻ p, ∑ c, ∫⁻ x, K c (F (p,x)) ∂volume ∂η := by
    erw [lintegral_finsetSum _ fun c _ => ((hK c).comp hF.measurable).lintegral_prod_right']
    unfold G
    refine Finset.sum_congr rfl fun c _ => ?_
    change (∫⁻ z, K c z ∂μ.prod (confMeas 3 1 ι)) = _
    erw [← hF.lintegral_comp (hK c), lintegral_prod _ ((hK c).comp hF.measurable).aemeasurable]
  have hJ := measurable_resample_cost i hu.meas (hr 0).meas hB
  have ht : ∫⁻ x in B, ‖r x‖ₑ ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (hr 0).sq (setLIntegral_le_lintegral _ _)
  erw [ENNReal.le_div_iff_mul_le (Or.inl hg.ne') (Or.inl hgfin),
    ← hF.lintegral_comp hJ, lintegral_prod _ (hJ.comp hF.measurable).aemeasurable,
    ← lintegral_mul_const' _ _ hgfin, eG,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ht)]
  have hsl (c : Fin 3) := (hu.reg i c).comp_mp
    (τ' := (trFlow 3 (coord c)).prodRight η) hF (reinsert_shift μ e i c)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_all_iff.mpr fun c => (hsl c).1.slice η,
    ae_all_iff.mpr fun c => Measure.ae_ae_of_ae_prod (hsl c).2] with p hp hp'
  have eK : (∑ c, ∫⁻ x, K c (F (p,x))) = gapNum r B (fun x => (u ∘ F) (p,x)) := by
    unfold gapNum
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← lintegral_indicator hB]
    refine lintegral_congr_ae ?_
    filter_upwards [(hp c).2, hp' c] with x hx hx'
    simp only [K, centered, F, reinsert_self]
    by_cases h : x ∈ B
    · rw [indicator_of_mem h, indicator_of_mem h, ← hx', hx, Pi.one_apply, one_mul]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  erw [eK, lintegral_reinsert_cost (u := u) (r := r) e i hB p]
  exact slice_resample hr hB hne (fun c => (hp c).1) hgfin hγ

end GCOT.Triple
end
