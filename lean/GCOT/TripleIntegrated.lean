import GCOT.TripleForm

/-!
# Integrated bound for the three-particle exchange
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace GCOT.Triple

variable {P Y : Type} [MeasurableSpace P] [MeasurableSpace Y]
    {μ : Measure P} [SFinite μ] {ν : Measure Y} [IsFiniteMeasure ν]

private lemma integrated_sq {h : P → Y → ℂ}
    (hm : Measurable fun z : P × Y => h z.1 z.2)
    {S : ℝ≥0∞} (hs : (∫⁻ p, ∫⁻ y, ‖h p y‖ₑ^2 ∂ν ∂μ) = S) (hS : S ≠ ∞) :
    (∀ᵐ p ∂μ, MemLp (h p) 2 ν) ∧ Integrable (fun p => sq ν (h p)) μ ∧
      (∫ p, sq ν (h p) ∂μ) = S.toReal := by
  have hm' := hm.eNorm.pow_const 2
  have hf := hs.trans_ne hS
  have hx : (∫⁻ z, ‖h z.1 z.2‖ₑ^2 ∂μ.prod ν) ≠ ∞ := by
    rw [lintegral_prod _ hm'.aemeasurable]; exact hf
  have hi := (Flow.memLp_two hm hx).norm.integrable_sq
  refine ⟨?_,hi.integral_prod_left,?_⟩
  · filter_upwards [ae_lt_top hm'.lintegral_prod_right' hf] with p hp
    exact Flow.memLp_two (hm.comp measurable_prodMk_left) hp.ne
  · unfold sq
    rw [← integral_prod _ hi, ← hs, ← lintegral_prod _ hm'.aemeasurable]
    simpa only [ENNReal.toReal_pow, toReal_eNorm] using
      integral_toReal hm'.aemeasurable (ae_lt_top hm' hx)

theorem integrated_bound {K : P → Y × Y × Y → ℝ} {C m d : ℝ}
    (hm : ν.real univ = m) (hm' : 0 < m) (hd : d ≠ 0)
    (hk : ∀ p z, MemLp (fun q => K p (z,q)) 2 (ν.prod ν) ∧
      Linear.rowNorm (ν.prod ν) (fun q => K p (z,q)) ≤ C)
    (hi : ∀ p, Integrable (K p) (ν.prod (ν.prod ν)) ∧
      (∫ v, K p v ∂ν.prod (ν.prod ν)) = d)
    {h : P → Y × Y → ℂ} (hM : Measurable fun z : P × Y × Y => h z.1 z.2)
    (ht : Integrable (fun z => term (K z.1) (h z.1) z.2) (μ.prod (ν.prod (ν.prod ν))))
    {S V : ℝ≥0∞} (hs : (∫⁻ p, ∫⁻ v, ‖h p v‖ₑ ^ 2 ∂ν.prod ν ∂μ) = S) (hS : S ≠ ∞)
    (hv : (∫⁻ p, ∫⁻ v, ‖h p v.1 - h p v.2‖ₑ ^ 2 ∂(ν.prod ν).prod (ν.prod ν) ∂μ) = V)
    (hV : V ≠ ∞) :
    gain m d * S.toReal ≤
      |∫ z, term (K z.1) (h z.1) z.2 ∂μ.prod (ν.prod (ν.prod ν))| +
        loss m d C * V.toReal := by
  obtain ⟨hsl,hs₁,hs₂⟩ := integrated_sq (h := h) hM hs hS
  obtain ⟨_,hv₁,hv₂⟩ := integrated_sq (h := fun p => spread (h p))
    ((hM.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (hM.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))) hv hV
  let b := if 0 ≤ d then (1 : ℝ) else -1
  have hb (x : ℝ) : b * x ≤ |x| := by
    unfold b
    split_ifs
    · simpa using le_abs_self x
    · simpa using neg_le_abs x
  rw [integral_prod _ ht]
  refine le_trans ?_ (add_le_add_left (hb _) _)
  rw [← hs₂, ← hv₂, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (ht.integral_prod_left.const_mul b) (hv₁.const_mul _)]
  refine integral_mono_ae (hs₁.const_mul _) ((ht.integral_prod_left.const_mul _).add (hv₁.const_mul _)) ?_
  filter_upwards [hsl,ht.prod_right_ae] with p hp ht'
  exact fibre_bound hm hm' hd (hk p) (hi p).1 (hi p).2 (hM.comp measurable_prodMk_left) hp ht'

end GCOT.Triple
end
