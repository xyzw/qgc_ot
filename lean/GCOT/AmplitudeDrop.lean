import GCOT.MargDeriv

/-!
# Decreasing the amplitude of a purified state

Replacing the norm of each fiber by a smaller nonnegative amplitude preserves
the statistics and decreases the kinetic energy in excess of the scalar
amplitude energy. Difference quotients also cover the zero set of the norm.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace

namespace GCOT
namespace Flow

/-- The angular part of the squared distance is multiplied by `a * b ≤ 1`. -/
lemma norm_sub_sq_drop {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ‖a • x - b • y‖ ^ 2 + (‖x‖ - ‖y‖) ^ 2 ≤
      ‖x - y‖ ^ 2 + (a * ‖x‖ - b * ‖y‖) ^ 2 := by
  have hab : a * b ≤ 1 := (mul_le_of_le_one_left hb.1 ha.2).trans hb.2
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha.1,
    abs_of_nonneg hb.1]
  linarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (real_inner_le_norm x y))]

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]
variable {P : Type*} [MeasurableSpace P] {μ : Measure P} [SFinite μ]

lemma lintegral_sub_sq_drop {x y : P → ℂ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (∫⁻ p, ‖a • x p - b • y p‖ₑ ^ 2 ∂μ) + ‖‖hx.toLp x‖ - ‖hy.toLp y‖‖ₑ ^ 2 ≤
      (∫⁻ p, ‖x p - y p‖ₑ ^ 2 ∂μ) + ‖a * ‖hx.toLp x‖ - b * ‖hy.toLp y‖‖ₑ ^ 2 := by
  have hg : MemLp (fun p => a • x p - b • y p) 2 μ :=
    (hx.const_smul a).sub (hy.const_smul b)
  have hf : MemLp (fun p => x p - y p) 2 μ := hx.sub hy
  have eg : hg.toLp _ = a • hx.toLp x - b • hy.toLp y := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]; rfl
  have ef : hf.toLp _ = hx.toLp x - hy.toLp y := by rw [← MemLp.toLp_sub]; rfl
  rw [← norm_toLp_two hg, ← norm_toLp_two hf, eg, ef, enorm_real_sq, enorm_real_sq,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_sq_drop _ _ ha hb)

/-- Fiberwise contraction cannot increase the excess kinetic energy. -/
lemma energy_drop (τ : Flow Z ν) (μ : Measure P) [SFinite μ]
    {f : P × Z → ℂ} (hf : Measurable f) (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞)
    {a : Z → ℝ} (ham : Measurable a) (ha : ∀ z, a z ∈ Icc (0 : ℝ) 1) :
    (τ.prodRight μ).energy (fun z => a z.2 • f z) + τ.energy (marg μ f)
      ≤ (τ.prodRight μ).energy f + τ.energy (fun z => a z * marg μ f z) := by
  let g : P × Z → ℂ := fun z => a z.2 • f z
  have hg : Measurable g := (ham.comp measurable_snd).smul hf
  have hm := measurable_marg μ hf
  have hfin := (lintegral_marg_sq μ hf hf2).1
  refine le_of_tendsto_of_tendsto
    (((τ.prodRight μ).tendsto_quot hg).add (τ.tendsto_quot hm))
    (((τ.prodRight μ).tendsto_quot hf).add (τ.tendsto_quot (ham.mul hm))) ?_
  refine Eventually.of_forall fun k => ?_
  have mp := ((τ.prodRight μ).mp (step k)).measurable
  have m1 := (((hg.comp mp).sub hg).eNorm.pow_const 2)
  have m2 := (((hf.comp mp).sub hf).eNorm.pow_const 2)
  simp only [Pi.sub_apply, Function.comp_apply] at m1 m2
  simp only [quot, incr, ← mul_add]
  refine mul_le_mul_right ?_ _
  rw [lintegral_prod_symm' _ m1, lintegral_prod_symm' _ m2,
    ← lintegral_add_left m1.lintegral_prod_left', ← lintegral_add_left m2.lintegral_prod_left']
  refine lintegral_mono_ae ?_
  filter_upwards [hfin, (τ.mp (step k)).quasiMeasurePreserving.ae hfin] with z hy hx
  have mx : MemLp (fun p => f (p, τ.act (step k) z)) 2 μ :=
    memLp_two (hf.comp measurable_prodMk_right) hx
  have my : MemLp (fun p => f (p, z)) 2 μ := memLp_two (hf.comp measurable_prodMk_right) hy
  have h := lintegral_sub_sq_drop mx my (ha (τ.act (step k) z)) (ha z)
  rw [norm_toLp_marg mx, norm_toLp_marg my] at h
  exact h

end Flow

variable {d q n : ℕ} {s : Stat}

/-- Lower the amplitude of a component without changing the statistics or
increasing the kinetic energy in excess of its amplitude energy. -/
theorem Comp.dropAmp (C : Comp d q s n) (_hk : C.kinetic ≠ ∞)
    {h : (Fin n → Pt d q) → ℝ} (hw : RealWave .boson h)
    (hb : ∀ z, 0 ≤ h z ∧ h z ≤ C.amp z) :
    ∃ D : Comp d q s n, D.law = hw.comp.law ∧
      D.kinetic + C.amp_wave.comp.kinetic ≤ C.kinetic + hw.comp.kinetic := by
  let a := fun z => h z / C.amp z
  have ham : Measurable a := hw.meas.div C.amp_wave.meas
  have ha : ∀ z, a z ∈ Icc (0 : ℝ) 1 := by
    intro z
    refine ⟨div_nonneg (hb z).1 (C.amp_nonneg z), ?_⟩
    rcases (C.amp_nonneg z).eq_or_lt with hz | hz
    · simp [a, ← hz]
    exact (div_le_one hz).2 (hb z).2
  have hap : ∀ z, a z * C.amp z = h z := by
    intro z
    rcases (C.amp_nonneg z).eq_or_lt with hz | hz
    · rw [← hz, mul_zero]
      exact le_antisymm (hb z).1 ((hb z).2.trans_eq hz.symm)
    exact div_mul_cancel₀ _ hz.ne'
  have hasym : ∀ (π : Equiv.Perm (Fin n)) z, a (z ∘ π) = a z := by
    intro π z
    unfold a
    rw [(hw.sym_real π z).1 rfl, (C.amp_wave.sym_real π z).1 rfl]
  let D : Comp d q s n := {
    Ω := C.Ω
    mΩ := C.mΩ
    μ := C.μ
    sf := C.sf
    ψ := fun p => a p.2 • C.ψ p
    meas := (ham.comp measurable_snd).smul C.meas
    symm := fun π ω z => by
      dsimp only
      rw [hasym, C.symm, mul_smul_comm]
    fin := by
      refine ne_top_of_le_ne_top C.fin (lintegral_mono fun z => ?_)
      rw [Flow.enorm_sq_eq_ofReal, Flow.enorm_sq_eq_ofReal, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (ha _).1]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (ha _).1 (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (ha _).2) _)
  }
  refine ⟨D, ?_, ?_⟩
  · refine Comp.measure_ext_lintegral fun F hF => ?_
    rw [Comp.lintegral_law _ hF, Comp.lintegral_law _ hF, ← D.lintegral_amp_mul hF]
    unfold RealWave.comp
    rw [Comp.ex_pure _ _ _ hF]
    refine lintegral_congr_ae ?_
    filter_upwards [C.amp_sq, D.amp_sq] with z hc hd
    rw [hd, enorm_ofReal_sq, ← hap z, eNorm_mul, mul_pow, hc]
    change F z * (∫⁻ ω, ‖a z • C.ψ (ω, z)‖ₑ ^ 2 ∂C.μ) = _
    simp_rw [eNorm_smul, mul_pow]
    rw [lintegral_const_mul' _ _ (by finiteness)]
  · rw [C.amp_wave.kinetic, hw.kinetic]
    unfold Comp.kinetic kin
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold kinOne
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have he := (partFlow d q (Fin n) i (coord c)).energy_drop C.μ C.meas C.fin ham ha
    change _ ≤ _ + (partFlow d q (Fin n) i (coord c)).energy (fun z => a z * C.amp z) at he
    simp only [hap] at he
    exact he

end GCOT
