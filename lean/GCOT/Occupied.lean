import GCOT.CompetitorStability
import GCOT.Existence
import GCOT.MultipliersC

/-!
# Real occupied waves in every nonzero sector

Reduce the purification to counting measure on the natural numbers. Minimality
forces equality in the kinetic energy bound for this reduction. A nonzero
fiber then splits into its real and imaginary parts, one of which has positive
mass. This uses the same notion of component equivalence as `Comp.HasPart`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

variable {d q n : ℕ} {s : Stat} {ħ : ℝ} {W : X d → ℝ≥0∞} {Γ : GC d q s}

lemma GC.IsMinimizer.same_red (hħ : ħ ≠ 0) (hw : Measurable W) (h : Γ.IsMinimizer ħ W)
    (n : ℕ) : (Γ n).Same (Γ n).red := by
  let A : GC d q s := fun k => (Γ k).red
  have hk := h.kinetic_ne_top hħ
  have hl : ∀ k, (A k).law = (Γ k).law := by
    intro k
    refine Comp.measure_ext_lintegral fun F hF => ?_
    rw [Comp.lintegral_law _ hF, Comp.lintegral_law _ hF]
    exact Comp.Bdd.ex_red h.dens_fin hk (GC.bdd h.tot_eq rfl le_rfl k) hF
  have ht : A.tot = 1 := (tsum_congr fun k => Comp.trace_congr (hl k)).trans h.tot_eq
  have hd : A.dens = Γ.dens := by
    unfold GC.dens
    congr 1
    ext1 k
    exact Comp.dens_congr (hl k)
  have hc : A.cost W = Γ.cost W := tsum_congr fun k => Comp.cost_congr hw (hl k)
  have h1 := h.min A ht hd
  unfold GC.energy at h1
  rw [hc] at h1
  have hcf : Γ.cost W ≠ ∞ := ne_top_of_le_ne_top h.energy_fin le_add_self
  have h2 := (ENNReal.mul_le_mul_iff_right (by simpa using hħ) ENNReal.ofReal_ne_top).1
    ((ENNReal.add_le_add_iff_right hcf).1 h1)
  exact ⟨(hl n).symm, (tsum_eq_of_le (fun k => (Γ k).kinetic_red_le) hk h2 n).symm⟩

namespace Occupied

private lemma split_count {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]
    (j : ℕ) {f : ℕ × Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(Measure.count.prod ν) =
      (∫⁻ z, f z ∂((Measure.count.restrict {j}ᶜ).prod ν)) + ∫⁻ z, f (j, z) ∂ν := by
  have he : (Measure.count : Measure ℕ) = Measure.count.restrict {j}ᶜ + Measure.dirac j := by
    have he := Measure.restrict_add_restrict_compl (μ := Measure.count) (measurableSet_singleton j)
    rw [Measure.restrict_singleton, Measure.count_singleton, one_smul, add_comm] at he
    exact he.symm
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hf.aemeasurable]
  conv_lhs => rw [he, lintegral_add_measure, lintegral_dirac]

private lemma energy_split_count {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]
    (τ : Flow Z ν) (j : ℕ) {f : ℕ × Z → ℂ} (hf : Measurable f) :
    (τ.prodRight Measure.count).energy f =
      (τ.prodRight (Measure.count.restrict {j}ᶜ)).energy f + τ.energy (fun z => f (j, z)) := by
  have h₁ := (τ.prodRight Measure.count).tendsto_quot hf
  have h₂ := ((τ.prodRight (Measure.count.restrict {j}ᶜ)).tendsto_quot hf).add
    (τ.tendsto_quot (hf.comp (measurable_prodMk_left (x := j))))
  refine tendsto_nhds_unique (h₁.congr fun k => ?_) h₂
  unfold Flow.quot Flow.incr
  rw [← mul_add]
  have hm : Measurable fun z => ‖f ((τ.prodRight Measure.count).act (step k) z) - f z‖ₑ ^ 2 :=
    ((hf.comp ((τ.prodRight _).mp _).measurable).sub hf).eNorm.pow_const _
  exact congrArg (4 ^ k * ·) (split_count (ν := ν) j hm)

private lemma pure_part (C : Comp d q s n) (ht : C.red.trace ≠ 0) :
    ∃ (f : (Fin n → Pt d q) → ℂ) (hm : Measurable f) (hs : s.Sym f)
      (hf : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) ≠ ∞),
      (Comp.pure f hm hs hf).trace ≠ 0 ∧ C.red.HasPart 1 (Comp.pure f hm hs hf) := by
  let ν := confMeas d q (Fin n)
  let g : ℕ × (Fin n → Pt d q) → ℂ := C.red.ψ
  have hm : Measurable g := C.red.meas
  have hsq : Measurable (fun z => ‖g z‖ₑ ^ 2) := hm.eNorm.pow_const 2
  have he : C.red.trace = ∑' j : ℕ, ∫⁻ z, ‖g (j, z)‖ₑ ^ 2 ∂ν := by
    change (∫⁻ z, ‖g z‖ₑ ^ 2 ∂(Measure.count.prod ν)) = _
    rw [lintegral_prod _ hsq.aemeasurable, lintegral_count]
  rw [he, Ne, tsum_eq_zero_iff] at ht
  push Not at ht
  obtain ⟨j, hj⟩ := ht
  let f := fun z => g (j, z)
  have hmf : Measurable f := hm.comp measurable_prodMk_left
  have hsf : s.Sym f := fun π z => C.red.symm π j z
  have hfin := C.red.trace_ne_top
  change (∫⁻ z, ‖g z‖ₑ ^ 2 ∂(Measure.count.prod ν)) ≠ ∞ at hfin
  rw [split_count j hsq, ENNReal.add_ne_top] at hfin
  let D : Comp d q s n := {
    Ω := ℕ, mΩ := inferInstance, μ := Measure.count.restrict {j}ᶜ, sf := inferInstance,
    ψ := g, meas := hm, symm := C.red.symm, fin := hfin.1 }
  refine ⟨f, hmf, hsf, hfin.2, by rw [Comp.trace_pure]; exact hj, D, ?_, ?_⟩
  · rw [Comp.law_add, Comp.law_smul, one_smul]
    refine Comp.measure_ext_lintegral fun F hF => ?_
    rw [lintegral_add_measure, Comp.lintegral_law _ hF, Comp.lintegral_law _ hF,
      Comp.lintegral_law _ hF, Comp.ex_pure _ _ _ hF]
    exact split_count (ν := ν) j ((hF.comp measurable_snd).mul hsq)
  · rw [Comp.kinetic_add, Comp.kinetic_smul, ENNReal.coe_one, one_mul, Comp.kinetic_pure]
    unfold Comp.kinetic kin kinOne
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => energy_split_count (partFlow d q (Fin n) i (coord c)) j hm

private lemma real_split {f : (Fin n → Pt d q) → ℂ} (hm : Measurable f) (hs : s.Sym f)
    (hf : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) ≠ ∞) :
    ∃ (hr : RealWave s (fun z => (f z).re)) (hi : RealWave s (fun z => (f z).im)),
      (Comp.pure f hm hs hf).Same (hr.comp.add hi.comp) := by
  have mr : Measurable (fun z => (f z).re) := Complex.measurable_re.comp hm
  have mi := Complex.measurable_im.comp hm
  have he : ∀ z, ‖f z‖ₑ ^ 2 = ‖(f z).re‖ₑ ^ 2 + ‖(f z).im‖ₑ ^ 2 := fun z => by
    rw [enorm_sq_re_im, enorm_ofReal_sq, enorm_ofReal_sq]
  have hfin := hf
  simp_rw [he] at hfin
  rw [lintegral_add_left (mr.eNorm.pow_const 2), ENNReal.add_ne_top] at hfin
  have hr : RealWave s (fun z => (f z).re) := by
    refine ⟨mr, fun π z => ?_, hfin.1⟩
    rcases s.sgn_cases π with hp | hp <;> simp [hs π z, hp]
  have hi : RealWave s (fun z => (f z).im) := by
    refine ⟨mi, fun π z => ?_, hfin.2⟩
    rcases s.sgn_cases π with hp | hp <;> simp [hs π z, hp]
  refine ⟨hr, hi, ?_, ?_⟩
  · have mrc : Measurable fun z => ((f z).re : ℂ) := Complex.measurable_ofReal.comp mr
    rw [Comp.law_add]
    unfold RealWave.comp
    rw [Comp.law_pure, Comp.law_pure, Comp.law_pure,
      ← withDensity_add_left (mrc.eNorm.pow_const 2)]
    congr 1
    ext1 z
    exact enorm_sq_re_im (f z)
  · rw [Comp.kinetic_add]
    unfold RealWave.comp
    rw [Comp.kinetic_pure, Comp.kinetic_pure, Comp.kinetic_pure, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => Flow.energy_re_im _ hm

private lemma normalize {C : Comp d q s n} {v : (Fin n → Pt d q) → ℝ} (hv : RealWave s v)
    (ht : hv.comp.trace ≠ 0) (hp : C.HasPart 1 hv.comp) :
    ∃ (u : (Fin n → Pt d q) → ℝ) (hu : RealWave s u) (ε : ℝ≥0),
      hu.comp.trace = 1 ∧ ε ≠ 0 ∧ C.HasPart ε hu.comp := by
  let ε := hv.comp.trace.toNNReal
  have he : (ε : ℝ≥0∞) = hv.comp.trace := ENNReal.coe_toNNReal hv.comp.trace_ne_top
  have hn : ε ≠ 0 := fun h => ht (by rw [← he, h, ENNReal.coe_zero])
  have hS := hv.const_mul_same ε⁻¹
  refine ⟨_, hv.const_mul (√(ε⁻¹ : ℝ≥0)), ε, ?_, hn, ?_⟩
  · rw [Comp.trace_congr hS.1, Comp.trace_smul, ENNReal.coe_inv hn, he,
      ENNReal.inv_mul_cancel ht hv.comp.trace_ne_top]
  obtain ⟨D, hD⟩ := hp
  refine ⟨D, hD.trans ((Comp.Same.refl D).add (Comp.Same.trans ?_ (hS.smul ε).symm))⟩
  constructor
  · rw [Comp.law_smul, Comp.law_smul, Comp.law_smul, smul_smul, mul_inv_cancel₀ hn]
  · rw [Comp.kinetic_smul, Comp.kinetic_smul, Comp.kinetic_smul, ← mul_assoc,
      ← ENNReal.coe_mul, mul_inv_cancel₀ hn]

end Occupied

/-- A nonzero component of the given minimizer contains a real part in the
sense of equality of the law and kinetic energy. -/
theorem GC.IsMinimizer.exists_real_part (hħ : ħ ≠ 0) (hw : Measurable W)
    (h : Γ.IsMinimizer ħ W) (hsupp : n ∈ Γ.supp) :
    ∃ (v : (Fin n → Pt d q) → ℝ) (hv : RealWave s v) (ε : ℝ≥0),
      hv.comp.trace = 1 ∧ ε ≠ 0 ∧ (Γ n).HasPart ε hv.comp := by
  have hS := h.same_red hħ hw n
  have ht : (Γ n).red.trace ≠ 0 := by rw [← Comp.trace_congr hS.1]; exact hsupp
  obtain ⟨f, hm, hs, hf, ht', hpart⟩ := Occupied.pure_part (Γ n) ht
  obtain ⟨hr, hi, hsplit⟩ := Occupied.real_split hm hs hf
  have hp := hpart.congr hsplit
  have h₀ : ∃ (v : (Fin n → Pt d q) → ℝ) (hv : RealWave s v),
      hv.comp.trace ≠ 0 ∧ (Γ n).red.HasPart 1 hv.comp := by
    by_cases hz : hr.comp.trace = 0
    · refine ⟨_, hi, ?_, hp.of_add_right⟩
      rwa [Comp.trace_congr hsplit.1, Comp.trace_add, hz, zero_add] at ht'
    exact ⟨_, hr, hz, hp.of_add_left⟩
  obtain ⟨v, hv, hv0, hpv⟩ := h₀
  obtain ⟨u, hu, ε, hu1, hε, D, hD⟩ := Occupied.normalize hv hv0 hpv
  exact ⟨u, hu, ε, hu1, hε, D, hS.trans hD⟩

/-- Every sector of positive particle number in the support of a minimizer
provides a normalized real wave in the reference family. -/
theorem GC.IsMinimizer.exists_occupiedReal (hħ : ħ ≠ 0) (hw : Measurable W)
    (h : Γ.IsMinimizer ħ W) (hn : 0 < n) (hsupp : n ∈ Γ.supp) :
    ∃ v : (Fin n → Pt d q) → ℝ, OccupiedReal s ħ W Γ.dens v := by
  obtain ⟨u, hu, ε, hu1, hε, hp⟩ := h.exists_real_part hħ hw hsupp
  exact ⟨u, hn, Γ, hu, ε, h, rfl, hu1, hε, hp⟩

/-- The reference family is nonempty exactly in the positive sectors that
occur in at least one minimizer for the prescribed density. -/
theorem exists_occupiedReal_iff (hħ : ħ ≠ 0) (hw : Measurable W) (ρ : Measure (X d)) :
    (∃ v : (Fin n → Pt d q) → ℝ, OccupiedReal s ħ W ρ v) ↔
      0 < n ∧ ∃ A : GC d q s, A.IsMinimizer ħ W ∧ A.dens = ρ ∧ n ∈ A.supp := by
  constructor
  · rintro ⟨v, hn, A, hv, ε, hA, hd, ht, hε, D, hD⟩
    refine ⟨hn, A, hA, hd, ?_⟩
    change (A n).trace ≠ 0
    rw [Comp.trace_congr hD.1, Comp.trace_add, Comp.trace_smul, ht, mul_one]
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (by simpa using hε : (ε : ℝ≥0∞) ≠ 0))
      le_add_self)
  · rintro ⟨hn, A, hA, rfl, hsupp⟩
    exact hA.exists_occupiedReal hħ hw hn hsupp

end GCOT
