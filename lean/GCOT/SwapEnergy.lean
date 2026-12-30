import GCOT.SwapCross
import GCOT.SwapDensity

/-!
# The energy of a linear perturbation in Theorem C.1

The kinetic term uses the library's difference quotient derivatives. The energy
is doubled so that the interaction is a sum over ordered pairs.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace GCOT.Swap

variable {ι P : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace P] {μ : Measure P}
    [SFinite μ] {d q : ℕ} {f g h : P × (ι → Pt d q) → ℂ}

/-- Finite kinetic form domain with measurable representatives. -/
structure Regular (μ : Measure P) [SFinite μ] (f : P × (ι → Pt d q) → ℂ) : Prop where
  meas : Measurable f
  sq : mass μ f ≠ ∞
  kin : GCOT.kin μ f ≠ ∞

lemma Regular.reg (hf : Regular μ f) (i : ι) (c : Fin d) : (shift μ q i c).Reg f :=
  kinOne_reg μ hf.meas hf.sq i ((ENNReal.sum_ne_top.mp hf.kin) i (Finset.mem_univ _)) c

lemma regular_of_axes (hf : Measurable f) (hm : mass μ f ≠ ∞)
    (hr : ∀ i c, (shift μ q i c).Reg f) : Regular μ f :=
  ⟨hf, hm, ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun c _ => (hr i c).en⟩

lemma Regular.perm (hf : Regular μ f) (π : Equiv.Perm ι) :
    Regular μ (fun z => f (z.1, z.2 ∘ π)) := by
  refine ⟨measurable_comp_perm hf.meas π, ?_, (kin_comp_perm μ hf.meas π).trans_ne hf.kin⟩
  have hp := (MeasurePreserving.id μ).prod (measurePreserving_relabel (d := d) (q := q) π)
  exact (hp.lintegral_comp (hf.meas.eNorm.pow_const 2)).trans_ne hf.sq

lemma Regular.perturb (hf : Regular μ f) (hg : Regular μ g) (t : ℝ) :
    Regular μ (fun z => f z + t • g z) := by
  have hfin := weighted_fin (ν := μ.prod (confMeas d q ι)) (O := fun _ => 1)
    measurable_const hf.meas (g := g) (by simpa [mass] using hf.sq)
    (by simpa [mass] using hg.sq) t
  refine regular_of_axes (hf.meas.add ((measurable_const (a := t)).smul hg.meas))
    (by simpa [mass] using hfin) ?_
  exact fun i c => (hf.reg i c).add ((BL.const t).reg μ i c (hg.reg i c))

lemma Regular.deriv_perturb (hf : Regular μ f) (hg : Regular μ g) (t : ℝ) (i : ι) (c : Fin d) :
    ∀ᵐ z ∂μ.prod (confMeas d q ι), (shift μ q i c).deriv (fun z => f z + t • g z) z =
      (shift μ q i c).deriv f z + t • (shift μ q i c).deriv g z := by
  have hr : (shift μ q i c).Reg (fun z => t • g z) := (BL.const t).reg μ i c (hg.reg i c)
  filter_upwards [(hf.reg i c).deriv_add hr, (hg.reg i c).deriv_smul (G := fun _ => t) hr]
    with z hz hz'
  simpa using hz.trans (congrArg ((shift μ q i c).deriv f z + ·) (hz' 0 (hasDerivAt_const 0 t)))

lemma Regular.kin_real (hf : Regular μ f) :
    (GCOT.kin μ f).toReal = ∑ i, ∑ c : Fin d, ((shift μ q i c).energy f).toReal := by
  rw [GCOT.kin, ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hf.kin)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_sum (fun c _ => (hf.reg i c).en)

lemma Regular.kin_expansion (hf : Regular μ f) (hg : Regular μ g) (t : ℝ) :
    (GCOT.kin μ (fun z => f z + t • g z)).toReal =
      (GCOT.kin μ f).toReal + 2*t*kinCross μ f g + t^2*(GCOT.kin μ g).toReal := by
  rw [(hf.perturb hg t).kin_real, hf.kin_real, hg.kin_real, kinCross]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  let τ := shift μ q i c
  have h₁ : ∫⁻ z, (1 : ℝ≥0∞) * ‖τ.deriv f z‖ₑ ^ 2 ∂μ.prod (confMeas d q ι) ≠ ∞ := by
    simp only [one_mul]; exact (hf.reg i c).lintegral_deriv.trans_ne (hf.reg i c).en
  have h₂ : ∫⁻ z, (1 : ℝ≥0∞) * ‖τ.deriv g z‖ₑ ^ 2 ∂μ.prod (confMeas d q ι) ≠ ∞ := by
    simp only [one_mul]; exact (hg.reg i c).lintegral_deriv.trans_ne (hg.reg i c).en
  have hh := (weighted_expansion (O := fun _ => 1) measurable_const
    (τ.measurable_deriv f) (τ.measurable_deriv g) h₁ h₂ t).2
  simp only [one_mul, ENNReal.toReal_one] at hh
  rw [← ((hf.perturb hg t).reg i c).lintegral_deriv, ← (hf.reg i c).lintegral_deriv,
    ← (hg.reg i c).lintegral_deriv]
  refine Eq.trans (congrArg ENNReal.toReal (lintegral_congr_ae ?_)) hh
  filter_upwards [hf.deriv_perturb hg t i c] with z hz
  rw [hz]

/-- The permutation relabels all gradient coordinates at once. -/
lemma kinCross_perm (μ : Measure P) [SFinite μ] (hf : Measurable f) (hm : mass μ f ≠ ∞)
    (hk : kin μ f ≠ ∞) (hg : Measurable g) (hn : mass μ g ≠ ∞) (hl : kin μ g ≠ ∞)
    (π : Equiv.Perm ι) :
    kinCross μ (fun z => f (z.1, z.2 ∘ π)) (fun z => g (z.1, z.2 ∘ π)) = kinCross μ f g := by
  have hu : Regular μ f := ⟨hf,hm,hk⟩
  have hv : Regular μ g := ⟨hg,hn,hl⟩
  have h := (hu.perm π).kin_expansion (hv.perm π) 1
  rw [kin_comp_perm μ hf π, kin_comp_perm μ hg π,
    kin_comp_perm μ (hu.perturb hv 1).meas π] at h
  linarith only [h, hu.kin_expansion hv 1]

lemma Regular.term {n m : ℕ} {u : P × (Fin n ⊕ Fin m → Pt d q) → ℂ}
    {a : Family d n m} (hu : Regular μ u) (ha : ∀ i, BL (a i)) (i : Fin n × Fin m) :
    Regular μ (Swap.term a i u) := by
  obtain ⟨M,hM⟩ := (ha i).2
  refine regular_of_axes (measurable_term ha hu.meas i) ?_ ?_
  · rw [mass_eq_expect]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((mass_eq_expect μ u).symm.trans_ne hu.sq))
      (expect_term_le μ hu.meas i hM measurable_one (fun _ => rfl))
  · intro j c
    unfold Swap.term
    simpa only [Complex.real_smul] using
      (ha i).reg μ j c ((hu.perm (exchange i)).reg j c)

end GCOT.Swap
end
