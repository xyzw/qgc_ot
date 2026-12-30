import GCOT.BallGap
import GCOT.LinearEstimatesTests
import GCOT.Consequences

/-!
# The test functions and coefficient for a Coulomb ball

The density, the ball and ħ determine a common cutoff and admissible test
data for all minimizers. The only conditional step in the resulting bound
is the application of the swap estimates to a minimizer.
-/

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

namespace GCOT

/-- Every level set of a Riesz potential is contained in a null sphere. -/
lemma riesz_nonconstant {d : ℕ} [NeZero d] {e : ℝ} (he : 0 < e)
    {B : Set (X d)} (hB : IsOpen B) (hne : B.Nonempty) :
    ¬ ∃ C, ∀ᵐ z, z ∈ B - B → riesz d e z = C := by
  rintro ⟨C,hC⟩
  have hnull := (volume : Measure (X d)).addHaar_sphere 0 (C ^ (-e)⁻¹).toReal
  apply (hB.sub_left.measure_pos volume (hne.sub hne)).ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hC, measure_eq_zero_iff_ae_notMem.mp hnull] with z hz hzs hzB
  apply hzs
  rw [Metric.mem_sphere, dist_zero_right, ← hz hzB, riesz,
    ENNReal.rpow_rpow_inv (neg_ne_zero.mpr he.ne'), toReal_eNorm]

namespace Linear

variable {ħ R : ℝ} {ρ : X 3 → ℝ} {z : X 3} {s : Stat} {Γ : GC 3 1 s}

/-- The coefficient and the two tests in `rmk:exc_constant` exist for the Coulomb
problem on every ball whose closure lies in the positivity set. The cutoff is
at least two so that the same statement covers the zero-pair case. -/
theorem coulomb_ball_tests (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul)
    (hρ : Continuous ρ) (hd : Γ.dens = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hR : 0 < R) (hp : ∀ x ∈ Metric.closedBall z R, 0 < ρ x) :
    let B := Metric.ball z R
    let ν := Γ.dens.restrict B
    let N := max 2 (coulombCutoff ħ Γ.dens)
    ∃ (t : Tests (ν.real univ) N) (ψ χ : X 3 → ℝ),
      Realizes t B coul t.γ ψ χ ∧ 0 < t.coeff ħ ∧
      ∀ {s' : Stat} (Λ : GC 3 1 s'), Λ.IsMinimizer ħ coul → Λ.dens = Γ.dens →
        ENNReal.ofReal t.γ ≤ gap Λ.sqrtD B ∧ (∀ n ∈ Λ.supp, n ≤ N) ∧
        (SwapEstimates t ħ (Λ.orderedPairs B).toReal (∫⁻ x in B, Λ.theta x).toReal →
          ENNReal.ofReal (t.coeff ħ) * Λ.orderedPairs B ≤ ∫⁻ x in B, Λ.theta x) := by
  intro B ν N
  have : IsFiniteMeasure Γ.dens := ⟨h.dens_fin.lt_top⟩
  have hB : IsOpen B := Metric.isOpen_ball
  have hne : B.Nonempty := ⟨z, Metric.mem_ball_self hR⟩
  have hac : volume.restrict B ≪ ν := by
    unfold ν
    rw [hd, restrict_withDensity hB.measurableSet]
    refine withDensity_absolutelyContinuous' hρ.measurable.ennreal_ofReal.aemeasurable ?_
    filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
    exact (ENNReal.ofReal_pos.mpr (hp x (Metric.ball_subset_closedBall hx))).ne'
  have hw : ¬ ∃ C, ∀ᵐ z, z ∈ B - B → coul z = C := by
    rw [← riesz_one]
    exact riesz_nonconstant one_pos hB hne
  have hfin : ∫⁻ p, coul (p.1 - p.2) ∂ν.prod ν ≠ ∞ := by
    have hm : Measurable (fun p : X 3 × X 3 => coul (p.1 - p.2)) :=
      measurable_coul.comp (by fun_prop)
    rw [lintegral_prod _ hm.aemeasurable]
    refine ne_top_of_le_ne_top (GC.coulD_dens_ne_top (h.coulSup_ne_top hħ (by decide)) h.dens_fin) ?_
    exact lintegral_mono' Measure.restrict_le_self fun _ => setLIntegral_le_lintegral _ _
  have hω : interactionMoment ν coul ≠ ∞ :=
    ((Γ.sqrtDens (h.kinetic_ne_top hħ.ne') h.dens_fin).omegaSq_le B).2
  obtain ⟨γ,hγ,hγ',hg⟩ := ball_gap_continuous hρ hR hp
  obtain ⟨t,ψ,χ,ht⟩ := exists_test_data (ENNReal.toReal_pos hγ.ne' hγ')
    (show 2 ≤ N from le_max_left _ _) hB hne (ae_restrict_mem hB.measurableSet)
    hac measurable_coul coul_neg hw hfin hω
  refine ⟨t,ψ,χ,ht.gap.symm ▸ ht, t.coeff_pos ħ, fun Λ hΛ he => ?_⟩
  have hN : ∀ n ∈ Λ.supp, n ≤ N :=
    fun _ hn => (coulombCutoff_bound hħ hΛ he hn).trans (le_max_right _ _)
  refine ⟨?_, hN, fun e => ?_⟩
  · rw [ht.gap, ENNReal.ofReal_toReal hγ']
    exact hg Λ (hΛ.kinetic_ne_top hħ.ne') hΛ.dens_fin (he.trans hd)
  · exact e.linear_ennreal (Λ.orderedPairs_ne_top B hΛ.tot_eq hN)

end Linear
end GCOT

