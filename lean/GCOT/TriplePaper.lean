import GCOT.TripleLocal
import GCOT.TripleCoulomb
import GCOT.TripleUpper
import GCOT.TripleBound

/-!
# Theorem 3.21 and the Coulomb ball corollary

Choose the gap bound and the three-particle test using only the restricted
density, the interaction and the particle cutoff. Locality of the gap allows
the same test and coefficient for all minimizers with that local density,
including minimizers of different statistics.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Pointwise

namespace GCOT.GC.IsMinimizer

variable {s : Stat} {Γ : GC 3 1 s} {ħ R : ℝ} {w : X 3 → ℝ≥0∞}
    {ρ : X 3 → ℝ} {z : X 3}

/-- Theorem 3.21, uniform over minimizers sharing the local density and a
common particle cutoff. The open set need not be connected if its gap is positive. -/
theorem linear_excess_uniform (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    {N : ℕ} (hN : 2 ≤ N) {B : Set (X 3)} (hB : IsOpen B) (hne : B.Nonempty)
    (hac : volume.restrict B ≪ Γ.dens.restrict B) (hgap : 0 < gap Γ.sqrtD B)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hwB : ¬ ∃ C, ∀ᵐ z, z ∈ B - B → w z = C)
    (hD : dirD w Γ.dens Γ.dens ≠ ∞)
    (hω : Linear.interactionMoment (Γ.dens.restrict B) w ≠ ∞) :
    ∃ c : ℝ, 0 < c ∧ ∀ {s' : Stat} (Λ : GC 3 1 s'), Λ.IsMinimizer ħ w →
      Λ.dens.restrict B = Γ.dens.restrict B → dirD w Λ.dens Λ.dens ≠ ∞ →
      (∀ n ∈ Λ.supp, n ≤ N) →
      ENNReal.ofReal c * Λ.pairS (B ×ˢ B) ≤ ∫⁻ x in B, Λ.theta x := by
  let ν := Γ.dens.restrict B
  have : IsFiniteMeasure Γ.dens := ⟨h.dens_fin.lt_top⟩
  have hfin : ∫⁻ p, w (p.1 - p.2) ∂ν.prod ν ≠ ∞ := by
    have hm : Measurable (fun p : X 3 × X 3 => w (p.1 - p.2)) :=
      hw.comp (measurable_fst.sub measurable_snd)
    rw [lintegral_prod _ hm.aemeasurable]
    exact ne_top_of_le_ne_top hD (lintegral_mono' Measure.restrict_le_self fun _ =>
      setLIntegral_le_lintegral _ _)
  obtain ⟨γ,hγ,hγ'⟩ : ∃ γ : ℝ, 0 < γ ∧ ENNReal.ofReal γ ≤ gap Γ.sqrtD B := by
    by_cases ht : gap Γ.sqrtD B = ∞
    · exact ⟨1,one_pos,ht.symm ▸ le_top⟩
    · exact ⟨_,ENNReal.toReal_pos hgap.ne' ht,(ENNReal.ofReal_toReal ht).le⟩
  obtain ⟨t,ψ,χ,ht⟩ := Linear.exists_test_data hγ hN hB hne
    (ae_restrict_mem hB.measurableSet) hac hw hwe hwB hfin hω
  have hr : Linear.Realizes t B w t.γ ψ χ := ht.gap.symm ▸ ht
  have hg : ENNReal.ofReal t.γ ≤ gap Γ.sqrtD B := ht.gap.symm ▸ hγ'
  obtain ⟨hψ,hχ⟩ := Triple.bl_tests ht
  have ht₃ : BL (Triple.test3 ψ χ) := Swap.triple_bl _ _ hψ hχ
  obtain ⟨L,hl⟩ := ht₃.1
  refine ⟨_, Triple.coef_pos t ħ L, fun Λ hΛ he hD' hs => ?_⟩
  have heq := GC.gap_local (hΛ.kinetic_ne_top hħ) hΛ.dens_fin
    (h.kinetic_ne_top hħ) h.dens_fin hB.measurableSet he
  exact Triple.local_bound hΛ hħ hw hwe hD' hB.measurableSet he hac hs hr (hg.trans_eq heq.symm) hl

/-- The linear lower bound on the kinetic excess for one minimizer with
continuous density positive on the open set, as in Theorem 3.21. -/
theorem linear_excess (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    {N : ℕ} (hN : 2 ≤ N) (hs : ∀ n ∈ Γ.supp, n ≤ N)
    {B : Set (X 3)} (hB : IsOpen B) (hne : B.Nonempty)
    (hρ : Continuous ρ) (hd : Γ.dens = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hp : ∀ x ∈ B, 0 < ρ x) (hgap : 0 < gap Γ.sqrtD B)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hwB : ¬ ∃ C, ∀ᵐ z, z ∈ B - B → w z = C)
    (hD : dirD w Γ.dens Γ.dens ≠ ∞)
    (hω : Linear.interactionMoment (Γ.dens.restrict B) w ≠ ∞) :
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c * Γ.pairS (B ×ˢ B) ≤ ∫⁻ x in B, Γ.theta x := by
  have hac : volume.restrict B ≪ Γ.dens.restrict B := by
    rw [hd, restrict_withDensity hB.measurableSet]
    refine withDensity_absolutelyContinuous' hρ.measurable.ennreal_ofReal.aemeasurable ?_
    filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
    exact (ENNReal.ofReal_pos.mpr (hp x hx)).ne'
  obtain ⟨c,hc,hc'⟩ := h.linear_excess_uniform hħ hN hB hne hac hgap hw hwe hwB hD hω
  exact ⟨c,hc,hc' Γ h rfl hD hs⟩

/-- One positive coefficient works for all Coulomb minimizers of a given
continuous density on a ball whose closure lies in the positivity set. -/
theorem linear_excess_coulomb_ball (h : Γ.IsMinimizer ħ coul) (hħ : 0 < ħ)
    (hρ : Continuous ρ) (hd : Γ.dens = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hR : 0 < R) (hp : ∀ x ∈ Metric.closedBall z R, 0 < ρ x) :
    let B := Metric.ball z R
    ∃ c : ℝ, 0 < c ∧ ∀ {s' : Stat} (Λ : GC 3 1 s'), Λ.IsMinimizer ħ coul → Λ.dens = Γ.dens →
      ENNReal.ofReal c * Λ.pairS (B ×ˢ B) ≤ ∫⁻ x in B, Λ.theta x :=
  h.linear_excess_coulomb_ball_of_uniform hħ hρ hd hR hp
    (h.linear_excess_uniform hħ.ne' (N := max 2 (coulombCutoff ħ Γ.dens))
      (le_max_left _ _) (B := Metric.ball z R))

/-- Both sides of the ball estimate following Theorem 3.21, with common
constants for bosonic and fermionic Coulomb minimizers at the same density. -/
theorem exc_ball_coulomb (h : Γ.IsMinimizer ħ coul) (hħ : 0 < ħ)
    (hρ : Continuous ρ) (hd : Γ.dens = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hR : 0 < R) (hp : ∀ x ∈ Metric.closedBall z R, 0 < ρ x) :
    let B := Metric.ball z R
    ∃ c : ℝ, 0 < c ∧ ∃ r > 0,
      let C := Γ.Bdiag ħ coul r (1 / 2) Stat.fermion.bThree / ENNReal.ofReal (ħ ^ 2) +
        ENNReal.ofReal (1 / R ^ 2)
      C ≠ ∞ ∧ ∀ {s' : Stat} (Λ : GC 3 1 s'), Λ.IsMinimizer ħ coul → Λ.dens = Γ.dens →
        ENNReal.ofReal c * max (2 * Λ.collisionProb B) (Λ.dens B * Λ.dens B - Λ.dens B) ≤
          (∫⁻ x in B, Λ.theta x) ∧
        (∫⁻ x in B, Λ.theta x) ≤ C * Λ.dens (Metric.ball z (2 * R)) :=
  h.exc_ball_coulomb_of_linear hħ z hR (h.linear_excess_coulomb_ball hħ hρ hd hR hp)

end GCOT.GC.IsMinimizer
