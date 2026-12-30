import GCOT.PaperDiagonal
import GCOT.LinearCoulomb
import GCOT.LinearEstimatesTests
import GCOT.Consequences

/-!
# Local bounds on the kinetic excess at the end of Section 3.6

The pair measure counts ordered pairs. A local lower bound in terms of this
measure gives the lower half of the estimate for balls. For spinless fermions
the exclusion principle supplies the lower bound.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GCOT

variable {d q n : ℕ} {s : Stat}

private lemma count_ordered_pairs (B : Set (X d)) (z : Fin n → Pt d q) :
    (∑ i, ∑ j ∈ Finset.univ.erase i,
      (B ×ˢ B).indicator (fun _ => (1 : ℝ≥0∞)) ((z i).1, (z j).1)) =
      ((numIn B z * (numIn B z - 1) : ℕ) : ℝ≥0∞) := by
  classical
  let S := Finset.univ.filter fun i => (z i).1 ∈ B
  have row (i : Fin n) :
      (∑ j ∈ Finset.univ.erase i,
        (B ×ˢ B).indicator (fun _ => (1 : ℝ≥0∞)) ((z i).1, (z j).1)) =
        if (z i).1 ∈ B then ((S.card - 1 : ℕ) : ℝ≥0∞) else 0 := by
    by_cases hi : (z i).1 ∈ B
    · have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [ite_eq_left hi, ← Finset.card_erase_of_mem hmem]
      unfold S
      rw [← Finset.filter_erase, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : (z j).1 ∈ B <;> simp [hi, hj]
    · simp [hi]
  simp_rw [row]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
  rfl

/-- Integrating the pair density over `B × B` gives the expected number of ordered
pairs in `B`, including when the expectation is infinite. -/
theorem GC.pairS_prod_self (Γ : GC d q s) {B : Set (X d)} (hB : MeasurableSet B) :
    Γ.pairS (B ×ˢ B) = Γ.orderedPairs B := by
  rw [GC.pairS, Measure.sum_apply _ (hB.prod hB)]
  refine tsum_congr fun n => ?_
  rw [← lintegral_indicator_one (hB.prod hB),
    (Γ n).lintegral_pair (measurable_one.indicator (hB.prod hB))]
  exact congrArg (Γ n).ex (funext (count_ordered_pairs B))

variable {ħ r R κ : ℝ} {w : X 3 → ℝ≥0∞} {Γ : GC 3 1 s}

open scoped Pointwise in
/-- The specific coefficient of `rmk:exc_constant`, conditional on the swap
estimates for admissible tests. For the full existence and uniformity statements
of Theorem 3.21 see `GC.IsMinimizer.linear_excess` and
`GC.IsMinimizer.linear_excess_uniform` in `GCOT.TriplePaper`. -/
theorem GC.IsMinimizer.linear_excess_three (h : Γ.IsMinimizer ħ w)
    {N : ℕ} (hN : 2 ≤ N) (hs : ∀ n ∈ Γ.supp, n ≤ N)
    {B : Set (X 3)} (hB : IsOpen B) (hne : B.Nonempty)
    {ρ : X 3 → ℝ} (hρ : Continuous ρ)
    (hd : Γ.dens = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hp : ∀ x ∈ B, 0 < ρ x) (hgap : 0 < gap Γ.sqrtD B)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hwB : ¬ ∃ C, ∀ᵐ z, z ∈ B - B → w z = C)
    (hD : dirD w Γ.dens Γ.dens ≠ ∞)
    (hω : Linear.interactionMoment (Γ.dens.restrict B) w ≠ ∞)
    (hswap : ∀ (t : Linear.Tests ((Γ.dens.restrict B).real univ) N) (ψ χ : X 3 → ℝ),
      Linear.Realizes t B w t.γ ψ χ → ENNReal.ofReal t.γ ≤ gap Γ.sqrtD B →
      Nonempty (Linear.SwapEstimates t ħ (Γ.orderedPairs B).toReal
        (∫⁻ x in B, Γ.theta x).toReal)) :
    ∃ (t : Linear.Tests ((Γ.dens.restrict B).real univ) N) (ψ χ : X 3 → ℝ),
      Linear.Realizes t B w t.γ ψ χ ∧ ENNReal.ofReal t.γ ≤ gap Γ.sqrtD B ∧
      0 < t.coeff ħ ∧ ENNReal.ofReal (t.coeff ħ) * Γ.pairS (B ×ˢ B) ≤ ∫⁻ x in B, Γ.theta x := by
  let ν := Γ.dens.restrict B
  have : IsFiniteMeasure Γ.dens := ⟨h.dens_fin.lt_top⟩
  have hac : volume.restrict B ≪ ν := by
    unfold ν
    rw [hd, restrict_withDensity hB.measurableSet]
    refine withDensity_absolutelyContinuous' hρ.measurable.ennreal_ofReal.aemeasurable ?_
    filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
    exact (ENNReal.ofReal_pos.mpr (hp x hx)).ne'
  have hfin : ∫⁻ p, w (p.1 - p.2) ∂ν.prod ν ≠ ∞ := by
    have hm : Measurable (fun p : X 3 × X 3 => w (p.1 - p.2)) :=
      hw.comp (measurable_fst.sub measurable_snd)
    rw [lintegral_prod _ hm.aemeasurable]
    exact ne_top_of_le_ne_top hD (lintegral_mono' Measure.restrict_le_self fun _ =>
      setLIntegral_le_lintegral _ _)
  obtain ⟨γ,hγ,hγ'⟩ : ∃ γ : ℝ, 0 < γ ∧ ENNReal.ofReal γ ≤ gap Γ.sqrtD B := by
    by_cases ht : gap Γ.sqrtD B = ∞
    · exact ⟨1, one_pos, ht.symm ▸ le_top⟩
    · exact ⟨_, ENNReal.toReal_pos hgap.ne' ht, (ENNReal.ofReal_toReal ht).le⟩
  obtain ⟨t,ψ,χ,ht⟩ := Linear.exists_test_data hγ hN hB hne
    (ae_restrict_mem hB.measurableSet) hac hw hwe hwB hfin hω
  have hr : Linear.Realizes t B w t.γ ψ χ := ht.gap.symm ▸ ht
  have hg : ENNReal.ofReal t.γ ≤ gap Γ.sqrtD B := ht.gap.symm ▸ hγ'
  obtain ⟨e⟩ := hswap t ψ χ hr hg
  refine ⟨t,ψ,χ,hr,hg,t.coeff_pos ħ,?_⟩
  rw [Γ.pairS_prod_self hB.measurableSet]
  exact e.linear_ennreal (Γ.orderedPairs_ne_top B h.tot_eq hs)

/-- A single finite constant controls the kinetic excess and the pair integral
in every normalized Riesz sector. The estimate itself needs no upper bound
on the exponent. The range `s ≤ 2` is used for finite particle-number support. -/
theorem riesz_excess_three {e : ℝ} (he : 0 < e) (hħ : ħ ≠ 0)
    (h : Γ.IsMinimizer ħ (riesz 3 e)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n ∈ Γ.supp,
      ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, Γ.thetaN n x) +
        (∫⁻ p, riesz 3 e (p.1 - p.2) ∂Γ.npair n) ≤ C * n := by
  have : IsFiniteMeasure Γ.dens := ⟨lt_top_iff_ne_top.mpr h.dens_fin⟩
  obtain ⟨r,hr,hρ⟩ := exists_small_balls Γ.dens_ac (ε := ENNReal.ofReal (1 / 2)) (by simp)
  have hκ : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨_, GC.Cdiag_ne_top h (supW_riesz_ne_top he hr) hκ, fun n hn => ?_⟩
  have H := exc_diagonal_sector_three hħ (measurable_riesz e) (riesz_neg e) h hr
    (by norm_num) hκ hρ (BL.const 1) hn
  simpa only [one_pow, ENNReal.ofReal_one, one_mul, fderiv_const_apply, enorm_zero_clm,
    mul_zero, add_zero, lintegral_const, GC.ndens_univ hn] using H

/-- The two-sided estimate on a ball, given the lower bound of `thm:exc_linear`.
The subtraction of the local mass is truncated at zero in `ℝ≥0∞`. -/
theorem exc_ball_three (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (h : Γ.IsMinimizer ħ w) (hr : 0 < r) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ)
    (z : X 3) (hR : 0 < R) {c : ℝ≥0∞}
    (hl : c * Γ.pairS (Metric.ball z R ×ˢ Metric.ball z R) ≤ ∫⁻ x in Metric.ball z R, Γ.theta x) :
    let B := Metric.ball z R
    c * max (2 * Γ.collisionProb B) (Γ.dens B * Γ.dens B - Γ.dens B) ≤ (∫⁻ x in B, Γ.theta x) ∧
      (∫⁻ x in B, Γ.theta x) ≤ (Γ.Cdiag ħ w r κ / ENNReal.ofReal (ħ ^ 2) +
        ENNReal.ofReal (1 / R ^ 2)) * Γ.dens (Metric.ball z (2 * R)) := by
  rw [Γ.pairS_prod_self measurableSet_ball] at hl
  constructor
  · exact Γ.linear_excess_consequences measurableSet_ball h.tot_eq
      (ne_top_of_le_ne_top h.dens_fin (measure_mono (subset_univ _))) hl
  · refine (exc_speed hħ hw hwe h hr hκ0 hκ hρ z hR).trans ?_
    gcongr
    exact GC.Bdiag_le_Cdiag

/-- Spinless fermions with a particle cutoff satisfy both bounds by local exclusion. -/
theorem exc_ball_fermion_three {Λ : GC 3 1 .fermion} (hħ : ħ ≠ 0) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (h : Λ.IsMinimizer ħ w) (hr : 0 < r) (hκ0 : 0 ≤ κ)
    (hκ : κ < 1) (hρ : ∀ x, Λ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ)
    {N : ℕ} (hN : 0 < N) (hs : ∀ n ∈ Λ.supp, n ≤ N) (z : X 3) (hR : 0 < R) :
    let B := Metric.ball z R
    gap Λ.sqrtD B / N * max (2 * Λ.collisionProb B) (Λ.dens B * Λ.dens B - Λ.dens B) ≤
      (∫⁻ x in B, Λ.theta x) ∧
      (∫⁻ x in B, Λ.theta x) ≤ (Λ.Cdiag ħ w r κ / ENNReal.ofReal (ħ ^ 2) +
        ENNReal.ofReal (1 / R ^ 2)) * Λ.dens (Metric.ball z (2 * R)) := by
  refine exc_ball_three hħ hw hwe h hr hκ0 hκ hρ z hR ?_
  rw [Λ.pairS_prod_self measurableSet_ball]
  exact Λ.linear_excess_fermion (h.kinetic_ne_top hħ) h.dens_fin measurableSet_ball hN hs

/-- For a spinless Coulomb minimizer one concentration radius and one particle
cutoff suffice for every ball. -/
theorem exc_ball_fermion_coulomb {Λ : GC 3 1 .fermion} (hħ : 0 < ħ) (h : Λ.IsMinimizer ħ coul) :
    ∃ r > 0, Λ.Cdiag ħ coul r (1 / 2) ≠ ∞ ∧ ∀ (z : X 3) (R : ℝ), 0 < R →
      let B := Metric.ball z R
      gap Λ.sqrtD B / coulombCutoff ħ Λ.dens *
        max (2 * Λ.collisionProb B) (Λ.dens B * Λ.dens B - Λ.dens B) ≤ (∫⁻ x in B, Λ.theta x) ∧
        (∫⁻ x in B, Λ.theta x) ≤ (Λ.Cdiag ħ coul r (1 / 2) / ENNReal.ofReal (ħ ^ 2) +
          ENNReal.ofReal (1 / R ^ 2)) * Λ.dens (Metric.ball z (2 * R)) := by
  have : IsFiniteMeasure Λ.dens := ⟨lt_top_iff_ne_top.mpr h.dens_fin⟩
  obtain ⟨r, hr, hρ⟩ := exists_small_balls Λ.dens_ac (ε := ENNReal.ofReal (1 / 2)) (by simp)
  have hκ : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨r, hr, GC.Cdiag_ne_top h (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (supW_coul_le hr)) hκ,
    fun z R hR => ?_⟩
  exact exc_ball_fermion_three hħ.ne' measurable_coul coul_neg h hr (by norm_num) hκ hρ
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (fun _ hn => coulombCutoff_bound hħ h rfl hn) z hR

end GCOT
