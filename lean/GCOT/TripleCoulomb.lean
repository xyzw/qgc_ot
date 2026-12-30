import GCOT.CoulombTests
import GCOT.PaperExcess

/-!
# Uniform linear excess on a Coulomb ball

Positivity on the closed ball supplies a weighted gap and local equivalence to
Lebesgue measure. Coulomb support and moment estimates give the remaining
hypotheses of the uniform linear bound. The larger of the two diagonal constants
also yields one common upper bound for bosons and fermions.
-/

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

namespace GCOT.GC.IsMinimizer

variable {ħ R : ℝ} {ρ : X 3 → ℝ} {z : X 3} {s : Stat} {Γ : GC 3 1 s}

/-- Specialize the uniform bound to a ball in the positivity set of a continuous density. -/
theorem linear_excess_coulomb_ball_of_uniform (h : Γ.IsMinimizer ħ coul) (hħ : 0 < ħ)
    (hρ : Continuous ρ) (hd : Γ.dens = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hR : 0 < R) (hp : ∀ x ∈ Metric.closedBall z R, 0 < ρ x)
    (hmain : let B := Metric.ball z R
             let N := max 2 (coulombCutoff ħ Γ.dens)
             IsOpen B → B.Nonempty → volume.restrict B ≪ Γ.dens.restrict B →
             0 < gap Γ.sqrtD B → Measurable (coul (d := 3)) →
             (∀ x : X 3, coul (-x) = coul x) →
             (¬ ∃ C, ∀ᵐ x, x ∈ B - B → coul x = C) →
             dirD coul Γ.dens Γ.dens ≠ ∞ →
             Linear.interactionMoment (Γ.dens.restrict B) coul ≠ ∞ →
             ∃ c : ℝ, 0 < c ∧ ∀ {s' : Stat} (Λ : GC 3 1 s'), Λ.IsMinimizer ħ coul →
               Λ.dens.restrict B = Γ.dens.restrict B → dirD coul Λ.dens Λ.dens ≠ ∞ →
               (∀ n ∈ Λ.supp, n ≤ N) →
               ENNReal.ofReal c * Λ.pairS (B ×ˢ B) ≤ ∫⁻ x in B, Λ.theta x) :
    let B := Metric.ball z R
    ∃ c : ℝ, 0 < c ∧ ∀ {s' : Stat} (Λ : GC 3 1 s'), Λ.IsMinimizer ħ coul → Λ.dens = Γ.dens →
      ENNReal.ofReal c * Λ.pairS (B ×ˢ B) ≤ ∫⁻ x in B, Λ.theta x := by
  intro B
  have hB : IsOpen B := Metric.isOpen_ball
  have hne : B.Nonempty := ⟨z, Metric.mem_ball_self hR⟩
  have hac : volume.restrict B ≪ Γ.dens.restrict B := by
    rw [hd, restrict_withDensity hB.measurableSet]
    refine withDensity_absolutelyContinuous' hρ.measurable.ennreal_ofReal.aemeasurable ?_
    filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
    exact (ENNReal.ofReal_pos.mpr (hp x (Metric.ball_subset_closedBall hx))).ne'
  obtain ⟨γ,hγ,_,hg⟩ := ball_gap_continuous hρ hR hp
  have hgap : 0 < gap Γ.sqrtD B := hγ.trans_le (hg Γ (h.kinetic_ne_top hħ.ne') h.dens_fin hd)
  have hw : ¬ ∃ C, ∀ᵐ x, x ∈ B - B → coul x = C := by
    rw [← riesz_one]
    exact riesz_nonconstant one_pos hB hne
  have hD : dirD coul Γ.dens Γ.dens ≠ ∞ :=
    GC.coulD_dens_ne_top (h.coulSup_ne_top hħ (by decide)) h.dens_fin
  have hω : Linear.interactionMoment (Γ.dens.restrict B) coul ≠ ∞ :=
    ((Γ.sqrtDens (h.kinetic_ne_top hħ.ne') h.dens_fin).omegaSq_le B).2
  obtain ⟨c,hc,hl⟩ := hmain hB hne hac hgap measurable_coul coul_neg hw hD hω
  refine ⟨c,hc,fun Λ hΛ he => hl Λ hΛ (by rw [he]) (by rw [he]; exact hD) ?_⟩
  exact fun _ hn => (coulombCutoff_bound hħ hΛ he hn).trans (le_max_right _ _)

/-- A uniform linear pair estimate implies two-sided control with one common
concentration radius and a finite coefficient for both statistics. -/
theorem exc_ball_coulomb_of_linear (h : Γ.IsMinimizer ħ coul) (hħ : 0 < ħ)
    (z : X 3) (hR : 0 < R)
    (hl : let B := Metric.ball z R
          ∃ c : ℝ, 0 < c ∧ ∀ {s' : Stat} (Λ : GC 3 1 s'), Λ.IsMinimizer ħ coul → Λ.dens = Γ.dens →
            ENNReal.ofReal c * Λ.pairS (B ×ˢ B) ≤ ∫⁻ x in B, Λ.theta x) :
    let B := Metric.ball z R
    ∃ c : ℝ, 0 < c ∧ ∃ r > 0,
      let C := Γ.Bdiag ħ coul r (1 / 2) Stat.fermion.bThree / ENNReal.ofReal (ħ ^ 2) +
        ENNReal.ofReal (1 / R ^ 2)
      C ≠ ∞ ∧ ∀ {s' : Stat} (Λ : GC 3 1 s'), Λ.IsMinimizer ħ coul → Λ.dens = Γ.dens →
        ENNReal.ofReal c * max (2 * Λ.collisionProb B) (Λ.dens B * Λ.dens B - Λ.dens B) ≤
          (∫⁻ x in B, Λ.theta x) ∧
        (∫⁻ x in B, Λ.theta x) ≤ C * Λ.dens (Metric.ball z (2 * R)) := by
  have : IsFiniteMeasure Γ.dens := ⟨h.dens_fin.lt_top⟩
  obtain ⟨r,hr,hsmall⟩ := exists_small_balls Γ.dens_ac (ε := ENNReal.ofReal (1 / 2)) (by simp)
  obtain ⟨c,hc,hpair⟩ := hl
  have hκ : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨c,hc,r,hr,?_,fun {s'} Λ hΛ he => ?_⟩
  · have hM := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (supW_coul_le hr (d := 3))
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top
      (GC.Bdiag_ne_top h.dens_fin hM hκ ?_) ?_, ENNReal.ofReal_ne_top⟩
    · unfold Stat.bThree
      finiteness
    · exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hħ)).ne'
  · obtain ⟨hlo,hup⟩ := exc_ball_three hħ.ne' measurable_coul coul_neg hΛ hr (by norm_num) hκ
      (by rw [he]; exact hsmall) z hR (hpair Λ hΛ he)
    refine ⟨hlo,hup.trans ?_⟩
    have hb : s'.bThree ≤ Stat.fermion.bThree := by
      cases s'
      · exact zero_le
      · exact le_rfl
    unfold GC.Cdiag GC.Bdiag
    rw [he]
    gcongr

end GCOT.GC.IsMinimizer
