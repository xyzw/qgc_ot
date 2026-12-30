import GCOT.PaperHardyFirst
import GCOT.LinearExcess

/-!
# Density bounds for the Coulomb application of `thm:exc_linear`

The inverse-square moment needed in the swap estimates is uniform in
the center. A single particle cutoff works for every minimizer at the
given density.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GCOT
noncomputable section

variable {ρ : Measure (X 3)} {f : X 3 → ℝ} {ħ : ℝ}

theorem SqrtDens.coulSup_le (h : SqrtDens f ρ) :
    coulSup ρ ≤ ρ univ ^ (1/2 : ℝ) * weiz f ^ (1/2 : ℝ) := by
  have he : ρ = volume.withDensity (fun x => ‖f x‖ₑ ^ 2) := by
    rw [h.dens]; simp only [Flow.enorm_real_sq]
  have h1 := HardyThree.coulomb h.meas h.sq h.weiz_ne_top
  rw [coulSup, he, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  refine le_trans (iSup_le fun y => ?_) h1
  have hy : Measurable (fun x => coul (x-y)) :=
    measurable_coul.comp (measurable_id.sub measurable_const)
  rw [lintegral_withDensity_eq_lintegral_mul _ (h.meas.eNorm.pow_const 2) hy]
  exact le_iSup (fun y : X 3 => ∫⁻ x, ‖f x‖ₑ ^ 2 * coul (x-y)) y

/-- The square of the local ω in `thm:exc_linear`. -/
def omegaSq (ρ : Measure (X 3)) (B : Set (X 3)) : ℝ≥0∞ :=
  ⨆ y : X 3, ∫⁻ x in B, coul (x-y) ^ 2 ∂ρ

theorem SqrtDens.omegaSq_le (h : SqrtDens f ρ) (B : Set (X 3)) :
    omegaSq ρ B ≤ 4 * weiz f ∧ omegaSq ρ B ≠ ∞ := by
  have h1 : omegaSq ρ B ≤ 4 * weiz f := by
    refine iSup_le fun y => (setLIntegral_le_lintegral B _).trans ?_
    have hy : Measurable (fun x => coul (x-y)) :=
      measurable_coul.comp (measurable_id.sub measurable_const)
    rw [h.dens, lintegral_withDensity_eq_lintegral_mul _ (h.meas.pow_const 2).ennreal_ofReal
      (hy.pow_const 2)]
    simpa only [Pi.mul_apply, Flow.enorm_real_sq] using!
      HardyThree.hardy h.meas h.sq h.weiz_ne_top y
  exact ⟨h1,ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) h.weiz_ne_top) h1⟩

def coulombCutoff (ħ : ℝ) (ρ : Measure (X 3)) : ℕ :=
  let a := 1 + 4 * √2 * ħ * √(coulSup ρ).toReal
  let m := (ρ univ).toReal
  max 1 ⌈m + a/2 + 1/2 * √(a^2 + 8*a*m)⌉₊

theorem coulombCutoff_bound {s : Stat} {Γ : GC 3 1 s} (hħ : 0 < ħ)
    (h : Γ.IsMinimizer ħ coul) (hd : Γ.dens = ρ) {n : ℕ} (hn : n ∈ Γ.supp) :
    n ≤ coulombCutoff ħ ρ := by
  subst ρ
  have h1 := coulomb_support_rho_interval hħ h hn
  unfold coulombCutoff
  apply le_max_of_le_right
  rw [← Nat.cast_le (α := ℝ)]
  refine le_trans ?_ (Nat.le_ceil _)
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans h1))

theorem GC.linear_excess_coulomb_uniform {Γ : GC 3 1 .fermion} (hħ : 0 < ħ)
    (h : Γ.IsMinimizer ħ coul) (hd : Γ.dens = ρ) {B : Set (X 3)} (hB : MeasurableSet B) :
    gap Γ.sqrtD B / coulombCutoff ħ ρ * Γ.orderedPairs B ≤ ∫⁻ x in B, Γ.theta x := by
  exact Γ.linear_excess_fermion (h.kinetic_ne_top hħ.ne') h.dens_fin hB
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (fun _ hn => coulombCutoff_bound hħ h hd hn)

end
end GCOT
