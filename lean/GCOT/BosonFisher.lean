import GCOT.Poisson
import GCOT.FinFermi

/-!
# Bosons and the Fisher information (`prop:bosons`), and the Lieb-Oxford form of `eq:str_Poisson`

The classical probabilities `P = (P_n)` with the density `ρ` are the ones of the states `Γ`, and `∑ ∫ |∇√P_n|²` is
`Γ.ampS.kinetic`, where `Γ.ampS` is the bosonic state with the wave functions `√P_n`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

variable {d q : ℕ} {f : X d → ℝ} {ρ : Measure (X d)} {ħ : ℝ} {w : X d → ℝ≥0∞}

/-- The functional `P(c) + ħ² ∑ ∫ |∇√P_n|²`. -/
noncomputable def GC.fisherEnergy {s : Stat} (Γ : GC d q s) (ħ : ℝ) (w : X d → ℝ≥0∞) : ℝ≥0∞ :=
  Γ.cost w + ENNReal.ofReal (ħ ^ 2) * Γ.ampS.kinetic

lemma GC.ampS_energy {s : Stat} (Γ : GC d q s) (hw : Measurable w) : Γ.ampS.energy ħ w = Γ.fisherEnergy ħ w := by
  unfold GC.energy GC.fisherEnergy; rw [Γ.ampS_cost hw, add_comm]

lemma GC.fisherEnergy_le {s : Stat} (Γ : GC d q s) : Γ.fisherEnergy ħ w ≤ Γ.energy ħ w := by
  unfold GC.energy GC.fisherEnergy
  rw [add_comm]
  gcongr
  exact Γ.ampS_kinetic_le

/-- `eq:bosons_Fisher`. -/
theorem bosons_fisher (hw : Measurable w) : GC.universalF d q .boson ħ w ρ
    = ⨅ (Γ : GC d q .boson) (_ : Γ.tot = 1) (_ : Γ.dens = ρ), Γ.fisherEnergy ħ w := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun Γ => le_iInf fun h1 => le_iInf fun h2 => ?_
    rw [← Γ.ampS_energy hw]
    exact iInf_le_of_le Γ.ampS (iInf_le_of_le (by rw [Γ.ampS_tot, h1]) (iInf_le_of_le (by rw [Γ.ampS_dens, h2]) le_rfl))
  · exact iInf_mono fun Γ => iInf_mono fun _ => iInf_mono fun _ => Γ.fisherEnergy_le

/-- For fermions the right side is a lower bound. -/
theorem fisher_le_fermions (hw : Measurable w) :
    (⨅ (Γ : GC d q .boson) (_ : Γ.tot = 1) (_ : Γ.dens = ρ), Γ.fisherEnergy ħ w) ≤ GC.universalF d q .fermion ħ w ρ := by
  rw [← bosons_fisher hw]
  refine le_iInf fun Γ => le_iInf fun h1 => le_iInf fun h2 => ?_
  refine le_trans ?_ (Γ.fisherEnergy_le (ħ := ħ) (w := w))
  rw [← Γ.ampS_energy hw]
  exact iInf_le_of_le Γ.ampS (iInf_le_of_le (by rw [Γ.ampS_tot, h1]) (iInf_le_of_le (by rw [Γ.ampS_dens, h2]) le_rfl))

/-- The classical probability of a bosonic minimizer minimizes the right side of `eq:bosons_Fisher`. -/
theorem GC.IsMinimizer.fisher_min (hw : Measurable w) {Γ : GC d q .boson} (h : Γ.IsMinimizer ħ w) {Γ' : GC d q .boson} (h1 : Γ'.tot = 1)
    (h2 : Γ'.dens = Γ.dens) : Γ.fisherEnergy ħ w ≤ Γ'.fisherEnergy ħ w := by
  refine Γ.fisherEnergy_le.trans ?_
  rw [← Γ'.ampS_energy hw]
  exact h.min Γ'.ampS (by rw [Γ'.ampS_tot, h1]) (by rw [Γ'.ampS_dens, h2])

/-- If `P_Γ` minimizes the right side of `eq:bosons_Fisher`, then the pure states `|√P_n⟩⟨√P_n|` form a minimizer. -/
theorem GC.ampS_isMinimizer (hw : Measurable w) {Γ : GC d q .boson} (h1 : Γ.tot = 1) (hd : Γ.dens univ ≠ ∞) (hfin : Γ.fisherEnergy ħ w ≠ ∞)
    (h : ∀ Γ' : GC d q .boson, Γ'.tot = 1 → Γ'.dens = Γ.dens → Γ.fisherEnergy ħ w ≤ Γ'.fisherEnergy ħ w) : Γ.ampS.IsMinimizer ħ w where
  tot_eq := by rw [Γ.ampS_tot, h1]
  dens_fin := by rw [Γ.ampS_dens]; exact hd
  energy_fin := by rw [Γ.ampS_energy hw]; exact hfin
  min Γ' h2 h3 := by
    rw [Γ.ampS_energy hw]
    exact (h Γ' h2 (by rw [h3, Γ.ampS_dens])).trans Γ'.fisherEnergy_le

/-- The Lieb-Oxford inequality with the constant `C`, for all the grand-canonical states of particles in `ℝ³`:
`½ D(ρ, ρ) ≤ Γ(c) + C ∫ ρ^{4/3}` for the Coulomb cost. It is a known theorem, with a finite constant, which is not proved here. -/
def LiebOxford (C : ℝ≥0) : Prop := ∀ (q : ℕ) (s : Stat) (Γ : GC 3 q s) (f : X 3 → ℝ), Γ.tot = 1 → SqrtDens f Γ.dens →
  dirD coul Γ.dens Γ.dens ≤ 2 * (Γ.cost coul + C * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ^ (4 / 3 : ℝ))

/-- The last statement of `thm:str_Poisson`: for the Coulomb cost in dimension `3`, the Lieb-Oxford inequality implies
`¼ ħ² (I(P* | G_ρ) + I(G_ρ | P*)) ≤ C ∫ ρ^{4/3}`. -/
theorem GC.IsMinimizer.str_Poisson_coul {C : ℝ≥0} (hLO : LiebOxford C) (hħ : ħ ≠ 0) {f : X 3 → ℝ} {ρ : Measure (X 3)} {Γ : GC 3 q .boson}
    (h : Γ.IsMinimizer ħ coul) (hf : SqrtDens f ρ) (hd : Γ.dens = ρ) {G : GC 3 q .boson} (hG : G.IsCoherent f ρ) :
    ENNReal.ofReal (ħ ^ 2) * (Γ.fisher G + G.fisher Γ) ≤ C * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ^ (4 / 3 : ℝ) := by
  have h1 := h.str_Poisson hħ measurable_coul coul_neg hf hd hG
  have h2 := hLO q .boson Γ f h.tot_eq (by rw [hd]; exact hf)
  rw [hd] at h2
  have hc : Γ.cost coul ≠ ∞ := fun h3 => h.energy_fin (by unfold GC.energy; rw [h3, add_top])
  have h3 := (ENNReal.mul_le_mul_iff_right two_ne_zero (by simp)).1 (h1.trans h2)
  rw [add_comm] at h3
  exact (ENNReal.add_le_add_iff_left hc).1 h3

end GCOT
