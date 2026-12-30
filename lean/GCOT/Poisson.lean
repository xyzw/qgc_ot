import GCOT.FisherId

/-!
# The distance to the coherent state (`thm:str_Poisson`)

* `GC.str_identity'`: `∑ ∫ |∇√P_n|² = ∫ |∇√ρ|² + ¼ I(P | G_ρ)`;
* `str_relative`: `F^ħ(ρ) = ħ² ∫ |∇√ρ|² + inf_P { P(c) + ¼ ħ² I(P | G_ρ) }`;
* `GC.IsMinimizer.str_Poisson`: `¼ ħ² (I(P* | G_ρ) + I(G_ρ | P*)) ≤ ½ D_w(ρ, ρ) - P*(c)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {f : X d → ℝ} {ρ : Measure (X d)}

lemma SqrtDens.weiz_ne_top (hf : SqrtDens f ρ) : weiz f ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun c _ => (hf.reg c).en

lemma SqrtDens.dens_ne_top (hf : SqrtDens f ρ) : ρ univ ≠ ∞ := by
  rw [hf.dens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simpa only [Flow.enorm_real_sq] using hf.sq

namespace GC.IsCoherent

variable {G : GC d q .boson} (hG : G.IsCoherent f ρ)
include hG

lemma kinetic_ne_top (hf : SqrtDens f ρ) : G.kinetic ≠ ∞ := by rw [hG.kinetic]; exact hf.weiz_ne_top

lemma amp_reg (hf : SqrtDens f ρ) (n : ℕ) : ConfReg (G n).amp :=
  (G n).amp_reg fun h => hG.kinetic_ne_top hf (tsum_eq_top_of_eq_top ⟨n, h⟩)

/-- `eq:str_identity`. -/
theorem identity {s : Stat} {Γ : GC d q s} (hf : SqrtDens f ρ) (hd : Γ.dens = ρ) (hk : Γ.ampS.kinetic ≠ ∞) :
    Γ.ampS.kinetic = weiz f + Γ.fisher G := by
  subst hd
  exact Γ.str_identity hk hf.dens_ne_top hf (hG.amp_reg hf) (fun n => (hG.pos n).ne') hG.amp

end GC.IsCoherent

/-- `eq:str_relative`: for bosons,
`F^ħ(ρ) = ħ² ∫ |∇√ρ|² + inf_P { P(c) + ¼ ħ² I(P | G_ρ) }`. The probabilities `P` with the density `ρ` and
`√P_n ∈ H¹` are the ones of the bosonic states `Γ` with the density `ρ` and `𝒯(√P_Γ) < ∞`. -/
theorem str_relative (hf : SqrtDens f ρ) {G : GC d q .boson} (hG : G.IsCoherent f ρ) {ħ : ℝ} (hħ : ħ ≠ 0)
    {w : X d → ℝ≥0∞} (hw : Measurable w) :
    GC.universalF d q .boson ħ w ρ = ENNReal.ofReal (ħ ^ 2) * weiz f
      + ⨅ (Γ : GC d q .boson) (_ : Γ.tot = 1) (_ : Γ.dens = ρ) (_ : Γ.ampS.kinetic ≠ ∞),
        (Γ.cost w + ENNReal.ofReal (ħ ^ 2) * Γ.fisher G) := by
  have hħ0 : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by
    simpa using hħ
  have key : ∀ Γ : GC d q .boson, Γ.dens = ρ → Γ.ampS.kinetic ≠ ∞ → Γ.ampS.energy ħ w
      = ENNReal.ofReal (ħ ^ 2) * weiz f + (Γ.cost w + ENNReal.ofReal (ħ ^ 2) * Γ.fisher G) := by
    intro Γ h2 h3
    unfold GC.energy
    rw [hG.identity hf h2 h3, Γ.ampS_cost hw]; ring
  refine le_antisymm ?_ ?_
  · rw [← tsub_le_iff_left]
    refine le_iInf fun Γ => le_iInf fun h1 => le_iInf fun h2 => le_iInf fun h3 => ?_
    rw [tsub_le_iff_left, ← key Γ h2 h3]
    exact iInf_le_of_le Γ.ampS (iInf_le_of_le (by rw [Γ.ampS_tot, h1]) (iInf_le_of_le (by rw [Γ.ampS_dens, h2]) le_rfl))
  · refine le_iInf fun Γ => le_iInf fun h1 => le_iInf fun h2 => ?_
    by_cases h3 : Γ.kinetic = ∞
    · unfold GC.energy
      rw [h3, ENNReal.mul_top hħ0, top_add]; exact le_top
    have h4 : Γ.ampS.kinetic ≠ ∞ := ne_top_of_le_ne_top h3 Γ.ampS_kinetic_le
    calc _ ≤ ENNReal.ofReal (ħ ^ 2) * weiz f + (Γ.cost w + ENNReal.ofReal (ħ ^ 2) * Γ.fisher G) := by
          gcongr
          exact iInf_le_of_le Γ (iInf_le_of_le h1 (iInf_le_of_le h2 (iInf_le_of_le h4 le_rfl)))
      _ = Γ.ampS.energy ħ w := (key Γ h2 h4).symm
      _ ≤ _ := by
          unfold GC.energy
          rw [Γ.ampS_cost hw]
          gcongr
          exact Γ.ampS_kinetic_le

/-- `eq:str_Poisson`: for a bosonic minimizer, `¼ ħ² (I(P* | G_ρ) + I(G_ρ | P*)) + P*(c) ≤ ½ D_w(ρ, ρ)`. -/
theorem GC.IsMinimizer.str_Poisson {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .boson} (h : Γ.IsMinimizer ħ w) (hf : SqrtDens f ρ) (hd : Γ.dens = ρ)
    {G : GC d q .boson} (hG : G.IsCoherent f ρ) :
    2 * (ENNReal.ofReal (ħ ^ 2) * (Γ.fisher G + G.fisher Γ) + Γ.cost w) ≤ dirD w ρ ρ := by
  have hħ0 : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by
    simpa using hħ
  have hk : Γ.kinetic ≠ ∞ := by
    intro h3
    apply h.energy_fin
    unfold GC.energy
    rw [h3, ENNReal.mul_top hħ0, top_add]
  have h4 : Γ.ampS.kinetic ≠ ∞ := ne_top_of_le_ne_top hk Γ.ampS_kinetic_le
  have h1 := h.stability hħ hw hG.tot (hG.dens.trans hd.symm)
  have h2 := hG.identity hf hd h4
  have h3 : ENNReal.ofReal (ħ ^ 2) * weiz f + (ENNReal.ofReal (ħ ^ 2) * (Γ.fisher G + G.fisher Γ) + Γ.cost w)
      ≤ ENNReal.ofReal (ħ ^ 2) * weiz f + G.cost w := by
    calc _ = (ENNReal.ofReal (ħ ^ 2) * Γ.ampS.kinetic + Γ.cost w) + ENNReal.ofReal (ħ ^ 2) * G.fisher Γ := by
          rw [h2]; ring
      _ ≤ Γ.energy ħ w + ENNReal.ofReal (ħ ^ 2) * G.fisher Γ := by
          unfold GC.energy
          gcongr
          exact Γ.ampS_kinetic_le
      _ ≤ _ := h1
      _ = _ := by unfold GC.energy; rw [hG.kinetic]
  have h5 := (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.weiz_ne_top)).1 h3
  rw [← hG.cost hw hwe]
  gcongr

end GCOT
