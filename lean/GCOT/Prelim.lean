import GCOT.BosonFisher
import GCOT.Convex
import GCOT.LimL1
import GCOT.Marked

/-!
# Comparison with the classical problem, for general costs

* `hoffmann_ostenhof_chain`: the two inequalities of `eq:HO`;
* `ClassP`, `classicalC`: the classical grand-canonical probabilities and the classical problem `𝒞(ρ)`;
* `lower_bound_classical`: `F^ħ(ρ) ≥ 𝒞(ρ) + ħ² ∫ |∇√ρ|²` (`eq:lower_bound_classical`);
* `bosons_fisherE` and the two statements which follow: `prop:bosons` for a general family of costs `c_n ≥ 0`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat} {f : X d → ℝ} {ρ : Measure (X d)} {ħ : ℝ} {c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞}

/-- **The Hoffmann-Ostenhof inequalities** (`eq:HO`): `∫ |∇√ρ|² ≤ ∑ ∫ |∇√P_n|² ≤ 𝒯(Γ)`. -/
theorem hoffmann_ostenhof_chain (Γ : GC d q s) (hf : SqrtDens f Γ.dens) :
    weiz f ≤ Γ.ampS.kinetic ∧ Γ.ampS.kinetic ≤ Γ.kinetic := by
  refine ⟨?_, Γ.ampS_kinetic_le⟩
  by_cases hk : Γ.ampS.kinetic = ∞
  · rw [hk]; exact le_top
  have hd : Γ.ampS.dens univ ≠ ∞ := by rw [Γ.ampS_dens]; exact hf.dens_ne_top
  have hsq := sqrtDens_unique hf (by
    have := Γ.ampS.sqrtDens hk hd
    rwa [Γ.ampS_dens] at this)
  rw [weiz_congr hsq]
  exact Γ.ampS.weiz_le hk hd

/-! ### The classical problem -/

/-- A classical grand-canonical probability `P = (P_n)`: symmetric measures on `(ℝ^d)ⁿ` of total mass one. -/
structure ClassP (d : ℕ) where
  /-- the component with `n` particles -/
  P : ∀ n, Measure (Fin n → X d)
  symm : ∀ n (π : Equiv.Perm (Fin n)), (P n).map (fun x => x ∘ π) = P n
  tot : ∑' n, P n univ = 1

/-- The density of a classical probability. -/
noncomputable def ClassP.dens (P : ClassP d) : Measure (X d) := Measure.sum fun n => ∑ i, (P.P n).map fun x => x i

/-- The cost `P(c)` of a classical probability. -/
noncomputable def ClassP.cost (P : ClassP d) (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) : ℝ≥0∞ := ∑' n, ∫⁻ x, c n x ∂(P.P n)

/-- The classical grand-canonical optimal transport problem `𝒞(ρ)` (`eq:GC_OT`). -/
noncomputable def classicalC (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) (ρ : Measure (X d)) : ℝ≥0∞ :=
  ⨅ (P : ClassP d) (_ : P.dens = ρ), P.cost c

/-- The classical probability `P_Γ` of a quantum state. -/
noncomputable def GC.toClass (Γ : GC d q s) (h : Γ.tot = 1) : ClassP d where
  P := fun n => (Γ n).plaw
  symm := fun n π => by
    have hm : Measurable fun x : Fin n → X d => x ∘ π := by fun_prop
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    exact (lintegral_map hF hm).trans ((Γ n).lintegral_plaw_perm π hF)
  tot := by
    rw [← h]
    exact tsum_congr fun n => (Γ n).plaw_univ

lemma GC.toClass_dens (Γ : GC d q s) (h : Γ.tot = 1) : (Γ.toClass h).dens = Γ.dens := by
  unfold ClassP.dens GC.dens GC.toClass
  congr 1; ext1 n
  unfold Comp.dens Comp.plaw
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : Measurable (pos : (Fin n → Pt d q) → Fin n → X d) := by unfold pos; fun_prop
  rw [Measure.map_map (measurable_pi_apply i) hp]
  rfl

lemma GC.toClass_cost (Γ : GC d q s) (h : Γ.tot = 1) (hc : ∀ n, Measurable (c n)) : (Γ.toClass h).cost c = Γ.costE c :=
  tsum_congr fun n => (Γ n).lintegral_plaw' (hc n)

/-- **The quantum problem is bounded from below by the classical one** (`eq:lower_bound_classical`):
`F^ħ(ρ) ≥ 𝒞(ρ) + ħ² ∫ |∇√ρ|²`. -/
theorem lower_bound_classical (hc : ∀ n, Measurable (c n)) (hf : SqrtDens f ρ) :
    classicalC c ρ + ENNReal.ofReal (ħ ^ 2) * weiz f ≤ universalE d q s ħ c ρ := by
  refine le_iInf fun Γ => le_iInf fun h1 => le_iInf fun h2 => ?_
  unfold GC.energyE
  rw [add_comm]
  subst h2
  gcongr
  · exact (hoffmann_ostenhof_chain Γ hf).1.trans (hoffmann_ostenhof_chain Γ hf).2
  · rw [← Γ.toClass_cost h1 hc]
    exact iInf_le_of_le (Γ.toClass h1) (iInf_le _ (Γ.toClass_dens h1))

/-! ### Bosons and the Fisher information, for general costs -/

/-- The functional `P(c) + ħ² ∑ ∫ |∇√P_n|²` for a general family of costs. -/
noncomputable def GC.fisherE (Γ : GC d q s) (ħ : ℝ) (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) : ℝ≥0∞ :=
  Γ.costE c + ENNReal.ofReal (ħ ^ 2) * Γ.ampS.kinetic

lemma GC.ampS_costE (Γ : GC d q s) (hc : ∀ n, Measurable (c n)) : Γ.ampS.costE c = Γ.costE c := by
  unfold GC.costE
  refine tsum_congr fun n => ?_
  have hp : Measurable (pos : (Fin n → Pt d q) → Fin n → X d) := by unfold pos; fun_prop
  have hm : Measurable fun z : Fin n → Pt d q => c n (pos z) := (hc n).comp hp
  rw [← Comp.lintegral_law _ hm, ← Comp.lintegral_law _ hm]
  have h : (Γ.ampS n).law = (Γ n).law := (Γ n).amp_law
  rw [h]

lemma GC.ampS_energyE (Γ : GC d q s) (hc : ∀ n, Measurable (c n)) : Γ.ampS.energyE ħ c = Γ.fisherE ħ c := by
  unfold GC.energyE GC.fisherE; rw [Γ.ampS_costE hc, add_comm]

lemma GC.fisherE_le (Γ : GC d q s) : Γ.fisherE ħ c ≤ Γ.energyE ħ c := by
  unfold GC.energyE GC.fisherE
  rw [add_comm]
  gcongr
  exact Γ.ampS_kinetic_le

/-- **Bosons and the Fisher information** (`prop:bosons`), for general costs: `F^ħ(ρ)` is the infimum of `P(c) + ħ² ∑ ∫ |∇√P_n|²`
over the classical probabilities with the density `ρ`. -/
theorem bosons_fisherE (hc : ∀ n, Measurable (c n)) : universalE d q .boson ħ c ρ
    = ⨅ (Γ : GC d q .boson) (_ : Γ.tot = 1) (_ : Γ.dens = ρ), Γ.fisherE ħ c := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun Γ => le_iInf fun h1 => le_iInf fun h2 => ?_
    rw [← Γ.ampS_energyE hc]
    exact iInf_le_of_le Γ.ampS (iInf_le_of_le (by rw [Γ.ampS_tot, h1]) (iInf_le_of_le (by rw [Γ.ampS_dens, h2]) le_rfl))
  · exact iInf_mono fun Γ => iInf_mono fun _ => iInf_mono fun _ => Γ.fisherE_le

/-- `prop:bosons`: if `Γ` is a minimizer for `F^ħ(ρ)`, then `P_Γ` is a minimizer for the right side of `eq:bosons_Fisher`. -/
theorem fisherE_min (hc : ∀ n, Measurable (c n)) {Γ : GC d q .boson} (h1 : Γ.tot = 1) (hd : Γ.dens = ρ)
    (h : Γ.energyE ħ c = universalE d q .boson ħ c ρ) :
    Γ.fisherE ħ c = ⨅ (Γ' : GC d q .boson) (_ : Γ'.tot = 1) (_ : Γ'.dens = ρ), Γ'.fisherE ħ c := by
  refine le_antisymm ?_ (iInf_le_of_le Γ (iInf_le_of_le h1 (iInf_le _ hd)))
  rw [← bosons_fisherE hc, ← h]
  exact Γ.fisherE_le

/-- `prop:bosons`: if `P_Γ` is a minimizer for the right side of `eq:bosons_Fisher`, then the pure states `|√P_n⟩⟨√P_n|` form a minimizer
for `F^ħ(ρ)`. -/
theorem ampS_min (hc : ∀ n, Measurable (c n)) {Γ : GC d q .boson} (h1 : Γ.tot = 1) (hd : Γ.dens = ρ)
    (h : Γ.fisherE ħ c = ⨅ (Γ' : GC d q .boson) (_ : Γ'.tot = 1) (_ : Γ'.dens = ρ), Γ'.fisherE ħ c) :
    Γ.ampS.tot = 1 ∧ Γ.ampS.dens = ρ ∧ Γ.ampS.energyE ħ c = universalE d q .boson ħ c ρ :=
  ⟨by rw [Γ.ampS_tot, h1], by rw [Γ.ampS_dens, hd], by rw [Γ.ampS_energyE hc, h, bosons_fisherE hc]⟩

end GCOT
