import GCOT.Prelim
import GCOT.Complements
import GCOT.DisjProd

/-!
# Relative Fisher information and the zero-or-one-particle example

The Poisson variational formula applies to a family of nonnegative measurable
sector costs. The explicit one-particle minimizer works for either statistic.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GCOT
noncomputable section

variable {d q : ℕ} {s : Stat} {f : X d → ℝ} {ρ : Measure (X d)} {ħ : ℝ}

/-- Proposition `thm:str_Poisson`, equation `eq:str_relative`. Sectorwise
regularity suffices, even when the sum of the kinetic energies diverges. -/
theorem str_relative_family (hf : SqrtDens f ρ) {G : GC d q .boson} (hG : G.IsCoherent f ρ)
    (hħ : ħ ≠ 0) {c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞} (hc : ∀ n, Measurable (c n)) :
    universalE d q .boson ħ c ρ = ENNReal.ofReal (ħ ^ 2) * weiz f
      + ⨅ (Γ : GC d q .boson) (_ : Γ.tot = 1) (_ : Γ.dens = ρ) (_ : ∀ n, ConfReg (Γ n).amp),
        (Γ.costE c + ENNReal.ofReal (ħ ^ 2) * Γ.fisher G) := by
  rw [bosons_fisherE hc]
  have key (Γ : GC d q .boson) (hρ : Γ.dens = ρ) (h : ∀ n, ConfReg (Γ n).amp) :
      Γ.fisherE ħ c = ENNReal.ofReal (ħ ^ 2) * weiz f +
        (Γ.costE c + ENNReal.ofReal (ħ ^ 2) * Γ.fisher G) := by
    rw [GC.fisherE, str_identity_full hG hf hρ h]
    ring
  refine le_antisymm ?_ ?_
  · rw [← tsub_le_iff_left]
    refine le_iInf fun Γ => le_iInf fun ht => le_iInf fun hρ => le_iInf fun h => ?_
    rw [tsub_le_iff_left, ← key Γ hρ h]
    exact iInf_le_of_le Γ (iInf_le_of_le ht (iInf_le_of_le hρ le_rfl))
  · refine le_iInf fun Γ => le_iInf fun ht => le_iInf fun hρ => ?_
    by_cases hk : Γ.ampS.kinetic = ∞
    · have h0 : ENNReal.ofReal (ħ^2) ≠ 0 := by simpa using hħ
      simp [GC.fisherE, hk, ENNReal.mul_top h0]
    have h (n : ℕ) : ConfReg (Γ n).amp :=
      (Γ n).amp_wave.reg (ne_top_of_le_ne_top hk
        (le_tsum (fun m => (Γ.ampS m).kinetic) n))
    rw [key Γ hρ h]
    exact add_le_add le_rfl (iInf_le_of_le Γ (iInf_le_of_le ht
      (iInf_le_of_le hρ (iInf_le_of_le h le_rfl))))

/-- The vacuum with weight 1 − ρ(ℝ³), plus the unnormalized one-particle
projector on √ρ in the chosen spin state. -/
def zeroOneState (s : Stat) (hf : SqrtDens f ρ) (σ : Fin q) : GC d q s :=
  (GC.single 0 ((vacC d q s).smul (1 - ρ univ).toNNReal)).add
    (GC.single 1 (oneComp s hf.meas hf.sq σ))

variable {w : X d → ℝ≥0∞}

lemma zeroOne_data (s : Stat) (hf : SqrtDens f ρ) (σ : Fin q) (hρ : ρ univ ≤ 1)
    (ħ : ℝ) (hw : Measurable w) :
    (zeroOneState s hf σ).tot = 1 ∧ (zeroOneState s hf σ).dens = ρ ∧
      (zeroOneState s hf σ).energy ħ w ≤ ENNReal.ofReal (ħ^2) * weiz f := by
  have hm : ρ univ = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    rw [hf.dens, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    simp only [Flow.enorm_real_sq]
  have hv : (vacC d q s).dens = 0 := by rw [← Measure.measure_univ_eq_zero, Comp.dens_univ]; simp
  unfold zeroOneState
  refine ⟨?_, ?_, ?_⟩
  · rw [GC.tot_add, GC.tot_single, GC.tot_single, Comp.trace_smul, vacC_trace, mul_one,
      oneComp_trace, ← hm, ENNReal.coe_toNNReal (by finiteness), tsub_add_cancel_of_le hρ]
  · rw [GC.dens_add, GC.dens_single, GC.dens_single, Comp.dens_smul, hv, smul_zero, zero_add]
    refine Comp.measure_ext_lintegral fun φ hφ => ?_
    rw [oneComp_dens _ _ _ hφ, hf.dens, lintegral_withDensity_eq_lintegral_mul _
      (by have := hf.meas; fun_prop) hφ]
    exact lintegral_congr fun x => by simp only [Pi.mul_apply, Flow.enorm_real_sq, mul_comm]
  · have hv0 : (vacC d q s).energy ħ w = 0 := by
      unfold Comp.energy Comp.kinetic kin Comp.cost Comp.ex expect
      simp
    refine (GC.energy_add_le ħ hw _ _).trans ?_
    rw [GC.energy_single, GC.energy_single, Comp.energy_smul, hv0, mul_zero, zero_add,
      Comp.energy, oneComp_kinetic, Comp.cost_zero_one, add_zero]

lemma weiz_lower (Γ : GC d q s) (hf : SqrtDens f Γ.dens) (ħ : ℝ) (w : X d → ℝ≥0∞) :
    ENNReal.ofReal (ħ^2) * weiz f + Γ.cost w ≤ Γ.energy ħ w := by
  obtain ⟨h1,h2⟩ := hoffmann_ostenhof_chain Γ hf
  exact add_le_add (mul_le_mul_of_nonneg_left (h1.trans h2) bot_le) le_rfl

/-- The explicit minimizer and value in `ex:one_particle`, including mass one. -/
theorem one_particle (s : Stat) (hf : SqrtDens f ρ) (σ : Fin q) (hρ : ρ univ ≤ 1)
    (ħ : ℝ) (hw : Measurable w) :
    (zeroOneState s hf σ).dens = ρ ∧ (zeroOneState s hf σ).IsMinimizer ħ w ∧
      GC.universalF d q s ħ w ρ = ENNReal.ofReal (ħ^2) * weiz f := by
  obtain ⟨ht,hd,he⟩ := zeroOne_data s hf σ hρ ħ hw
  have hl (Γ : GC d q s) (h : Γ.dens = ρ) :
      ENNReal.ofReal (ħ^2) * weiz f ≤ Γ.energy ħ w :=
    (le_add_of_nonneg_right bot_le).trans (weiz_lower Γ (h.symm ▸ hf) _ _)
  have ho : (zeroOneState s hf σ).IsMinimizer ħ w :=
    ⟨ht, by rw [hd]; exact hf.dens_ne_top,
     ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.weiz_ne_top) he,
     fun Γ _ h => he.trans (hl Γ (h.trans hd))⟩
  have hval := ho.energy_eq
  rw [hd] at hval
  exact ⟨hd,ho,hval.symm.trans (le_antisymm he (hl _ hd))⟩

/-- Strict positivity almost everywhere excludes every higher sector in
every optimizer, also when the vacuum has zero weight. -/
theorem one_particle_support [NeZero q] (hf : SqrtDens f ρ) (hρ : ρ univ ≤ 1)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hwp : ∀ᵐ x, 0 < w x)
    {Γ : GC d q s} (ho : Γ.IsMinimizer ħ w) (hd : Γ.dens = ρ) :
    Γ.supp ⊆ {0,1} := by
  have hval := ho.energy_eq
  rw [hd, (one_particle s hf (0 : Fin q) hρ ħ hw).2.2] at hval
  have h := weiz_lower Γ (hd.symm ▸ hf) ħ w
  rw [hval] at h
  have hc : Γ.cost w = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.weiz_ne_top)
      (a := ENNReal.ofReal (ħ^2) * weiz f)).mp
    rwa [add_zero]
  intro n hn
  have hn' : n ≤ 1 := (Γ n).le_one_of_lintegral_pair_eq_zero hw hwp hn (by
    rw [← Comp.two_mul_cost_eq_pair hw hwe, tsum_eq_zero_iff.mp hc n, mul_zero])
  interval_cases n <;> simp

end
end GCOT
