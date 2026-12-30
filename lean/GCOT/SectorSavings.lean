import GCOT.Stability
import GCOT.Pure

/-!
# Summation of kinetic gains across sectors

Each sector may use its own auxiliary minimizer and mixing coefficient.
Adding a component preserves all the available gains for that sector.
Consequently we can exhaust the sectors by finite sets, choosing a fresh
reference at each step and normalizing the total mass only at the end.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace GCOT

variable {d q n : ℕ} {s : Stat}

/-- A kinetic gain available by mixing one sector with a scaled optimal reference
and keeping their summed position law. -/
def Comp.Saves (ħ : ℝ) (w : X d → ℝ≥0∞) (ρ : Measure (X d)) (B : Comp d q s n)
    (g : ℝ≥0∞) : Prop :=
  ∃ (A : GC d q s) (k : ℝ≥0) (D : Comp d q s n),
    A.IsMinimizer ħ w ∧ A.dens = ρ ∧ D.law = ((A n).smul k).law + B.law ∧
      D.kinetic + g ≤ ((A n).smul k).kinetic + B.kinetic

variable {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)} {Γ Γ' : GC d q s}

lemma Comp.Saves.add {B : Comp d q s n} {g : ℝ≥0∞} (h : B.Saves ħ w ρ g)
    (C : Comp d q s n) : (C.add B).Saves ħ w ρ g := by
  obtain ⟨A, k, D, hA, hρ, hlaw, hkin⟩ := h
  refine ⟨A, k, C.add D, hA, hρ, ?_, ?_⟩
  · rw [law_add, law_add, hlaw, add_left_comm]
  · rw [kinetic_add, kinetic_add, add_assoc, add_left_comm ((A n).smul k).kinetic]
    exact add_le_add le_rfl hkin

/-- Realize one saving by adding the full reference, then changing only sector `n`.
The untouched sectors receive an extra summand, preserving their available gains. -/
lemma Comp.Saves.realize (hw : Measurable w) (h : Γ.IsMinimizer ħ w)
    {g : ℝ≥0∞} (hs : (Γ' n).Saves ħ w Γ.dens g) :
    ∃ (k : ℝ≥0) (R : GC d q s),
      R.tot = k + Γ'.tot ∧ R.dens = k • Γ.dens + Γ'.dens ∧
      R.energy ħ w + ENNReal.ofReal (ħ ^ 2) * g ≤ k * Γ.energy ħ w + Γ'.energy ħ w ∧
      ∀ i ≠ n, ∃ C : Comp d q s i, R i = C.add (Γ' i) := by
  obtain ⟨A, k, D, hA, hρ, hlaw, hkin⟩ := hs
  let F := (A.smul fun _ => k).add Γ'
  let R : GC d q s := Function.update F n D
  have heq (i : ℕ) (hi : i ≠ n) : R i = F i := Function.update_of_ne hi _ _
  have hn : R n = D := Function.update_self n D F
  have hl (i : ℕ) : (R i).law = (F i).law := by
    by_cases hi : i = n
    · subst i
      rw [hn, hlaw]
      exact (Comp.law_add _ _).symm
    rw [heq i hi]
  refine ⟨k, R, ?_, ?_, ?_, fun i hi => ⟨(A i).smul k, heq i hi⟩⟩
  · have ht : R.tot = F.tot := tsum_congr fun i => Comp.trace_congr (hl i)
    rw [ht, GC.tot_add, GC.tot_smul_const, hA.tot_eq, mul_one]
  · have hd : R.dens = F.dens := congrArg Measure.sum (funext fun i => Comp.dens_congr (hl i))
    rw [hd, GC.dens_add, GC.dens_smul_const, hρ]
  calc
    _ ≤ F.energy ħ w := by
      let K := ENNReal.ofReal (ħ ^ 2) * g
      have hK : ∑' i, (if i = n then K else 0) = K := tsum_ite_eq n (fun _ => K)
      change R.energy ħ w + K ≤ F.energy ħ w
      rw [GC.energy_eq_tsum, GC.energy_eq_tsum, ← hK, ← tsum_add]
      refine tsum_le_tsum fun i => ?_
      by_cases hi : i = n
      · subst i
        have hc := Comp.cost_congr hw (hl n)
        have hk : (R n).kinetic + g ≤ (F n).kinetic := by
          rw [hn]
          exact hkin.trans_eq (Comp.kinetic_add _ _).symm
        rw [ite_eq_left rfl]
        unfold Comp.energy K
        rw [hc, add_right_comm, ← mul_add]
        exact add_le_add (mul_le_mul_right hk _) le_rfl
      rw [heq i hi, ite_eq_right hi, add_zero]
    _ ≤ (A.smul fun _ => k).energy ħ w + Γ'.energy ħ w := GC.energy_add_le ħ hw _ _
    _ ≤ _ := by
      rw [GC.energy_smul_const]
      exact add_le_add (mul_le_mul_right (hA.min Γ h.tot_eq hρ.symm) _) le_rfl

/-- Optimality for a competitor whose mass and density are scaled together. -/
private lemma scaled_minimum (h : Γ.IsMinimizer ħ w) {a : ℝ≥0} (ha : 0 < a)
    (ht : Γ'.tot = a) (hd : Γ'.dens = a • Γ.dens) :
    a * Γ.energy ħ w ≤ Γ'.energy ħ w := by
  have h₁ : (Γ'.smul fun _ => a⁻¹).tot = 1 := by
    rw [GC.tot_smul_const, ht, ← ENNReal.coe_mul, inv_mul_cancel₀ ha.ne', ENNReal.coe_one]
  have h₂ : (Γ'.smul fun _ => a⁻¹).dens = Γ.dens := by
    rw [GC.dens_smul_const, hd, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have h₃ := mul_le_mul_right (h.min _ h₁ h₂) (a : ℝ≥0∞)
  rwa [GC.energy_smul_const, ← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ ha.ne',
    ENNReal.coe_one, one_mul] at h₃


/-- The supremum is over a nonempty set, since adjoining the reference without
changing the kinetic energy realizes zero. -/
lemma GC.IsMinimizer.saves_zero (h : Γ.IsMinimizer ħ w) (B : Comp d q s n) :
    B.Saves ħ w Γ.dens 0 :=
  ⟨Γ, 0, ((Γ n).smul 0).add B, h, rfl, Comp.law_add _ _,
    by rw [Comp.kinetic_add, add_zero]⟩

private lemma finite_savings (hw : Measurable w) (h : Γ.IsMinimizer ħ w)
    (S : Finset ℕ) {a : ℝ≥0} (ha : 0 < a)
    (ht : Γ'.tot = a) (hd : Γ'.dens = a • Γ.dens) :
    a * Γ.energy ħ w + ENNReal.ofReal (ħ ^ 2) *
      ∑ n ∈ S, ⨆ g : {g // Comp.Saves ħ w Γ.dens (Γ' n) g}, g.val ≤ Γ'.energy ħ w := by
  induction S using Finset.induction_on generalizing Γ' a with
  | empty => simpa using scaled_minimum h ha ht hd
  | @insert n S hn ih =>
    let : Nonempty {g // Comp.Saves ħ w Γ.dens (Γ' n) g} := ⟨⟨0, h.saves_zero _⟩⟩
    rw [Finset.sum_insert hn, ENNReal.iSup_add, ENNReal.mul_iSup, ENNReal.add_iSup]
    refine iSup_le fun g => ?_
    obtain ⟨k, R, hR₁, hR₂, hR₃, hR₄⟩ := g.property.realize hw h
    rw [ht, ← ENNReal.coe_add] at hR₁
    rw [hd, ← add_smul] at hR₂
    have hR := ih (show 0 < k + a by positivity) hR₁ hR₂
    have hS : (∑ i ∈ S, ⨆ g : {g // Comp.Saves ħ w Γ.dens (Γ' i) g}, g.val) ≤
        ∑ i ∈ S, ⨆ g : {g // Comp.Saves ħ w Γ.dens (R i) g}, g.val := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨C, hC⟩ := hR₄ i (fun e => hn (e ▸ hi))
      rw [hC]
      exact iSup_le fun j => le_iSup (fun j : {g // Comp.Saves ħ w Γ.dens (C.add (Γ' i)) g} =>
        j.val) ⟨j.val, j.property.add C⟩
    apply ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := k)) h.energy_fin)
    refine le_trans ?_ hR₃
    refine le_trans ?_ (add_le_add hR (le_refl (ENNReal.ofReal (ħ ^ 2) * g.val)))
    rw [ENNReal.coe_add, add_mul, mul_add, ← add_assoc, ← add_assoc, add_right_comm]
    gcongr

/-- Sum the independently optimized sector savings for any state of the same density. -/
theorem GC.IsMinimizer.sector_savings (hw : Measurable w) (h : Γ.IsMinimizer ħ w)
    (h1 : Γ'.tot = 1) (h2 : Γ'.dens = Γ.dens) :
    Γ.energy ħ w + ENNReal.ofReal (ħ ^ 2) *
      ∑' n, ⨆ g : {g // Comp.Saves ħ w Γ.dens (Γ' n) g}, g.val ≤ Γ'.energy ħ w := by
  rw [tsum_eq_iSup_sum, ENNReal.mul_iSup, ENNReal.add_iSup]
  refine iSup_le fun S => ?_
  simpa using finite_savings hw h S (show (0 : ℝ≥0) < 1 by norm_num)
    (Γ' := Γ') (by simpa using h1) (by simpa using h2)

end GCOT
