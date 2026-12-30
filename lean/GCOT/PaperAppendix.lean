import GCOT.Consequences

/-!
# A finite cover by cells with positive cost

When the lower bound for the cost is infinite, finite interaction energy
forces each cell to contain at most one particle. This also covers overlapping
cells, by assigning each particle to one cell containing it.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace GCOT

variable {d q : ℕ} {s : Stat} {Γ : GC d q s} {w : X d → ℝ≥0∞}
  {J : ℕ} {A : Fin J → Set (X d)} {a : ℝ} {n : ℕ}

/-- A hard core alone bounds the particle number by the number of cells. -/
theorem GC.hard_core_cells (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hc : Γ.cost w ≠ ∞) (hA : ∀ j, MeasurableSet (A j)) (h0 : Γ.dens (⋃ j, A j)ᶜ = 0)
    (ha : ∀ j, ∀ x ∈ A j, ∀ y ∈ A j, ‖x - y‖ ≤ a) (hm : infW w a = ∞)
    (hn : n ∈ Γ.supp) : n ≤ J := by
  have hcn : (Γ n).cost w ≠ ∞ := ne_top_of_le_ne_top hc (le_tsum (fun k => (Γ k).cost w) n)
  have hfin : ∫⁻ x, ∑ i, selfP w i x ∂(Γ n).plaw ≠ ∞ := by
    rw [lintegral_finsetSum _ fun i _ => measurable_selfP hw i]
    unfold selfP
    rw [(Γ n).lintegral_plaw_pair (φ := fun p => w (p.1 - p.2)) (by fun_prop),
      ← (Γ n).two_mul_cost_eq_pair hw hwe]
    exact ENNReal.mul_ne_top (by norm_num) hcn
  have : NeZero (Γ n).plaw := ⟨by
    rw [Ne, ← Measure.measure_univ_eq_zero, Comp.plaw_univ]
    exact hn⟩
  have hmeas : Measurable fun x : Fin n → X d => ∑ i, selfP w i x :=
    Finset.measurable_fun_sum _ fun i _ => measurable_selfP hw i
  obtain ⟨x, hx, hlt⟩ := ((Γ.ae_mem (MeasurableSet.iUnion hA) h0 n).and
    (ae_lt_top hmeas hfin)).exists
  choose c hmem using fun i => mem_iUnion.1 (hx i)
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have hpair : w (x i - x j) ≤ selfP w i x :=
      Finset.single_le_sum (f := fun k => w (x i - x k)) (fun _ _ => zero_le)
        (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
    have hi : selfP w i x ≤ ∑ k, selfP w k x :=
      Finset.single_le_sum (f := fun k => selfP w k x) (fun _ _ => zero_le) (Finset.mem_univ i)
    have hcost := infW_le w (ha (c i) _ (hmem i) _ (hij.symm ▸ hmem j))
    rw [hm] at hcost
    exact hlt.not_ge (hcost.trans (hpair.trans hi))
  simpa using Fintype.card_le_of_injective c hinj

/-- `prop:unb_positive`, including the case `m(a) = ∞`. -/
theorem unb_positive_extended {ħ r κ : ℝ} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (h : Γ.IsMinimizer ħ w) (hr : 0 < r) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ)
    (hA : ∀ j, MeasurableSet (A j)) (h0 : Γ.dens (⋃ j, A j)ᶜ = 0)
    (ha : ∀ j, ∀ x ∈ A j, ∀ y ∈ A j, ‖x - y‖ ≤ a) (hm0 : infW w a ≠ 0)
    (hn : n ∈ Γ.supp) :
    (n : ℝ≥0∞) ≤ J * (1 + Γ.Bdiag ħ w r κ (s.bC d) / infW w a) := by
  by_cases hm : infW w a = ∞
  · have hc : Γ.cost w ≠ ∞ := ne_top_of_le_ne_top h.energy_fin le_add_self
    rw [hm, ENNReal.div_top, add_zero, mul_one]
    exact_mod_cast GC.hard_core_cells hw hwe hc hA h0 ha hm hn
  exact unb_positive hw hwe h hr hκ0 hκ hρ hA h0 ha hm0 hm hn

end GCOT
