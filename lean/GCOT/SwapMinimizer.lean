import GCOT.TransferCore
import GCOT.Coherent
import GCOT.Nodes

/-!
# The two sectors in the swap variation

The tensor product uses the original component traces, so no normalization
or positivity of the traces is needed. The full ordered-pair cost also
counts interactions between sectors. Its finiteness follows from the direct
energy of the total density.
-/

open MeasureTheory
open scoped ENNReal

namespace GCOT.Swap

variable {d q n m : ℕ} {s : Stat} {w : X d → ℝ≥0∞} {ħ : ℝ} {Γ : GC d q s}

lemma tens_mass_ne_top (A : Comp d q s n) (B : Comp d q s m) :
    mass (A.μ.prod B.μ) (tens A.ψ B.ψ) ≠ ∞ := by
  rw [mass_tens]
  exact ENNReal.mul_ne_top A.trace_ne_top B.trace_ne_top

lemma tens_kin_ne_top (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (n m : ℕ) :
    kin ((Γ n).μ.prod (Γ m).μ) (tens (Γ n).ψ (Γ m).ψ) ≠ ∞ := by
  rw [kin_tens _ _ (Γ n).meas (Γ m).meas]
  have hk (k : ℕ) := Comp.kinetic_ne_top_of_energy hħ (h.comp_energy_ne_top k)
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (hk n) (Γ m).trace_ne_top,
    ENNReal.mul_ne_top (Γ n).trace_ne_top (hk m)⟩

/-- The internal ordered pairs contribute twice the sum of the component costs,
each weighted by the trace of the other component. -/
lemma tens_internal (A : Comp d q s n) (B : Comp d q s m)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) :
    expect (A.μ.prod B.μ) (tens A.ψ B.ψ)
      (fun z => pairSum w (leftS n m) z + pairSum w (leftS n m)ᶜ z) =
      2 * (B.trace * A.cost w + A.trace * B.cost w) := by
  have c₁ : pairSum (q := q) w (leftS n m) = fun z => pairSum w Finset.univ (z ∘ Sum.inl) :=
    funext (pairSum_leftS w)
  have c₂ : pairSum (q := q) w (leftS n m)ᶜ = fun z => pairSum w Finset.univ (z ∘ Sum.inr) :=
    funext (pairSum_leftS_compl w)
  rw [expect_add _ (measurable_tens A.meas B.meas) (measurable_pairSum hw _), c₁, c₂,
    expect_tens_left _ _ (measurable_pairSum hw _), expect_tens_right _ _ (measurable_pairSum hw _),
    ← Comp.two_mul_cost hw hwe, ← Comp.two_mul_cost hw hwe]
  ring

/-- The unperturbed energy in the Euler–Lagrange equation, multiplied by two
to account for the ordered pairs in `pairSum`. -/
lemma tens_energy (A : Comp d q s n) (B : Comp d q s m) (ħ : ℝ)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) :
    2 * (ENNReal.ofReal (ħ ^ 2) * kin (A.μ.prod B.μ) (tens A.ψ B.ψ)) +
      expect (A.μ.prod B.μ) (tens A.ψ B.ψ)
        (fun z => pairSum w (leftS n m) z + pairSum w (leftS n m)ᶜ z) =
      2 * (B.trace * A.energy ħ w + A.trace * B.energy ħ w) := by
  have hk : kin (A.μ.prod B.μ) (tens A.ψ B.ψ) =
      A.kinetic * B.trace + A.trace * B.kinetic := kin_tens _ _ A.meas B.meas
  rw [hk, tens_internal A B hw hwe]
  unfold Comp.energy
  ring

/-- Splitting ordered pairs into the two internal costs and the two orders
of the interaction between the sectors. -/
lemma pairSum_tens (hwe : ∀ x, w (-x) = w x) (z : Fin n ⊕ Fin m → Pt d q) :
    pairSum w Finset.univ z = (pairSum w (leftS n m) z + pairSum w (leftS n m)ᶜ z) +
      2 * ∑ i, ∑ j, w ((z (Sum.inl i)).1 - (z (Sum.inr j)).1) := by
  have e : (∑ j, ∑ i, w ((z (Sum.inr j)).1 - (z (Sum.inl i)).1)) =
      ∑ i, ∑ j, w ((z (Sum.inl i)).1 - (z (Sum.inr j)).1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hwe, neg_sub]
  rw [pairSum_leftS, pairSum_leftS_compl, two_mul]
  simp [pairSum, ← Finset.filter_ne', Finset.sum_filter, Fintype.sum_sum_type,
    Finset.sum_add_distrib, e]
  ac_rfl

/-- The full ordered-pair interaction is finite even before a swap. The bound
on the additional cross terms is independent of the two sector labels. -/
lemma tens_pair_ne_top (h : Γ.IsMinimizer ħ w) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hD : dirD w Γ.dens Γ.dens ≠ ∞) (n m : ℕ) :
    expect ((Γ n).μ.prod (Γ m).μ) (tens (Γ n).ψ (Γ m).ψ) (pairSum w Finset.univ) ≠ ∞ := by
  have hd (k : ℕ) : (Γ k).dens ≤ Γ.dens := Measure.le_sum (fun j => (Γ j).dens) k
  have hd' : dirD w (Γ n).dens (Γ m).dens ≠ ∞ :=
    ne_top_of_le_ne_top hD (lintegral_mono' (hd n) fun _ => lintegral_mono' (hd m) le_rfl)
  have hc (k : ℕ) : (Γ k).cost w ≠ ∞ :=
    ne_top_of_le_ne_top (h.comp_energy_ne_top k) le_add_self
  have he : pairSum (q := q) w (Finset.univ : Finset (Fin n ⊕ Fin m)) =
      fun z => (pairSum w (leftS n m) z + pairSum w (leftS n m)ᶜ z) +
        2 * ∑ i, ∑ j, w ((z (Sum.inl i)).1 - (z (Sum.inr j)).1) :=
    funext (pairSum_tens hwe)
  have hx := expect_tens_cross (Γ n) (Γ m) (H := fun p => w (p.1 - p.2))
    (hw.comp (measurable_fst.sub measurable_snd))
  rw [he, expect_add _ (measurable_tens (Γ n).meas (Γ m).meas)
      ((measurable_pairSum hw (leftS n m)).fun_add (measurable_pairSum hw (leftS n m)ᶜ)),
    tens_internal _ _ hw hwe, expect_const_mul _ (by norm_num), hx]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (Γ m).trace_ne_top (hc n), ENNReal.mul_ne_top (Γ n).trace_ne_top (hc m)⟩),
    ENNReal.mul_ne_top (by simp) hd'⟩

/-- The two partial traces of a trial function have its total density and
twice its mass. Their energy counts only pairs within each part. -/
lemma exists_split_state (s : Stat) (ħ : ℝ) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {ι : Type} [Fintype ι] [DecidableEq ι] {P : Type} [MeasurableSpace P]
    (μ : Measure P) [SFinite μ] (S : Finset ι) {g : P × (ι → Pt d q) → ℂ}
    (hg : Measurable g) (hfin : mass μ g ≠ ∞) (ha : s.Adm S g) (hb : s.Adm Sᶜ g) :
    ∃ C : GC d q s, C.tot = 2 * mass μ g ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂C.dens = expect μ g (oneSum φ Finset.univ)) ∧
      2 * C.energy ħ w ≤ 2 * (ENNReal.ofReal (ħ ^ 2) * kin μ g) +
        expect μ g (fun z => pairSum w S z + pairSum w Sᶜ z) := by
  obtain ⟨A,ta,da,ca,ka⟩ := exists_comp s μ S hg hfin ha
  obtain ⟨B,tb,db,cb,kb⟩ := exists_comp s μ Sᶜ hg hfin hb
  refine ⟨(GC.single _ A).add (GC.single _ B), ?_, fun φ hφ => ?_, ?_⟩
  · rw [GC.tot_add, GC.tot_single, GC.tot_single, ta, tb, two_mul]
  · rw [GC.dens_add, GC.dens_single, GC.dens_single, lintegral_add_measure, da φ hφ, db φ hφ,
      ← expect_add _ hg (measurable_oneSum hφ _)]
    exact congrArg (expect μ g) (funext fun z => Finset.sum_add_sum_compl S (fun i => φ (z i).1))
  have hk : A.kinetic + B.kinetic ≤ kin μ g :=
    (add_le_add ka kb).trans_eq (Finset.sum_add_sum_compl S (fun i => kinOne μ i g))
  refine (mul_le_mul_right (GC.energy_add_le ħ hw _ _) 2).trans ?_
  rw [GC.energy_single, GC.energy_single, expect_add _ hg (measurable_pairSum hw _),
    ← ca w hw hwe, ← cb w hw hwe]
  unfold Comp.energy
  rw [add_add_add_comm, ← mul_add, mul_add, mul_add 2 (A.cost w)]
  exact add_le_add (mul_le_mul_right (mul_le_mul_right hk _) _) le_rfl

end GCOT.Swap
