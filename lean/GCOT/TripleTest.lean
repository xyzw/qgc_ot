import GCOT.SwapOdd

/-!
# The three-particle test in the proof of Theorem 3.21

The particles x and y are exchanged. A third particle z in the first
sector multiplies the antisymmetric test by ψ(z). Symmetrization of
the first variation permits treating one such particle at a time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section
namespace GCOT.Swap

variable {d n m q : ℕ} {ψ χ : X d → ℝ} {B : Set (X d)}
    (i : Fin n × Fin m) (k : Fin n)

/-- A single summand of the test α in Step 2. -/
def triple (ψ χ : X d → ℝ) (x : Fin n ⊕ Fin m → X d) : ℝ :=
  (ψ (x (Sum.inl i.1)) * χ (x (Sum.inr i.2)) -
    χ (x (Sum.inl i.1)) * ψ (x (Sum.inr i.2))) * ψ (x (Sum.inl k))

/-- The event that all three distinguished particles lie in B. -/
def tripleSet (B : Set (X d)) (i : Fin n × Fin m) (k : Fin n) :
    Set (Fin n ⊕ Fin m → Pt d q) :=
  {z | (z (Sum.inl i.1)).1 ∈ B ∧ (z (Sum.inr i.2)).1 ∈ B ∧ (z (Sum.inl k)).1 ∈ B}

lemma measurableSet_tripleSet (hB : MeasurableSet B) :
    MeasurableSet (tripleSet (q := q) B i k) := by
  have hm (l : Fin n ⊕ Fin m) :
      MeasurableSet {z : Fin n ⊕ Fin m → Pt d q | (z l).1 ∈ B} :=
    (measurable_fst.comp (measurable_pi_apply _)) hB
  exact (hm _).inter ((hm _).inter (hm _))

lemma exchange_third (hk : k ≠ i.1) : exchange i (Sum.inl k) = Sum.inl k :=
  Equiv.swap_apply_of_ne_of_ne (by simpa using hk) (by simp)

lemma tripleSet_exchange (hk : k ≠ i.1) (z : Fin n ⊕ Fin m → Pt d q) :
    z ∘ exchange i ∈ tripleSet B i k ↔ z ∈ tripleSet B i k := by
  simp only [tripleSet, mem_ofPred_eq, Function.comp_apply, exchange_third i k hk]
  simp only [exchange, Equiv.swap_apply_left, Equiv.swap_apply_right]
  tauto

lemma triple_odd (hk : k ≠ i.1) (ψ χ : X d → ℝ) (x : Fin n ⊕ Fin m → X d) :
    triple i k ψ χ (x ∘ exchange i) = -triple i k ψ χ x := by
  simp only [triple, Function.comp_apply, exchange_third i k hk]
  simp only [exchange, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

private lemma bl_at {ι : Type} [Fintype ι] (j : ι) (hψ : BL ψ) :
    BL (fun x : ι → X d => ψ (x j)) :=
  hψ.comp (h := fun x : ι → X d => x j) (L := 1)
    (LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_le_pi_dist x y j)

lemma triple_bl (hψ : BL ψ) (hχ : BL χ) : BL (triple i k ψ χ) := by
  have h₁ := (bl_at (Sum.inl i.1 : Fin n ⊕ Fin m) hψ).mul (bl_at (Sum.inr i.2) hχ)
  have h₂ := (bl_at (Sum.inl i.1 : Fin n ⊕ Fin m) hχ).mul (bl_at (Sum.inr i.2) hψ)
  unfold triple
  simpa only [neg_one_mul, sub_eq_add_neg] using
    (h₁.add (h₂.const_mul (-1))).mul (bl_at (Sum.inl k) hψ)

/-- Outside the triple event the multiplier is locally zero. -/
lemma triple_eventually_zero (hψ : tsupport ψ ⊆ B) (hχ : tsupport χ ⊆ B)
    {z : Fin n ⊕ Fin m → Pt d q} (hz : z ∉ tripleSet B i k) :
    triple i k ψ χ =ᶠ[𝓝 (pos z)] fun _ => 0 := by
  have h0 (j : Fin n ⊕ Fin m) (hj : (z j).1 ∉ B) :
      ∀ᶠ x in 𝓝 (pos z), ψ (x j) = 0 ∧ χ (x j) = 0 := by
    have h := (continuous_apply j : Continuous (fun x : Fin n ⊕ Fin m → X d => x j)).tendsto (pos z)
    exact (h.eventually (notMem_tsupport_iff_eventuallyEq.mp (mt (@hψ _) hj))).and
      (h.eventually (notMem_tsupport_iff_eventuallyEq.mp (mt (@hχ _) hj)))
  simp only [tripleSet, mem_ofPred_eq, not_and_or] at hz
  rcases hz with hx | hy | hz
  · filter_upwards [h0 _ hx] with x h
    simp [triple, h]
  · filter_upwards [h0 _ hy] with x h
    simp [triple, h]
  · filter_upwards [h0 _ hz] with x h
    simp [triple, h]

/-- Only the three indicated particles can give nonzero derivatives. -/
lemma triple_deriv_support (hψ : tsupport ψ ⊆ B) (hχ : tsupport χ ⊆ B)
    (z : Fin n ⊕ Fin m → Pt d q) (j : Fin n ⊕ Fin m) (c : Fin d)
    (hne : lineDeriv ℝ (triple i k ψ χ) (pos z) (dirP j c) ≠ 0) :
    z ∈ tripleSet B i k ∧ (z j).1 ∈ B := by
  have hz : z ∈ tripleSet B i k := by
    by_contra hn
    apply hne
    rw [(triple_eventually_zero i k hψ hχ hn).lineDeriv_eq]
    simp [lineDeriv]
  refine ⟨hz, ?_⟩
  by_contra hj
  have hx : Sum.inl i.1 ≠ j := fun he => hj (he ▸ hz.1)
  have hy : Sum.inr i.2 ≠ j := fun he => hj (he ▸ hz.2.1)
  have hw : Sum.inl k ≠ j := fun he => hj (he ▸ hz.2.2)
  apply hne
  simp [lineDeriv, triple, dirP, hx, hy, hw]

end GCOT.Swap

namespace GCOT

open Swap

/-- Absolute integrability of the individual potential term, before
adding the gradient term. -/
lemma Swap.triple_potential_integrable {d q n m : ℕ} [NeZero d] [NeZero q]
    {s : Stat} {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞}
    (h : Γ.IsMinimizer ħ w) (_hħ : ħ ≠ 0) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hD : dirD w Γ.dens Γ.dens ≠ ∞)
    (i : Fin n × Fin m) (k : Fin n) (hk : k ≠ i.1)
    {ψ χ : X d → ℝ} (hψ : BL ψ) (hχ : BL χ) :
    Integrable (potential w i (triple i k ψ χ) (tens (Γ n).ψ (Γ m).ψ))
      (((Γ n).μ.prod (Γ m).μ).prod (confMeas d q (Fin n ⊕ Fin m))) := by
  have hα := triple_bl i k hψ hχ
  have hp := (tagged_potential ((Γ n).μ.prod (Γ m).μ) hw hwe (tagged_bl i hα)
    (tagged_odd i (triple_odd i k hk ψ χ)) (measurable_tens (Γ n).meas (Γ m).meas)
    (tens_pair_ne_top h hw hwe hD n m) i).1
  simpa only [tagged_self] using hp

/-- The equation of Step 2 in Theorem 3.21 for one ordered triple. -/
theorem GC.IsMinimizer.exc_swaps_triple {d q n m : ℕ} [NeZero d] [NeZero q]
    {s : Stat} {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞}
    (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hD : dirD w Γ.dens Γ.dens ≠ ∞)
    (i : Fin n × Fin m) (k : Fin n) (hk : k ≠ i.1)
    {ψ χ : X d → ℝ} (hψ : BL ψ) (hχ : BL χ) :
    let μ := (Γ n).μ.prod (Γ m).μ
    let u := tens (Γ n).ψ (Γ m).ψ
    let u' := fun z : ((Γ n).Ω × (Γ m).Ω) × (Fin n ⊕ Fin m → Pt d q) =>
      u (z.1, z.2 ∘ exchange i)
    let α := triple i k ψ χ
    let F := fun z => potential w i α u z + ħ^2 * Swap.current μ α u u' z
    Integrable F (μ.prod (confMeas d q (Fin n ⊕ Fin m))) ∧
      (∫ z, F z ∂μ.prod (confMeas d q (Fin n ⊕ Fin m))) = 0 :=
  h.exc_swaps_odd hħ hw hwe hD i (triple_bl i k hψ hχ) (triple_odd i k hk ψ χ)

end GCOT
end
