import GCOT.CanLocalKin
import GCOT.CanSwapAsym
import GCOT.CanBase

/-!
# Antisymmetrization after continuous localization

The exclusion region depends on the localization center. We therefore compare
kinetic energies and expectations for each center separately, then integrate.
The second group is unaffected by this operation.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option maxHeartbeats 1000000

namespace GCOT.CanLocal

variable {d q N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    {Φ : X d → X d → ℝ} {b : ℝ≥0∞} {r : ℝ} {g : P × (ι → Pt d q) → ℂ}
    {S T : Finset ι} {i j : ι}

omit [Fintype ι] [DecidableEq ι] in
lemma unpack {A : Type} [MeasurableSpace A] {F : A → P × (ι → Pt d q) → ℂ}
    (hm : Measurable (packed F)) : Measurable (Function.uncurry F) := by
  let e := (MeasurableEquiv.prodAssoc (α := A) (β := P) (γ := ι → Pt d q)).symm
  have eq : Function.uncurry F = packed F ∘ e := rfl
  rw [eq]
  exact hm.comp e.measurable

/-- One fermionic group. An extra property of the support, invariant under
swapping inside the group, passes to the new family. -/
lemma one_group (h : LocFam (fun _ => r) b Φ) (hi : i ∈ T) (hdis : Disjoint S T)
    (hg : Measurable g) (hfin : mass μ g ≠ ∞) (ha : Stat.fermion.Adm (T.erase i) g)
    (hb : Stat.fermion.Adm S g)
    (hsep : ∀ z, g z ≠ 0 → ∀ k ∈ T, k ≠ i → r ≤ ‖(z.2 i).1 - (z.2 k).1‖)
    (Q : (ι → Pt d q) → Prop) (hQ : ∀ z, g z ≠ 0 → Q z.2)
    (hQp : ∀ p ∈ T, ∀ x, Q (x ∘ Equiv.swap i p) → Q x) :
    ∃ F : (X d × P) × (ι → Pt d q) → ℂ, Measurable F ∧
      Stat.fermion.Adm T F ∧ Stat.fermion.Adm S F ∧
      (∀ z, F z ≠ 0 → Q z.2) ∧
      (∀ O : (ι → Pt d q) → ℝ≥0∞, Measurable O →
        (∀ p ∈ T, ∀ x, O (x ∘ Equiv.swap i p) = O x) →
        expect (volume.prod μ) F O = expect μ g O) ∧
      kin (volume.prod μ) F ≤ kin μ g + b * ENNReal.ofReal (1 / r ^ 2) * mass μ g := by
  let v := mask Φ i g
  let F : X d → P × (ι → Pt d q) → ℂ := fun a => asym T i (v a)
  have hv : Measurable (Function.uncurry v) := meas_mask h i hg
  have hvm : ∀ a, Measurable (v a) := fun a => hv.comp measurable_prodMk_left
  have eqF : packed F = asym T i (packed v) := rfl
  have hm : Measurable (Function.uncurry F) := by
    have hpack : Measurable (packed F) := by
      rw [eqF]
      exact measurable_asym (measurable_packed hv)
    exact unpack (F := F) hpack
  have he : ∀ a, Excl T i (fun z : Pt d q => Φ z.1 a ≠ 0) (v a) := by
    intro a z hz
    have hn : Φ (z.2 i).1 a ≠ 0 ∧ g z ≠ 0 := by
      simpa [v, mask, smul_eq_zero] using hz
    refine ⟨hn.1, fun k hk hki hk' => ?_⟩
    have he := h.excl _ _ _ hn.1 hk'
    rw [dist_eq_norm] at he
    exact (not_lt.mpr (hsep z hn.2 k hk hki)) he
  have hmul : ∀ R : Finset ι, i ∉ R → Stat.fermion.Adm R g → Stat.fermion.Adm R (packed v) := by
    intro R hir hr π hπ p x
    change Φ ((x ∘ π) i).1 p.1 • g (p.2, x ∘ π) =
      _ * (Φ (x i).1 p.1 • g (p.2, x))
    rw [Function.comp_apply, hπ _ hir, hr π hπ, mul_smul_comm]
  have h₁ := adm_asym hi (hmul _ (Finset.notMem_erase _ _) ha)
  have h₂ := adm_asym_of_disjoint hdis hi
    (hmul _ (fun h => Finset.disjoint_left.1 hdis h hi) hb)
  refine ⟨packed F, measurable_packed hm, by rw [eqF]; exact h₁, by rw [eqF]; exact h₂, ?_, ?_, ?_⟩
  · intro z hz
    change asym T i (v z.1.1) (z.1.2, z.2) ≠ 0 at hz
    unfold asym at hz
    obtain ⟨p, hp, hp'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hz)
    apply hQp p hp
    refine hQ (z.1.2, z.2 ∘ Equiv.swap i p) ?_
    intro h0
    apply right_ne_zero_of_mul hp'
    simp only [v, mask, h0, smul_zero]
  · intro O hO hs
    rw [packed_expect μ volume hm hO, ← mask_expect μ h i hg hO]
    exact lintegral_congr fun a => expect_asym μ (he a) hi (hvm a) hO hs
  · refine le_trans ?_ (mask_kin μ h i hg hfin)
    rw [packed_kin μ volume hm, packed_kin μ volume hv]
    exact lintegral_mono fun a => kin_asym_le μ (he a) hi (hvm a)

/-- Recover two components from a family on the two regrouped sets. -/
lemma extract_both {s : Stat} (hc : T.card = N) (hc' : Tᶜ.card = N)
    (hg : Measurable g) (hfin : mass μ g ≠ ∞) (ha : s.Adm T g) (hb : s.Adm Tᶜ g) :
    ∃ A : Comp d q s N, A.trace = 2 * mass μ g ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ →
        (∫⁻ x, φ x ∂A.dens) = expect μ g (oneSum φ Finset.univ)) ∧
      (∀ w : X d → ℝ≥0∞, Measurable w → (∀ x, w (-x) = w x) →
        2 * A.cost w = expect μ g (pairSum w T) + expect μ g (pairSum w Tᶜ)) ∧
      A.kinetic ≤ kin μ g := by
  obtain ⟨A, a1, a2, a3, a4⟩ := Comp.extract_fixed μ T hc hg hfin ha
  obtain ⟨B, b1, b2, b3, b4⟩ := Comp.extract_fixed μ Tᶜ hc' hg hfin hb
  refine ⟨A.add B, ?_, ?_, ?_, ?_⟩
  · rw [Comp.trace_add, a1, b1, two_mul]
  · intro φ hφ
    rw [Comp.dens_add, lintegral_add_measure, a2 _ hφ, b2 _ hφ,
      ← expect_add μ hg (measurable_oneSum hφ _)]
    exact congrArg _ (funext fun z => Finset.sum_add_sum_compl T (fun i => φ (z i).1))
  · intro w hw hwe
    rw [Comp.cost_add hw, mul_add, a3 _ hw hwe, b3 _ hw hwe]
  · refine (Comp.kinetic_add_le _ _).trans ((add_le_add a4 b4).trans (le_of_eq ?_))
    exact Finset.sum_add_sum_compl T _

end GCOT.CanLocal


