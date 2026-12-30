import GCOT.Antisym

/-!
# Antisymmetrizing the two new groups

The two antisymmetrizations act on disjoint sets. In particular, the first
operation preserves the separation required to perform the second one.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal


namespace GCOT

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Type} [MeasurableSpace P]

omit [MeasurableSpace P] in
lemma Excl.asym_disjoint {T S : Finset ι} {i j : ι} {U : Pt d q → Prop}
    {g : P × (ι → Pt d q) → ℂ} (hv : Excl S j U g) (hTS : Disjoint T S)
    (hi : i ∈ T) (hj : j ∈ S) : Excl S j U (asym T i g) := by
  intro z hz
  unfold asym at hz
  obtain ⟨p, hp, hp'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hz)
  have he := hv _ (right_ne_zero_of_mul hp')
  have hfix : ∀ k ∈ S, Equiv.swap i p k = k := by
    intro k hk
    exact Equiv.swap_apply_of_ne_of_ne
      (fun e => Finset.disjoint_left.1 hTS hi (e ▸ hk))
      (fun e => Finset.disjoint_left.1 hTS hp (e ▸ hk))
  exact ⟨by simpa [hfix j hj] using he.1, fun k hk hkj => by
    simpa [hfix k hk] using he.2 k hk hkj⟩

lemma swap_preserves {T : Finset ι} {i p : ι} (hi : i ∈ T) (hp : p ∈ T) (j : ι) :
    j ∈ T ↔ Equiv.swap i p j ∈ T := by
  refine ⟨fun hj => swap_mem hi hp hj, fun hj => ?_⟩
  simpa using swap_mem hi hp hj

/-- Antisymmetrize both groups without increasing kinetic energy. -/
theorem double_asym {T : Finset ι} {i j : ι} {U V : Pt d q → Prop}
    {g : P × (ι → Pt d q) → ℂ} (μ : Measure P) [SFinite μ] (hi : i ∈ T) (hj : j ∈ Tᶜ)
    (hg : Measurable g) (ha : Stat.fermion.Adm (T.erase i) g)
    (hb : Stat.fermion.Adm (Tᶜ.erase j) g) (hu : Excl T i U g) (hv : Excl Tᶜ j V g) :
    ∃ F, Measurable F ∧ Stat.fermion.Adm T F ∧ Stat.fermion.Adm Tᶜ F ∧
      (∀ O : (ι → Pt d q) → ℝ≥0∞, Measurable O →
        (∀ π : Equiv.Perm ι, (∀ j, j ∈ T ↔ π j ∈ T) → ∀ z, O (z ∘ π) = O z) →
        expect μ F O = expect μ g O) ∧ kin μ F ≤ kin μ g := by
  have hm : Measurable (asym T i g) := measurable_asym hg
  have hv' := hv.asym_disjoint disjoint_compl_right hi hj
  have hdis : Disjoint (Tᶜ.erase j) T :=
    Disjoint.mono_left (Finset.erase_subset _ _) disjoint_compl_left
  refine ⟨asym Tᶜ j (asym T i g), measurable_asym hm,
    adm_asym_of_disjoint disjoint_compl_right hj (adm_asym hi ha),
    adm_asym hj (adm_asym_of_disjoint hdis hi hb), ?_,
    (kin_asym_le μ hv' hj hm).trans (kin_asym_le μ hu hi hg)⟩
  intro O hO hOs
  refine (expect_asym μ hv' hj hm hO ?_).trans (expect_asym μ hu hi hg hO ?_)
  · exact fun p hp => hOs _ fun k => by simpa using not_congr (swap_preserves hj hp k)
  · exact fun p hp => hOs _ (swap_preserves hi hp)

end GCOT
