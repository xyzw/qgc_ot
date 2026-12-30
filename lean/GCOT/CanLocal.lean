import GCOT.CanLocalAsym

/-!
# Localization of the two incoming particles

Separate the two marks by independent continuous families of balls.
The first localization preserves the separation needed for the second.
The final error can be made arbitrarily close to the Dirichlet infimum.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option maxHeartbeats 1200000

namespace GCOT

variable {d q N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    {T : Finset ι} {i j : ι} {g : P × (ι → Pt d q) → ℂ} {r : ℝ}

namespace CanLocal

lemma two_groups {Φ : X d → X d → ℝ} {b : ℝ≥0∞} (h : LocFam (fun _ => r) b Φ)
    (hc : T.card = N) (hc' : Tᶜ.card = N) (hi : i ∈ T) (hj : j ∈ Tᶜ)
    (hg : Measurable g) (hfin : mass μ g ≠ ∞) (ha : Stat.fermion.Adm (T.erase i) g)
    (hb : Stat.fermion.Adm (Tᶜ.erase j) g)
    (hsep : ∀ z, g z ≠ 0 → (∀ k ∈ T, k ≠ i → r ≤ ‖(z.2 i).1 - (z.2 k).1‖) ∧
      (∀ k ∈ Tᶜ, k ≠ j → r ≤ ‖(z.2 j).1 - (z.2 k).1‖)) :
    ∃ A : Comp d q .fermion N, A.trace = 2 * mass μ g ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ →
        (∫⁻ x, φ x ∂A.dens) = expect μ g (oneSum φ Finset.univ)) ∧
      (∀ w : X d → ℝ≥0∞, Measurable w → (∀ x, w (-x) = w x) →
        2 * A.cost w = expect μ g (pairSum w T) + expect μ g (pairSum w Tᶜ)) ∧
      A.kinetic ≤ kin μ g + 2 * b * ENNReal.ofReal (1 / r ^ 2) * mass μ g := by
  let Q : (ι → Pt d q) → Prop := fun z => ∀ k ∈ Tᶜ, k ≠ j → r ≤ ‖(z j).1 - (z k).1‖
  have hdis : Disjoint (Tᶜ.erase j) T :=
    Disjoint.mono_left (Finset.erase_subset _ _) disjoint_compl_left
  have hQ : ∀ p ∈ T, ∀ x, Q (x ∘ Equiv.swap i p) → Q x := by
    intro p hp x hx k hk hkj
    have eq : ∀ m ∈ Tᶜ, Equiv.swap i p m = m := by
      intro m hm
      have hm' := Finset.mem_compl.mp hm
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hm' (e.symm ▸ hi)) (fun e => hm' (e.symm ▸ hp))
    simpa only [Function.comp_apply, eq j hj, eq k hk] using hx k hk hkj
  obtain ⟨F, hm, hf, hf', hq, hex, hk⟩ := one_group μ h hi hdis hg hfin ha hb
    (fun z hz => (hsep z hz).1) Q (fun z hz => (hsep z hz).2) hQ
  let ν := (volume : Measure (X d)).prod μ
  have mf : mass ν F = mass μ g := by
    rw [mass_eq_expect, mass_eq_expect]; exact hex 1 measurable_one (fun _ _ _ => rfl)
  obtain ⟨G, hm', hga, hgb, _, hex', hk'⟩ := one_group ν h hj disjoint_compl_right hm
    (mf.trans_ne hfin) hf' hf hq (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
  let ν' := (volume : Measure (X d)).prod ν
  have ex : ∀ O : (ι → Pt d q) → ℝ≥0∞, Measurable O →
      (∀ π : Equiv.Perm ι, (∀ k, k ∈ T ↔ π k ∈ T) → ∀ z, O (z ∘ π) = O z) →
      expect ν' G O = expect μ g O := by
    intro O hO hp
    refine (hex' O hO ?_).trans (hex O hO ?_)
    · exact fun p h => hp _ fun k => by simpa using not_congr (swap_preserves hj h k)
    · exact fun p h => hp _ (swap_preserves hi h)
  have mg : mass ν' G = mass μ g := by
    rw [mass_eq_expect, mass_eq_expect]; exact ex 1 measurable_one (fun _ _ _ => rfl)
  obtain ⟨A, a1, a2, a3, a4⟩ := extract_both (s := .fermion) ν' hc hc' hm'
    (mg.trans_ne hfin) hgb hga
  refine ⟨A, by rw [a1, mg], ?_, ?_, ?_⟩
  · intro φ hφ
    exact (a2 φ hφ).trans (ex _ (measurable_oneSum hφ _) (fun π _ => oneSum_univ_comp φ π))
  · intro w hw hwe
    rw [a3 w hw hwe, ex _ (measurable_pairSum hw _) (fun _ hp => pairSum_comp w hp),
      ex _ (measurable_pairSum hw _) (fun π hp =>
        pairSum_comp w (π := π) (S := Tᶜ) (fun k => by simpa using not_congr (hp k)))]
  · refine (a4.trans hk').trans ?_
    rw [mf]
    refine (add_le_add hk le_rfl).trans (le_of_eq ?_)
    ring

lemma near_dirichlet {Y : ℝ≥0∞} (hY : Y ≠ ∞) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ χ : X d → ℝ, DirBall χ ∧
      2 * (4 * ∫⁻ v, gradSq χ v) * ENNReal.ofReal (1 / r ^ 2) * Y ≤
      2 * (4 * lam1 d) * ENNReal.ofReal (1 / r ^ 2) * Y + δ := by
  let B := 2 * 4 * ENNReal.ofReal (1 / r ^ 2) * Y
  have hB : B ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (by norm_num)) ENNReal.ofReal_ne_top) hY
  have he : B * lam1 d = ⨅ χ : {χ : X d → ℝ // DirBall χ}, B * ∫⁻ v, gradSq χ.1 v := by
    rcases eq_or_ne B 0 with h0 | h0
    · simp [h0]
    · exact ENNReal.mul_iInf_of_ne h0 hB
  have hlt := ENNReal.lt_add_right (ENNReal.mul_ne_top hB (lam1_ne_top (d := d))) hδ.ne'
  nth_rewrite 1 [he] at hlt
  obtain ⟨χ, hχ⟩ := iInf_lt_iff.1 hlt
  refine ⟨χ.1, χ.2, ?_⟩
  unfold B at hχ
  convert hχ.le using 1 <;> ring

end CanLocal

/-- The two canonical groups, with the sum of their densities preserved. -/
theorem canonical_regroup {s : Stat} (hr : 0 < r) (hc : T.card = N) (hc' : Tᶜ.card = N)
    (hi : i ∈ T) (hj : j ∈ Tᶜ) (hg : Measurable g) (hfin : mass μ g ≠ ∞)
    (ha : s.Adm (T.erase i) g) (hb : s.Adm (Tᶜ.erase j) g)
    (hsep : ∀ z, g z ≠ 0 → (∀ k ∈ T, k ≠ i → r ≤ ‖(z.2 i).1 - (z.2 k).1‖) ∧
      (∀ k ∈ Tᶜ, k ≠ j → r ≤ ‖(z.2 j).1 - (z.2 k).1‖))
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ A : Comp d q s N, A.trace = 2 * mass μ g ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ →
        (∫⁻ x, φ x ∂A.dens) = expect μ g (oneSum φ Finset.univ)) ∧
      (∀ w : X d → ℝ≥0∞, Measurable w → (∀ x, w (-x) = w x) →
        2 * A.cost w = expect μ g (pairSum w T) + expect μ g (pairSum w Tᶜ)) ∧
      A.kinetic ≤ kin μ g + 2 * s.bC d * ENNReal.ofReal (1 / r ^ 2) * mass μ g + δ := by
  cases s with
  | boson =>
    obtain ⟨A, a, e, c, k⟩ := CanLocal.extract_both (s := .boson) μ hc hc' hg hfin trivial trivial
    exact ⟨A, a, e, c, k.trans ((le_add_right le_rfl).trans (le_add_right le_rfl))⟩
  | fermion =>
    obtain ⟨χ, hχ, hbound⟩ := CanLocal.near_dirichlet (d := d) (r := r) hfin hδ
    obtain ⟨A, a, e, c, k⟩ := CanLocal.two_groups μ (locFam_const hχ hr)
      hc hc' hi hj hg hfin ha hb hsep
    refine ⟨A, a, e, c, k.trans ?_⟩
    rw [add_assoc]
    exact add_le_add le_rfl hbound

end GCOT
