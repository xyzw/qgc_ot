import GCOT.CanRemove

/-!
# Splitting off the outgoing particle of the second copy

The inserted particle has label `inl 0`. For branch `j` we keep it with
the old particles other than `inr j`, and extract `inr j` as a separate
one-particle component. The latter will be used in the final exchange.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
set_option maxHeartbeats 1200000

namespace GCOT.CanEx
variable {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {C : Comp d q s N}

abbrev I (N : ℕ) := Fin 1 ⊕ Fin N

def host (N : ℕ) : Finset (I N) := (leftS 1 N)ᶜ

def stay (j : Fin N) := (host N).erase (Sum.inr j)

def group (j : Fin N) := insert (Sum.inl (0 : Fin 1)) (stay j)

@[simp] lemma mem_host (j : Fin N) : Sum.inr j ∈ host N := by simp [host]

@[simp] lemma inl_out (i : Fin 1) : Sum.inl i ∉ host N := by simp [host]

lemma host_card (N : ℕ) : (host N).card = N := by
  have h := sum_leftS_compl 1 N (fun _ => (1 : ℕ))
  simpa [host] using h

lemma stays_card (j : Fin N) : (stay j).card = N-1 := by
  rw [stay, Finset.card_erase_of_mem (mem_host j), host_card]

lemma group_card (j : Fin N) : (group j).card = N := by
  rw [group, Finset.card_insert_of_notMem (by simp [stay]), stays_card]
  have := j.isLt
  omega

lemma group_eq (j : Fin N) : group j = Finset.univ.erase (Sum.inr j) := by
  ext i
  rcases i with i|i
  · simp [group, Subsingleton.elim i 0]
  · simp [group, stay]

lemma group_compl (j : Fin N) : (group j)ᶜ = {Sum.inr j} := by
  ext i
  simp [group_eq]

lemma pair_bound {r : ℝ} (hwe : ∀ x, w (-x) = w x) (j : Fin N) (z : I N → Pt d q)
    (h : ∀ k, k ≠ j → r ≤ ‖(z (.inl 0)).1 - (z (.inr k)).1‖) :
    pairSum w (group j) z ≤ pairSum w (host N) z + 2 * (((N-1 : ℕ) : ℝ≥0∞) * supW w r) := by
  rw [group, pairSum_insert hwe (by simp [stay])]
  refine add_le_add ?_ (mul_le_mul_right ?_ _)
  · rw [← Finset.insert_erase (mem_host j) (s := host N)] -- the inserted term is nonnegative
    rw [pairSum_insert hwe (Finset.notMem_erase _ _)]
    exact
      (le_self_add : pairSum w (stay j) z ≤ pairSum w (stay j) z +
        2 * ∑ k ∈ stay j, w ((z (.inr j)).1 - (z k).1))
  · calc
      _ ≤ ∑ _k ∈ stay j, supW w r := by
        refine Finset.sum_le_sum fun k hk => ?_
        rcases k with k|k
        · simp [stay] at hk
        · exact le_supW w (h k (by simpa [stay] using hk))
      _ = _ := by rw [Finset.sum_const, stays_card, nsmul_eq_mul]

lemma singleton_adm {P : Type} (s : Stat) (i : I N) (f : P × (I N → Pt d q) → ℂ) :
    s.Adm {i} f := by
  cases s with
  | boson => trivial
  | fermion =>
    intro π hπ p z
    have he : π = 1 := by
      ext j
      change π j = j
      by_cases hj : j = i
      · subst j
        by_contra h
        exact h (π.injective (hπ (π i) (by simpa using h)))
      · exact hπ j (by simpa using hj)
    subst π
    simp

section
variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ] {f : P × (I N → Pt d q) → ℂ}

lemma regroup (j : Fin N) (hf : Measurable f) (ha : s.Adm (stay j) f)
    (hex : s = .fermion → ∃ U, Excl (group j) (.inl 0) U f) :
    ∃ g, Measurable g ∧ s.Adm (group j) g ∧
      (∀ O : (I N → Pt d q) → ℝ≥0∞, Measurable O →
        (∀ π : Equiv.Perm (I N), (∀ k, k ∈ group j ↔ π k ∈ group j) → ∀ z, O (z ∘ π) = O z) →
        expect μ g O = expect μ f O) ∧ kin μ g ≤ kin μ f := by
  cases s with
  | boson => exact ⟨f, hf, trivial, fun _ _ _ => rfl, le_rfl⟩
  | fermion =>
    obtain ⟨U, hU⟩ := hex rfl
    have hi : Sum.inl 0 ∈ group j := by simp [group]
    have he : (group j).erase (.inl 0) = stay j := Finset.erase_insert (by simp [stay])
    refine ⟨_, measurable_asym hf, ?_, ?_, kin_asym_le μ hU hi hf⟩
    · exact adm_asym hi (by rw [he]; exact ha)
    · intro O hO hsym
      refine expect_asym μ hU hi hf hO fun k hk => hsym _ fun l => ⟨fun h => swap_mem hi hk h, fun h => ?_⟩
      simpa using swap_mem hi hk h

lemma place_branch (j : Fin N) (hf : Measurable f) (hfin : mass μ f ≠ ∞)
    (ha : s.Adm (stay j) f) (hex : s = .fermion → ∃ U, Excl (group j) (.inl 0) U f)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {r : ℝ}
    (hsep : ∀ z, f z ≠ 0 → ∀ k, k ≠ j → r ≤ ‖(z.2 (.inl 0)).1 - (z.2 (.inr k)).1‖) :
    ∃ (A : Comp d q s N) (E : Comp d q s 1),
      A.trace = mass μ f ∧ E.trace = mass μ f ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ →
        (∫⁻ x, φ x ∂A.dens) + (∫⁻ x, φ x ∂E.dens) =
          expect μ f (oneSum φ (host N)) + expect μ f (fun z => φ (z (.inl 0)).1)) ∧
      2 * (A.cost w + E.cost w) ≤ expect μ f (pairSum w (host N)) +
        2 * ((((N-1 : ℕ) : ℝ≥0∞) * supW w r) * mass μ f) ∧
      A.kinetic + E.kinetic ≤ kin μ f := by
  obtain ⟨g, hg, hga, e, gk⟩ := regroup μ j hf ha hex
  have gm : mass μ g = mass μ f := by
    rw [mass_eq_expect, mass_eq_expect, e 1 measurable_one (fun _ _ _ => rfl)]
  have gf := gm.trans_ne hfin
  obtain ⟨A, a1, a2, a3, a4⟩ := Comp.extract_fixed μ (group j) (group_card j) hg gf hga
  obtain ⟨E, b1, b2, b3, b4⟩ := Comp.extract_fixed (N := 1) μ (group j)ᶜ (by simp [group_compl]) hg gf
    (show s.Adm _ g from by rw [group_compl]; exact singleton_adm s _ _)
  refine ⟨A, E, a1.trans gm, b1.trans gm, ?_, ?_, ?_⟩
  · intro φ hφ
    rw [a2 _ hφ, b2 _ hφ, ← expect_add μ hg (measurable_oneSum hφ _)]
    have un : (fun z : I N → Pt d q => oneSum φ (group j) z + oneSum φ (group j)ᶜ z) = oneSum φ Finset.univ :=
      funext fun z => Finset.sum_add_sum_compl (group j) _
    rw [un, e _ (measurable_oneSum hφ _) (fun π _ => oneSum_univ_comp φ π),
      ← expect_add μ hf (measurable_oneSum hφ _)]
    exact congrArg _ (funext fun z => oneSum_insert_inl φ z)
  · rw [mul_add, a3 w hw hwe, b3 w hw hwe, e _ (measurable_pairSum hw _) (fun π hπ => pairSum_comp w hπ),
        group_compl]
    have hzero : expect μ g (pairSum w {Sum.inr j}) = 0 := by simp [expect, pairSum]
    rw [hzero, add_zero]
    have hm : Measurable fun z => pairSum w (host N) z.2 * ‖f z‖ₑ ^ 2 :=
      ((measurable_pairSum hw _).comp measurable_snd).mul (hf.eNorm.pow_const 2)
    unfold expect mass
    rw [← lintegral_const_mul _ (hf.eNorm.pow_const 2),
      ← lintegral_const_mul _ ((hf.eNorm.pow_const 2).const_mul _),
      ← lintegral_add_left hm]
    refine lintegral_mono fun z => ?_
    by_cases hz : f z = 0
    · simp [hz]
    exact (mul_le_mul_left (pair_bound hwe j z.2 (hsep z hz)) _).trans (le_of_eq (by ring))
  · refine (add_le_add a4 b4).trans ((le_of_eq ?_).trans gk)
    exact Finset.sum_add_sum_compl (group j) _
end

end GCOT.CanEx
