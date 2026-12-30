import GCOT.CanPhase
import GCOT.CanCut
import GCOT.CanConst

/-! # Statistics and interaction in the exchange of the two remainders -/
open MeasureTheory
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

namespace GCOT.CanRepair
open CanSwap
variable {d q N : ℕ} {s : Stat} {w : X d → ℝ≥0∞} {ħ : ℝ}

variable {P : Type} {V : P × (Fin N → Pt d q) → ℂ}
  {C : Comp d q s N} {i : Fin N} {r R p t : ℝ}

lemma adm (hV : s.Adm (Finset.univ.erase i) V) {S : Finset (Fin N ⊕ Fin N)}
    (hS : S ⊆ leftS N N ∨ S ⊆ (leftS N N)ᶜ) (hi : Sum.inl i ∉ S)
    {G : (Fin N ⊕ Fin N → X d) → ℝ}
    (hG : ∀ π σ, (∀ j, j ∉ S → Equiv.Perm.sumCongr π σ j = j) → ∀ x,
      G (x ∘ Equiv.Perm.sumCongr π σ) = G x) :
    s.Adm S (fun z => (G (pos z.2) : ℂ) * tens V C.ψ z) := by
  cases s
  · trivial
  intro ρ hρ p z
  have h1 : Set.MapsTo ρ (Set.range (Sum.inl : Fin N → Fin N ⊕ Fin N)) (Set.range Sum.inl) := by
    rintro _ ⟨a, rfl⟩
    rcases hS with hS | hS
    · rcases hb : ρ (Sum.inl a) with b | b
      · exact ⟨b, rfl⟩
      · exfalso
        have h2 : ρ (Sum.inr b) = Sum.inr b := hρ _ fun h => by simpa using hS h
        rw [← h2] at hb
        simpa using ρ.injective hb
    · exact ⟨a, (hρ _ fun h => by simpa using hS h).symm⟩
  obtain ⟨⟨σ₁, σ₂⟩, hσ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl h1
  have h2 : ρ = Equiv.Perm.sumCongr σ₁ σ₂ := hσ.symm
  subst h2
  have hi' : σ₁ i = i := Sum.inl.inj (hρ _ hi)
  have hm : ∀ k, k ∉ Finset.univ.erase i → σ₁ k = k := by simpa using hi'
  have hh := hV σ₁ hm p.1 (z ∘ Sum.inl)
  have e1 : (z ∘ (Equiv.Perm.sumCongr σ₁ σ₂ : Equiv.Perm (Fin N ⊕ Fin N))) ∘ Sum.inl
      = (z ∘ Sum.inl) ∘ σ₁ := by ext1 k; simp
  have e2 : (z ∘ (Equiv.Perm.sumCongr σ₁ σ₂ : Equiv.Perm (Fin N ⊕ Fin N))) ∘ Sum.inr
      = (z ∘ Sum.inr) ∘ σ₂ := by ext1 k; simp
  show (G (pos (z ∘ Equiv.Perm.sumCongr σ₁ σ₂)) : ℂ) * tens V C.ψ (p, z ∘ _)
    = _ * ((G (pos z) : ℂ) * tens V C.ψ (p, z))
  have h3 : G (pos (z ∘ Equiv.Perm.sumCongr σ₁ σ₂)) = G (pos z) := hG σ₁ σ₂ hρ (pos z)
  unfold tens
  rw [h3, e1, e2, hh, C.symm, Equiv.Perm.sign_sumCongr]
  simp only [Stat.sgn]
  push_cast
  ring

noncomputable def rate (C : Comp d q s N) (r R : ℝ) (i j : Fin N) := canL C r R (i,j)

lemma admissible (hV : s.Adm (Finset.univ.erase i) V) (C : Comp d q s N) (t r R : ℝ) :
    let g := canBranch (tens V C.ψ) (rate C r R i) t
    s.Adm (leftS N N)ᶜ (g none) ∧
    ∀ j, s.Adm ((group N (some (i,j))).erase (Sum.inr j)) (g (some j)) ∧
      s.Adm ((group N (some (i,j)))ᶜ.erase (Sum.inl i)) (g (some j)) := by
  intro g
  constructor
  · refine adm hV (Or.inr subset_rfl) (by simp) (G := smallG (rate C r R i) t none) ?_
    intro π σ hπ x
    have e : π i = i := Sum.inl.inj (hπ (.inl i) (by simp))
    simp only [smallG, rate, canL_perm, e]
    rw [Equiv.sum_comp σ (fun j => canL C r R (i,j) x ^ 2)]
  · intro j
    have h1 (S : Finset (Fin N ⊕ Fin N)) (hs : S ⊆ leftS N N ∨ S ⊆ (leftS N N)ᶜ)
        (hi : Sum.inl i ∉ S) (hj : Sum.inr j ∉ S) : s.Adm S (g (some j)) := by
      refine adm hV hs hi (G := smallG (rate C r R i) t (some j)) ?_
      intro π σ hπ x
      have e : π i = i := Sum.inl.inj (hπ _ hi)
      have e' : σ j = j := Sum.inr.inj (hπ _ hj)
      simp only [smallG, rate, canL_perm, e, e']
    constructor
    · apply h1 _ (Or.inl ?_) (by simp) (by simp)
      rintro (k | k) hk
      · simp
      · simp at hk
    · apply h1 _ (Or.inr ?_) (by simp) (by simp)
      rintro (k | k) hk
      · simp at hk
      · simp

lemma gain_bound (h : CanScale C r R p) {j : Fin N} {z : Fin N ⊕ Fin N → Pt d q}
    (hz : canL C r R (i,j) (pos z) ≠ 0) :
    gain w (i,j) z ≤ 2 * ((N-1:ℕ) : ℝ≥0∞) * supW w r := by
  refine gain_le (u := canL C r R) ?_ _ _ hz
  intro a x hx
  simp only [dist_eq_norm]
  exact ⟨fun _ hk => h.left hx hk, fun _ hk => h.right hx hk⟩

lemma branch_cost [MeasurableSpace P] (h : CanScale C r R p) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (μ : Measure P) [SFinite μ] {g : P × (Fin N ⊕ Fin N → Pt d q) → ℂ}
    (hg : Measurable g) (j : Fin N)
    (hs : ∀ z, g z ≠ 0 → canL C r R (i,j) (pos z.2) ≠ 0) :
    expect μ g (pairSum w (group N (some (i,j)))) +
      expect μ g (pairSum w (group N (some (i,j)))ᶜ) ≤
      expect μ g (fun z => pairSum w Finset.univ (z ∘ Sum.inr)) +
      expect μ g (fun z => pairSum w (Finset.univ.erase i) (z ∘ Sum.inl)) +
      2 * (2 * ((N-1:ℕ) : ℝ≥0∞) * supW w r) * mass μ g := by
  let A := 2 * ((N-1:ℕ) : ℝ≥0∞) * supW w r
  have m1 : Measurable fun z : Fin N ⊕ Fin N → Pt d q =>
      pairSum w Finset.univ (z ∘ Sum.inr) := (measurable_pairSum hw _).comp (by fun_prop)
  have m2 : Measurable fun z : Fin N ⊕ Fin N → Pt d q =>
      pairSum w (Finset.univ.erase i) (z ∘ Sum.inl) := (measurable_pairSum hw _).comp (by fun_prop)
  have hconst : 2*A*mass μ g = expect μ g (fun _ => 2*A) :=
    (lintegral_const_mul _ (hg.eNorm.pow_const 2)).symm
  rw [hconst, ← expect_add μ hg (measurable_pairSum hw _), ← expect_add μ hg m1,
    ← expect_add μ hg (m1.fun_add m2)]
  refine lintegral_mono fun a => ?_
  by_cases hz : g a = 0
  · simp [hz]
  refine mul_le_mul_left ?_ _
  let z := a.2
  have hgain : gain w (i,j) z ≤ A := gain_bound h (hs a hz)
  have er : pairSum w ((leftS N N)ᶜ.erase (Sum.inr j)) z ≤ pairSum w Finset.univ (z ∘ Sum.inr) := by
    have e := pairSum_insert hwe (Finset.notMem_erase (Sum.inr j) (leftS N N)ᶜ) z
    rw [Finset.insert_erase (by simp), pairSum_leftS_compl] at e
    rw [e]; exact le_self_add
  have el : pairSum w ((leftS N N).erase (Sum.inl i)) z =
      pairSum w (Finset.univ.erase i) (z ∘ Sum.inl) := by
    unfold pairSum
    symm
    refine Finset.sum_bij (fun k _ => Sum.inl k) (by simp) (by simp) ?_ ?_
    · rintro (k | k) hk
      · exact ⟨k, by simpa using hk, rfl⟩
      · simp at hk
    · intro k _
      refine Finset.sum_bij (fun l _ => Sum.inl l) (by simp) (by simp) ?_ (fun _ _ => rfl)
      rintro (l | l) hl
      · exact ⟨l, by simpa using hl, rfl⟩
      · simp at hl
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add er le_rfl) (mul_le_mul_right hgain 2))
  change pairSum w (group N (some (i,j))) z + pairSum w (group N (some (i,j)))ᶜ z = _
  rw [group_compl, group, pairSum_insert hwe (by simp), pairSum_insert hwe (by simp), el]
  unfold gain
  ring

end GCOT.CanRepair

