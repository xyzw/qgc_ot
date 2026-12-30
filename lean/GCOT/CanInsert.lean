import GCOT.CanFill

/-! # Cost, density and kinetic energy of the second copy and the displaced particle -/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
set_option maxHeartbeats 1200000

namespace GCOT.CanEx
variable {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {C : Comp d q s N}

variable {u : Fin N → (I N → X d) → ℝ} {r t M : ℝ} {L : ℝ≥0}

lemma insert (B : Comp d q s 1) (C : Comp d q s N) (ħ : ℝ)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hk : C.kinetic ≠ ∞)
    (hu : EquivRate u) (hs : Clear s u) (hr : Far r u)
    (hL : ∀ i, LipschitzWith L (u i)) (hM : ∀ i x, |u i x| ≤ M) (hM0 : 0 ≤ M)
    (ht : 0 ≤ t) (htM : t * (N * M ^ 2) ≤ 1 / 2) :
    ∃ (A : Comp d q s N) (E : Comp d q s 1),
      A.trace = B.trace * C.trace ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ →
        (∫⁻ x, φ x ∂A.dens) + (∫⁻ x, φ x ∂E.dens) = B.trace * (∫⁻ x, φ x ∂C.dens) +
          ENNReal.ofReal t * ∑ j, expect (B.μ.prod C.μ) (tens B.ψ C.ψ)
            (fun z => ENNReal.ofReal (u j (pos z) ^ 2) * φ (z (.inl 0)).1)) ∧
      A.energy ħ w + E.energy ħ w ≤ B.trace * C.energy ħ w +
        (((N-1 : ℕ) : ℝ≥0∞) * supW w r) * E.trace +
        ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal t * ∑ j, charge (B.μ.prod C.μ) (tens B.ψ C.ψ) (u j) +
          ENNReal.ofReal t * (ENNReal.ofReal t * err d N M L (B.trace * C.trace))) := by
  let μ := B.μ.prod C.μ
  let f := tens B.ψ C.ψ
  let g := canBranch f u t
  have hf : Measurable f := measurable_tens B.meas C.meas
  have hf' : mass μ f = B.trace * C.trace := mass_tens B C
  have hf₀ : mass μ f ≠ ∞ := hf'.trans_ne (ENNReal.mul_ne_top B.trace_ne_top C.trace_ne_top)
  have hg (o) : Measurable (g o) := measurable_canBranch hf hL o
  have hex : ∀ H : (I N → Pt d q) → ℝ≥0∞, Measurable H →
      expect μ (g none) H + ∑ j, expect μ (g (some j)) H = expect μ f H := by
    intro H hH
    exact (Fintype.sum_option _).symm.trans (sum_canBranch μ hf hL hM ht htM hH)
  have hm : mass μ (g none) + ∑ j, mass μ (g (some j)) = B.trace * C.trace := by
    simp_rw [mass_eq_expect]; rw [hex 1 measurable_one, ← mass_eq_expect, hf']
  have hgf (o) : mass μ (g o) ≠ ∞ := by
    have h1 := Finset.single_le_sum (f := fun o => mass μ (g o)) (fun _ _ => zero_le) (Finset.mem_univ o)
    rw [Fintype.sum_option, hm] at h1
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top B.trace_ne_top C.trace_ne_top) h1
  obtain ⟨ha, ha'⟩ := loc_adm B C t hu
  obtain ⟨A₀, a1, a2, a3, a4⟩ := Comp.extract_fixed μ (host N) (host_card N) (hg none) (hgf none) ha
  choose D F h1 h2 h3 h4 h5 using fun j =>
    place_branch μ j (hg (some j)) (hgf (some j)) (ha' j) (loc_excl hs j t f) hw hwe
      (r := r) fun z hz => hr j (pos z.2) (loc_ne _ _ hz)
  obtain ⟨A, htA, hdA, heA⟩ := Comp.exists_sum_same ħ hw Finset.univ D
  obtain ⟨E, htE, hdE, heE⟩ := Comp.exists_sum_same ħ hw Finset.univ F
  refine ⟨A₀.add A, E, ?_, ?_, ?_⟩
  · rw [Comp.trace_add, a1, htA]
    simp_rw [h1]
    exact hm
  · intro φ hφ
    have e : (oneSum φ (host N) : (I N → Pt d q) → ℝ≥0∞) = fun z => oneSum φ Finset.univ (z ∘ Sum.inr) := by
      ext1 z; unfold oneSum host; rw [sum_leftS_compl]; rfl
    have b : expect μ f (oneSum φ (host N)) = B.trace * ∫⁻ x, φ x ∂C.dens := by
      rw [e, C.lintegral_dens hφ]
      exact expect_tens_right B C (measurable_oneSum hφ _)
    rw [Comp.dens_add, hdA, hdE, lintegral_add_measure, lintegral_finsetSum_measure, lintegral_finsetSum_measure,
      a2 φ hφ, add_assoc, ← Finset.sum_add_distrib]
    simp_rw [fun j => h3 j φ hφ]
    rw [Finset.sum_add_distrib, ← add_assoc, hex _ (measurable_oneSum hφ _), b, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => expect_canBranch_some μ ht j _)
  · have he : (A₀.add A).energy ħ w + E.energy ħ w ≤
        A₀.energy ħ w + ∑ j, ((D j).energy ħ w + (F j).energy ħ w) := by
      rw [Finset.sum_add_distrib, ← add_assoc]
      exact add_le_add ((add_energy ħ hw A₀ A).trans (add_le_add le_rfl heA)) heE
    have hc : A₀.cost w + ∑ j, ((D j).cost w + (F j).cost w) ≤
        B.trace * C.cost w + (((N-1 : ℕ) : ℝ≥0∞) * supW w r) * E.trace := by
      have e : (pairSum w (host N) : (I N → Pt d q) → ℝ≥0∞) = fun z => pairSum w Finset.univ (z ∘ Sum.inr) :=
        funext fun z => pairSum_leftS_compl w z
      have b : expect μ f (pairSum w (host N)) = B.trace * (2 * C.cost w) := by
        rw [e, C.two_mul_cost hw hwe]
        exact expect_tens_right B C (measurable_pairSum hw _)
      apply (ENNReal.mul_le_mul_iff_right (show (2 : ℝ≥0∞) ≠ 0 by simp) (by simp)).mp
      rw [mul_add, a3 _ hw hwe, Finset.mul_sum]
      refine (add_le_add le_rfl (Finset.sum_le_sum fun j _ => h4 j)).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← add_assoc, hex _ (measurable_pairSum hw _), b, htE]
      simp_rw [h2]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hk' (k) : kinOne μ (.inr k) f = B.trace * kinOne C.μ k C.ψ := kinOne_tens_inr B.μ C.μ B.meas C.meas k
    have hkf (k) : kinOne μ (.inr k) f ≠ ∞ := by
      rw [hk']
      exact ENNReal.mul_ne_top B.trace_ne_top (ne_top_of_le_ne_top hk
        (Finset.single_le_sum (f := fun k => kinOne C.μ k C.ψ) (fun _ _ => zero_le) (Finset.mem_univ k)))
    have hkin := (add_le_add a4 (Finset.sum_le_sum fun j _ => h5 j)).trans
      (loc_kin μ hf hf₀ hL hM hM0 ht htM hkf)
    simp_rw [hk'] at hkin
    rw [← Finset.mul_sum, hf'] at hkin
    refine he.trans ?_
    simp only [Comp.energy, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_add_distrib] at hkin hc
    unfold Comp.kinetic at hkin
    unfold Comp.kinetic
    exact le_trans (le_of_eq (by ring)) ((add_le_add (mul_le_mul_right hkin (ENNReal.ofReal (ħ ^ 2)))
      hc).trans (le_of_eq (by ring!)))

end GCOT.CanEx
