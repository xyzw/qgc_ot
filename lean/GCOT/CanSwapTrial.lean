import GCOT.CanSwapCore
import GCOT.CanSwapAsym

/-!
# Fixed-particle exchanges with separated marks

We discard the nonnegative interaction lost by the second copy and bound
the new interactions on the support of the amplitude. For fermions we
first require an excluding set for each mark.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option maxHeartbeats 800000

namespace GCOT

open CanSwap

variable {d q N : ℕ} {s : Stat}

/-- Form of the exchange bound to which localization adds a constant. -/
def CanSwap.Bound (J : Measure (Fin N ⊕ Fin N → X d)) (ħ : ℝ) (w : X d → ℝ≥0∞)
    (u : Fin N × Fin N → (Fin N ⊕ Fin N → X d) → ℝ) (B : ℝ≥0∞) : Prop :=
  ∑ i, ∫⁻ x, ENNReal.ofReal (u i x ^ 2) * selfP w i.1 (x ∘ Sum.inl) ∂J
    ≤ ∑ i, ∫⁻ x, ENNReal.ofReal (u i x ^ 2) * B ∂J
      + ENNReal.ofReal (ħ ^ 2) * ∑ i, ∫⁻ x, gradSqP (u i) x ∂J

/-- Pass from the quantum trial inequality to one on the position law. -/
theorem Comp.IsCanonical.swap_raw {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞}
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {C : Comp d q s N} (h : C.IsCanonical ħ w) {r : ℝ}
    {u : Fin N × Fin N → (Fin N ⊕ Fin N → X d) → ℝ} {L : ℝ≥0} {M : ℝ} (hL : ∀ i, LipschitzWith L (u i))
    (hM : ∀ i x, |u i x| ≤ M)
    (hv : SwapSep r u)
    {f : (C.Ω × C.Ω) × (Fin N ⊕ Fin N → Pt d q) → ℂ} (hff : f = tens C.ψ C.ψ)
    (hadm1 : ∀ t, s.Adm (leftS N N) fun z => (smallG u t none (pos z.2) : ℂ) * f z)
    (hadm2 : ∀ t, s.Adm (leftS N N)ᶜ fun z => (smallG u t none (pos z.2) : ℂ) * f z)
    {F : Fin N × Fin N → (C.Ω × C.Ω) × (Fin N ⊕ Fin N → Pt d q) → ℂ} (hFm : ∀ i, Measurable (F i))
    (hF1 : ∀ i, s.Adm (group N (some i)) (F i)) (hF2 : ∀ i, s.Adm (group N (some i))ᶜ (F i))
    (hF3 : ∀ i (O : (Fin N ⊕ Fin N → Pt d q) → ℝ≥0∞), Measurable O →
      (∀ π : Equiv.Perm (Fin N ⊕ Fin N), (∀ j, j ∈ group N (some i) ↔ π j ∈ group N (some i)) →
        ∀ z, O (z ∘ π) = O z) →
      expect (C.μ.prod C.μ) (F i) O
        = expect (C.μ.prod C.μ) (fun z => (u i (pos z.2) : ℂ) * f z) O)
    (hF4 : ∀ i, kin (C.μ.prod C.μ) (F i)
      ≤ kin (C.μ.prod C.μ) (fun z => (u i (pos z.2) : ℂ) * f z)) :
    Bound C.swapLaw ħ w u (2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r) := by
  have key := h.swap_core hw hwe hL hM hff hadm1 hadm2 hFm hF1 hF2 hF3 hF4
  subst f
  have hum : ∀ i, Measurable fun x => ENNReal.ofReal (u i x ^ 2) := fun i =>
    ((hL i).continuous.measurable.pow_const 2).ennreal_ofReal
  let B := 2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r
  have m1 : ∀ i, Measurable fun x : Fin N ⊕ Fin N → X d =>
      ENNReal.ofReal (u i x ^ 2) * selfP w i.1 (x ∘ Sum.inl) := fun i =>
    (hum i).mul ((measurable_selfP hw i.1).comp (by fun_prop))
  have m2 : ∀ i, Measurable fun x => ENNReal.ofReal (u i x ^ 2) * B :=
    fun i => (hum i).mul_const _
  unfold Bound
  refine le_trans ?_ (key.trans ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← C.expect_swap_pos (m1 i)]
    unfold expect
    refine lintegral_mono fun z => mul_le_mul_left (mul_le_mul_right ?_ _) _
    exact le_add_right le_rfl
  · refine add_le_add (Finset.sum_le_sum fun i _ => ?_)
      (mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _)
    · change _ ≤ ∫⁻ x, ENNReal.ofReal (u i x ^ 2) * B ∂C.swapLaw
      rw [← C.expect_swap_pos (m2 i)]
      unfold expect
      refine lintegral_mono fun z => mul_le_mul_left ?_ _
      by_cases hz : u i (pos z.2) = 0
      · simp [hz]
      · exact mul_le_mul_right (gain_le hv i _ hz) _
    · rw [← C.expect_swap_pos (measurable_gradSqP (hL i).continuous)]

namespace CanSwap

variable {ħ : ℝ} {w : X d → ℝ≥0∞} {r : ℝ}
    {u : Fin N × Fin N → (Fin N ⊕ Fin N → X d) → ℝ}

lemma boson (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {C : Comp d q .boson N}
    (h : C.IsCanonical ħ w) (hu : ∀ i, BL (u i)) (hv : SwapSep r u) :
    Bound C.swapLaw ħ w u (2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r) := by
  obtain ⟨L, M, hL, hM⟩ := BL.uniform hu
  exact h.swap_raw hw hwe hL hM hv rfl (fun _ => trivial) (fun _ => trivial)
    (F := fun i z => (u i (pos z.2) : ℂ) * tens C.ψ C.ψ z)
    (fun i => (Complex.measurable_ofReal.comp ((hL i).continuous.measurable.comp
      (measurable_pos.comp measurable_snd))).mul (measurable_tens C.meas C.meas))
    (fun _ => trivial) (fun _ => trivial) (fun _ _ _ _ => rfl) (fun _ => le_rfl)

/-- The exclusion regions of the two marked particles may overlap. -/
lemma fermion_excl (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {C : Comp d q .fermion N}
    (h : C.IsCanonical ħ w) (hu : ∀ i, BL (u i)) (he : SwapEquivar u) (hv : SwapSep r u)
    {U V : X d → Prop}
    (hU : ∀ i x, u i x ≠ 0 → U (x (Sum.inl i.1)) ∧ ∀ j, j ≠ i.2 → ¬ U (x (Sum.inr j)))
    (hV : ∀ i x, u i x ≠ 0 → V (x (Sum.inr i.2)) ∧ ∀ j, j ≠ i.1 → ¬ V (x (Sum.inl j))) :
    Bound C.swapLaw ħ w u (2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r) := by
  obtain ⟨L, M, hL, hM⟩ := BL.uniform hu
  set f := tens C.ψ C.ψ with hf
  have hfm : Measurable f := measurable_tens C.meas C.meas
  have hsym : ∀ t π σ x, smallG u t none (x ∘ Equiv.Perm.sumCongr π σ) = smallG u t none x := by
    intro t π σ x
    simp only [smallG]
    congr 2
    congr 1
    simp_rw [he π σ]
    exact Equiv.sum_comp (Equiv.prodCongr π σ) fun i => u i x ^ 2
  let g : Fin N × Fin N → (C.Ω × C.Ω) × (Fin N ⊕ Fin N → Pt d q) → ℂ :=
    fun i z => (u i (pos z.2) : ℂ) * f z
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (Complex.measurable_ofReal.comp ((hL i).continuous.measurable.comp
      (measurable_pos.comp measurable_snd))).mul hfm
  have hmem : ∀ i : Fin N × Fin N, Sum.inr i.2 ∈ group N (some i) := fun i => by simp
  have hmem' : ∀ i : Fin N × Fin N, Sum.inl i.1 ∈ (group N (some i))ᶜ := fun i => by simp
  have hne : ∀ i z, g i z ≠ 0 → u i (pos z.2) ≠ 0 := by
    intro i z hz heq
    simp [g, heq] at hz
  have hexcl : ∀ i, Excl (group N (some i)) (Sum.inr i.2) (fun p => V p.1) (g i) := by
    intro i z hz
    obtain ⟨h2, h3⟩ := hV i _ (hne i z hz)
    refine ⟨h2, ?_⟩
    rintro (j | j) hj hji
    · exact h3 j (by simpa using hj)
    · exact absurd (congrArg Sum.inr (show j = i.2 by simpa using hj)) hji
  have hexcl' : ∀ i, Excl (group N (some i))ᶜ (Sum.inl i.1) (fun p => U p.1) (g i) := by
    intro i z hz
    obtain ⟨h2, h3⟩ := hU i _ (hne i z hz)
    refine ⟨h2, ?_⟩
    rintro (j | j) hj hji
    · exact absurd (congrArg Sum.inl (show j = i.1 by simpa using hj)) hji
    · exact h3 j (by simpa using hj)
  have hadm : ∀ (i : Fin N × Fin N) (S : Finset (Fin N ⊕ Fin N)), (S ⊆ leftS N N ∨ S ⊆ (leftS N N)ᶜ) →
      Sum.inl i.1 ∉ S → Sum.inr i.2 ∉ S → Stat.fermion.Adm S (g i) := by
    intro i S hS hm hm'
    refine adm_mul_tens C C hS (G := u i) fun π σ hπ x => ?_
    have h1 := hπ (Sum.inl i.1) hm
    have h2 := hπ (Sum.inr i.2) hm'
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at h1
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at h2
    rw [he, h1, h2]
  have ha : ∀ i, Stat.fermion.Adm ((group N (some i)).erase (Sum.inr i.2)) (g i) := by
    intro i
    apply hadm i _ (Or.inl ?_) (by simp) (by simp)
    rintro (j | j) hj
    · simp
    · simp at hj
  have hb : ∀ i, Stat.fermion.Adm ((group N (some i))ᶜ.erase (Sum.inl i.1)) (g i) := by
    intro i
    apply hadm i _ (Or.inr ?_) (by simp) (by simp)
    rintro (j | j) hj
    · simp at hj
    · simp
  choose F hm h1 h2 h3 h4 using fun i =>
    double_asym (C.μ.prod C.μ) (hmem i) (hmem' i) (hgm i) (ha i) (hb i) (hexcl i) (hexcl' i)
  exact h.swap_raw hw hwe hL hM hv hf
    (fun t => adm_mul_tens _ _ (Or.inl subset_rfl) fun π σ _ x => hsym t π σ x)
    (fun t => adm_mul_tens _ _ (Or.inr subset_rfl) fun π σ _ x => hsym t π σ x)
    hm h1 h2 h3 h4

end CanSwap

end GCOT
