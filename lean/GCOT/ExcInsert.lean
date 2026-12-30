import GCOT.ExcRemove

/-!
# Removal and insertion of a particle: the insertion

Into a component `C` with `K` particles we insert the particle of a component `C₁` with one particle, at the rate
`t α(x, Y)²`. The total mass is unchanged, and the change of density, interaction and kinetic energy is computed in
`insertion`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q K : ℕ} {s : Stat}

lemma univ_eq_insert_inl : (Finset.univ : Finset (Fin 1 ⊕ Fin K)) = insert (Sum.inl 0) (leftS 1 K)ᶜ := by
  ext j
  rcases j with j | j
  · simp [Subsingleton.elim j 0]
  · simp

lemma sum_leftS_compl {M : Type*} [AddCommMonoid M] (N K : ℕ) (f : Fin N ⊕ Fin K → M) :
    ∑ j ∈ (leftS N K)ᶜ, f j = ∑ k, f (Sum.inr k) := by
  symm
  refine Finset.sum_bij (fun k _ => Sum.inr k) (by simp) (by simp) ?_ (by simp)
  rintro (j | j) hj
  · simp at hj
  · exact ⟨j, Finset.mem_univ _, rfl⟩

lemma oneSum_insert_inl (φ : X d → ℝ≥0∞) (z : Fin 1 ⊕ Fin K → Pt d q) :
    oneSum φ Finset.univ z = oneSum φ (leftS 1 K)ᶜ z + φ (z (Sum.inl 0)).1 := by
  unfold oneSum
  rw [univ_eq_insert_inl, Finset.sum_insert (by simp), add_comm]

lemma pairSum_insert_inl {w : X d → ℝ≥0∞} (hwe : ∀ x, w (-x) = w x) (z : Fin 1 ⊕ Fin K → Pt d q) :
    pairSum w Finset.univ z = pairSum w (leftS 1 K)ᶜ z + 2 * mutInt w 0 z := by
  rw [univ_eq_insert_inl, pairSum_insert hwe (by simp), sum_leftS_compl]; rfl

/-- **Inserting a particle** at the rate `t α(x, Y)²`. For fermions, `F` is the antisymmetrization of `α (ψ₁ ⊗ ψ)`. -/
theorem insertion (C₁ : Comp d q s 1) (C : Comp d q s K) {α : (Fin 1 ⊕ Fin K → X d) → ℝ} {L : ℝ≥0} {M : ℝ}
    (hL : LipschitzWith L α) (hM : ∀ x, |α x| ≤ M) (hM0 : 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) (htM : t * M ^ 2 ≤ 1 / 2)
    {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {f : (C₁.Ω × C.Ω) × (Fin 1 ⊕ Fin K → Pt d q) → ℂ} (hff : f = tens C₁.ψ C.ψ)
    (hadm : s.Adm (leftS 1 K)ᶜ fun z => (smallG (fun _ : Unit => α) t none (pos z.2) : ℂ) * f z)
    {F : (C₁.Ω × C.Ω) × (Fin 1 ⊕ Fin K → Pt d q) → ℂ} (hFm : Measurable F) (hF1 : s.Adm Finset.univ F)
    (hF2 : ∀ O : (Fin 1 ⊕ Fin K → Pt d q) → ℝ≥0∞, Measurable O →
      (∀ (π : Equiv.Perm (Fin 1 ⊕ Fin K)) z, O (z ∘ π) = O z) →
      expect (C₁.μ.prod C.μ) F O = expect (C₁.μ.prod C.μ) (fun z => (α (pos z.2) : ℂ) * f z) O)
    (hF3 : kin (C₁.μ.prod C.μ) F ≤ kin (C₁.μ.prod C.μ) (fun z => (α (pos z.2) : ℂ) * f z))
    (hk : C.kinetic ≠ ∞) :
    ∃ (D₀ : Comp d q s ((leftS 1 K)ᶜ).card) (D₁ : Comp d q s (Finset.univ : Finset (Fin 1 ⊕ Fin K)).card),
      (D₀.trace + D₁.trace = C₁.trace * C.trace) ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂D₀.dens + ∫⁻ x, φ x ∂D₁.dens = C₁.trace * ∫⁻ x, φ x ∂C.dens
        + ENNReal.ofReal t * expect (C₁.μ.prod C.μ) f fun z => ENNReal.ofReal (α (pos z) ^ 2) * φ (z (Sum.inl 0)).1) ∧
      (2 * (D₀.cost w + D₁.cost w) = C₁.trace * (2 * C.cost w)
        + 2 * (ENNReal.ofReal t * expect (C₁.μ.prod C.μ) f fun z => ENNReal.ofReal (α (pos z) ^ 2) * mutInt w 0 z)) ∧
      (D₀.kinetic + D₁.kinetic ≤ C₁.trace * C.kinetic
        + ENNReal.ofReal t * (∑ k, expect (C₁.μ.prod C.μ) f (fun z => gradOne α (Sum.inr k) (pos z))
            + kinOne (C₁.μ.prod C.μ) (Sum.inl 0) fun z => (α (pos z.2) : ℂ) * f z)
        + ENNReal.ofReal t * (ENNReal.ofReal t
            * (K * (d * ENNReal.ofReal ((2 * M * L) ^ 2) * (C₁.trace * C.trace))))) := by
  set μ := C₁.μ.prod C.μ with hμ
  set u : Unit → (Fin 1 ⊕ Fin K → X d) → ℝ := fun _ => α with hu
  have hfm : Measurable f := hff ▸ measurable_tens C₁.meas C.meas
  have hfmass : mass μ f = C₁.trace * C.trace := by rw [hff]; exact mass_tens _ _
  have hffin : mass μ f ≠ ∞ := by rw [hfmass]; exact ENNReal.mul_ne_top C₁.trace_ne_top C.trace_ne_top
  have hn : (Fintype.card Unit : ℝ) = 1 := by simp
  have htM' : t * (Fintype.card Unit * M ^ 2) ≤ 1 / 2 := by rw [hn, one_mul]; exact htM
  set T := ENNReal.ofReal t with hT
  set Q : (Fin 1 ⊕ Fin K → Pt d q) → ℝ≥0∞ := fun z => ENNReal.ofReal (smallG u t none (pos z) ^ 2) with hQ
  set A : (Fin 1 ⊕ Fin K → Pt d q) → ℝ≥0∞ := fun z => ENNReal.ofReal (α (pos z) ^ 2) with hA
  have hG : Measurable fun z : Fin 1 ⊕ Fin K → Pt d q => smallG u t none (pos z) :=
    (measurable_smallG (fun _ => hL.continuous) none).comp measurable_pos
  have hQm : Measurable Q := (hG.pow_const 2).ennreal_ofReal
  have hAm : Measurable A := ((hL.continuous.measurable.comp measurable_pos).pow_const 2).ennreal_ofReal
  set g₀ : (C₁.Ω × C.Ω) × (Fin 1 ⊕ Fin K → Pt d q) → ℂ := fun z => (smallG u t none (pos z.2) : ℂ) * f z with hg₀
  set g₁ : (C₁.Ω × C.Ω) × (Fin 1 ⊕ Fin K → Pt d q) → ℂ := fun z => ((√t : ℝ) : ℂ) * F z with hg₁
  have hg₀m : Measurable g₀ := (Complex.measurable_ofReal.comp (hG.comp measurable_snd)).mul hfm
  have hg₁m : Measurable g₁ := hFm.const_mul _
  have hone : ∀ z, Q z + T * A z = 1 := by
    intro z
    have h1 := sum_smallG_sq (fun _ x => hM x) ht htM' (pos z) (u := u)
    rw [Fintype.sum_option, Fintype.sum_unique] at h1
    rw [← ENNReal.ofReal_one, ← h1, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1
    simp only [smallG]
    rw [mul_pow, Real.sq_sqrt ht, ENNReal.ofReal_mul ht]
  -- the expectations
  have hexp : ∀ O H E : (Fin 1 ⊕ Fin K → Pt d q) → ℝ≥0∞, Measurable O → Measurable H → Measurable E →
      (∀ (π : Equiv.Perm (Fin 1 ⊕ Fin K)) z, H (z ∘ π) = H z) → (∀ z, H z = O z + E z) →
      expect μ g₀ O + expect μ g₁ H = expect μ f O + T * expect μ f (fun z => A z * E z) := by
    intro O H E hO hH hE hHs hHO
    have e0 : expect μ g₀ O = expect μ f (fun z => Q z * O z) :=
      expect_mul_left μ f (fun z => smallG u t none (pos z)) O
    have e1 : expect μ g₁ H = expect μ f (fun z => T * (A z * H z)) := by
      have k1 : expect μ g₁ H = T * expect μ F H := by
        unfold expect
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        simp only [hg₁]
        rw [eNorm_mul, mul_pow, enorm_ofSqrt ht]; ring
      rw [k1, hF2 H hH hHs, expect_mul_left μ f (fun z => α (pos z)) H, expect_const_mul μ ENNReal.ofReal_ne_top]
    rw [e0, e1, ← expect_const_mul μ ENNReal.ofReal_ne_top, ← expect_add μ hfm (hQm.fun_mul hO), ← expect_add μ hfm hO]
    congr 1; ext1 z
    rw [hHO z, mul_add, mul_add, ← add_assoc, ← mul_assoc T, ← add_mul, hone, one_mul]
  have hmass : mass μ g₀ + mass μ g₁ = C₁.trace * C.trace := by
    have h := hexp 1 1 0 measurable_one measurable_one measurable_zero (fun _ _ => rfl) (fun _ => by simp)
    simp_rw [mass_eq_expect]
    rw [h, ← mass_eq_expect, hfmass]
    simp [expect]
  have hfin₀ : mass μ g₀ ≠ ∞ := (le_self_add.trans_lt (hmass.trans_lt
    (ENNReal.mul_ne_top C₁.trace_ne_top C.trace_ne_top).lt_top)).ne
  have hfin₁ : mass μ g₁ ≠ ∞ := (le_add_self.trans_lt (hmass.trans_lt
    (ENNReal.mul_ne_top C₁.trace_ne_top C.trace_ne_top).lt_top)).ne
  obtain ⟨D₀, a1, a2, a3, a4⟩ := exists_comp s μ (leftS 1 K)ᶜ hg₀m hfin₀ hadm
  obtain ⟨D₁, b1, b2, b3, b4⟩ := exists_comp s μ Finset.univ hg₁m hfin₁ (hF1.const_mul _)
  refine ⟨D₀, D₁, ?_, ?_, ?_, ?_⟩
  · rw [a1, b1, hmass]
  · intro φ hφ
    rw [a2 φ hφ, b2 φ hφ, hexp _ _ (fun z => φ (z (Sum.inl 0)).1) (measurable_oneSum hφ _) (measurable_oneSum hφ _)
      (hφ.comp (measurable_fst.comp (measurable_pi_apply _))) (fun π z => oneSum_univ_comp φ π z)
      (fun z => oneSum_insert_inl φ z)]
    congr 1
    have e : (oneSum φ (leftS 1 K)ᶜ : (Fin 1 ⊕ Fin K → Pt d q) → ℝ≥0∞) = fun z => oneSum φ Finset.univ (z ∘ Sum.inr) := by
      ext1 z; unfold oneSum; rw [sum_leftS_compl]; rfl
    rw [e, hff, expect_tens_right C₁ C (measurable_oneSum hφ _), C.lintegral_dens hφ]
  · rw [mul_add, a3 w hw hwe, b3 w hw hwe, hexp _ _ (fun z => 2 * mutInt w 0 z) (measurable_pairSum hw _)
      (measurable_pairSum hw _) ((measurable_mutInt hw 0).const_mul 2)
      (fun π z => pairSum_comp w (S := Finset.univ) (π := π) (fun i => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩) z) (fun z => pairSum_insert_inl hwe z)]
    have e : (pairSum w (leftS 1 K)ᶜ : (Fin 1 ⊕ Fin K → Pt d q) → ℝ≥0∞) = fun z => pairSum w Finset.univ (z ∘ Sum.inr) :=
      funext fun z => pairSum_leftS_compl w z
    rw [e, hff, expect_tens_right C₁ C (measurable_pairSum hw _), ← C.two_mul_cost hw hwe]
    congr 1
    rw [mul_left_comm, ← expect_const_mul μ (c := 2) (by simp)]
    congr 2; ext1 z
    ring
  · set f' : (C₁.Ω × C.Ω) × (Fin 1 ⊕ Fin K → Pt d q) → ℂ := fun z => (α (pos z.2) : ℂ) * f z with hf'
    have k0 : ∀ k, kinOne μ (Sum.inr k) f = C₁.trace * kinOne C.μ k C.ψ := fun k => by
      rw [hff]; exact kinOne_tens_inr C₁.μ C.μ C₁.meas C.meas k
    have k0' : ∀ k, kinOne μ (Sum.inr k) f ≠ ∞ := fun k => by
      rw [k0]
      refine ENNReal.mul_ne_top C₁.trace_ne_top ((Finset.single_le_sum (f := fun k => kinOne C.μ k C.ψ)
        (fun _ _ => zero_le) (Finset.mem_univ k)).trans_lt hk.lt_top).ne
    have k1 : ∀ k, kinOne μ (Sum.inr k) g₀ + T * kinOne μ (Sum.inr k) f'
        ≤ C₁.trace * kinOne C.μ k C.ψ + T * expect μ f (fun z => gradOne α (Sum.inr k) (pos z))
          + T * (T * (d * ENNReal.ofReal ((2 * M * L) ^ 2) * (C₁.trace * C.trace))) := by
      intro k
      have h1 := sum_kinOne_smallG_le μ (u := u) (fun _ => hL) (fun _ x => hM x) hM0 ht htM' hfm hffin (Sum.inr k) (k0' k)
      rw [Fintype.sum_option, Fintype.sum_unique, Fintype.sum_unique, k0, hfmass, hn, mul_one] at h1
      refine le_trans (le_of_eq ?_) h1
      congr 1
      rw [hT, ← enorm_ofSqrt ht, ← kinOne_const_mul]
      congr 1; ext1 z
      simp only [hf', smallG, hu]; push_cast; ring
    have k2 : D₁.kinetic ≤ T * kinOne μ (Sum.inl 0) f' + ∑ k, T * kinOne μ (Sum.inr k) f' := by
      refine b4.trans ?_
      have e1 : ∑ i, kinOne μ i g₁ = T * kin μ F := by
        rw [hT, ← enorm_ofSqrt ht]; exact kin_const_mul μ _ _
      rw [e1]
      refine (mul_le_mul_right hF3 T).trans (le_of_eq ?_)
      unfold kin
      rw [Fintype.sum_sum_type, Fintype.sum_unique, mul_add, Finset.mul_sum]; rfl
    have k3 : D₀.kinetic ≤ ∑ k, kinOne μ (Sum.inr k) g₀ := by
      refine a4.trans (le_of_eq ?_)
      exact sum_leftS_compl 1 K _
    calc D₀.kinetic + D₁.kinetic ≤ ∑ k, kinOne μ (Sum.inr k) g₀
          + (T * kinOne μ (Sum.inl 0) f' + ∑ k, T * kinOne μ (Sum.inr k) f') := add_le_add k3 k2
      _ = T * kinOne μ (Sum.inl 0) f' + ∑ k, (kinOne μ (Sum.inr k) g₀ + T * kinOne μ (Sum.inr k) f') := by
          rw [Finset.sum_add_distrib]; ring
      _ ≤ T * kinOne μ (Sum.inl 0) f' + ∑ k, (C₁.trace * kinOne C.μ k C.ψ
            + T * expect μ f (fun z => gradOne α (Sum.inr k) (pos z))
            + T * (T * (d * ENNReal.ofReal ((2 * M * L) ^ 2) * (C₁.trace * C.trace)))) :=
          add_le_add le_rfl (Finset.sum_le_sum fun k _ => k1 k)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have e2 : ∑ k, kinOne C.μ k C.ψ = C.kinetic := rfl
          rw [e2]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

end GCOT
