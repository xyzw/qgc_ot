import GCOT.CanSwapGeom
import GCOT.CanBase

/-!
# The canonical swap variational argument

We apply the canonical variational inequality to the small-rate partition
of unity indexed by pairs of marks. The interaction lost in the two
original groups is bounded by the new interaction and the localization energy.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option maxHeartbeats 1200000

namespace GCOT

open CanSwap

/-- Exchange inequality before the passage to position laws. -/
theorem Comp.IsCanonical.swap_core {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞}
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {C : Comp d q s N} (h : C.IsCanonical ħ w)
    {u : Fin N × Fin N → (Fin N ⊕ Fin N → X d) → ℝ} {L : ℝ≥0} {M : ℝ} (hL : ∀ i, LipschitzWith L (u i))
    (hM : ∀ i x, |u i x| ≤ M)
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
    ∑ i, expect (C.μ.prod C.μ) f (fun z => ENNReal.ofReal (u i (pos z) ^ 2) * loss w i z)
      ≤ ∑ i, expect (C.μ.prod C.μ) f
            (fun z => ENNReal.ofReal (u i (pos z) ^ 2) * gain w i z)
        + ENNReal.ofReal (ħ ^ 2) * ∑ i, expect (C.μ.prod C.μ) f
            (fun z => gradSqP (u i) (pos z)) := by
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0; simp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (⟨0, hN0⟩, ⟨0, hN0⟩) 0)
  set μ := C.μ.prod C.μ with hμ
  have hfm : Measurable f := hff ▸ measurable_tens C.meas C.meas
  have hfmass : mass μ f = C.trace * C.trace := by rw [hff]; exact mass_tens _ _
  have hffin : mass μ f ≠ ∞ := by
    rw [hfmass]; exact ENNReal.mul_ne_top C.trace_ne_top C.trace_ne_top
  have hum : ∀ i, Measurable fun z : Fin N ⊕ Fin N → Pt d q => u i (pos z) := fun i =>
    (hL i).continuous.measurable.comp measurable_pos
  have hUm : ∀ i, Measurable fun z : Fin N ⊕ Fin N → Pt d q => ENNReal.ofReal (u i (pos z) ^ 2) :=
    fun i => ((hum i).pow_const 2).ennreal_ofReal
  have hsm := fun i => measurable_loss (q := q) hw (i : Fin N × Fin N)
  have hmm := fun i => measurable_gain (q := q) hw (i : Fin N × Fin N)
  have hps := fun S : Finset (Fin N ⊕ Fin N) => measurable_pairSum (q := q) hw S
  set WW := ∑ i, expect μ f (fun z => ENNReal.ofReal (u i (pos z) ^ 2) * loss w i z) with hWW
  set VV := ∑ i, expect μ f (fun z => ENNReal.ofReal (u i (pos z) ^ 2) * gain w i z) with hVV
  set GG := ∑ i, expect μ f (fun z => gradSqP (u i) (pos z)) with hGG
  set e := ENNReal.ofReal (ħ ^ 2) with he
  set R := ((Fintype.card (Fin N ⊕ Fin N) * d : ℕ) : ℝ≥0∞)
    * ENNReal.ofReal ((2 * Fintype.card (Fin N × Fin N) * M * L) ^ 2) * mass μ f with hR
  have hRfin : R ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    ENNReal.ofReal_ne_top) hffin
  -- the energy of the two components
  set O₀ : (Fin N ⊕ Fin N → Pt d q) → ℝ≥0∞ :=
    fun z => pairSum w (leftS N N) z + pairSum w (leftS N N)ᶜ z with hO₀
  have hO₀m : Measurable O₀ := (hps _).add (hps _)
  have hE : 2 * (C.trace * C.energy ħ w + C.trace * C.energy ħ w)
      = 2 * (e * kin μ f) + expect μ f O₀ := by
    have e1 : kin μ f = C.trace * C.kinetic + C.trace * C.kinetic := by
      rw [hff, kin_tens _ _ C.meas C.meas, mul_comm]; rfl
    have e2 : expect μ f O₀ = 2 * (C.trace * C.cost w + C.trace * C.cost w) := by
      have c1 : pairSum (q := q) w (leftS N N) = fun z => pairSum w Finset.univ (z ∘ Sum.inl) :=
        funext fun z => pairSum_leftS w z
      have c2 : pairSum (q := q) w (leftS N N)ᶜ = fun z => pairSum w Finset.univ (z ∘ Sum.inr) :=
        funext fun z => pairSum_leftS_compl w z
      rw [hO₀, expect_add μ hfm (hps _), hff, c1, c2,
        expect_tens_left _ _ (measurable_pairSum hw _),
        expect_tens_right _ _ (measurable_pairSum hw _), ← Comp.two_mul_cost hw hwe]
      ring
    rw [e1, e2]; unfold Comp.energy; ring
  have hEfin : 2 * (C.trace * C.energy ħ w + C.trace * C.energy ħ w) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top C.trace_ne_top (h.finite),
        ENNReal.mul_ne_top C.trace_ne_top (h.finite)⟩)
  -- the inequality for a small rate
  have main : ∀ t : ℝ, 0 < t → t * (Fintype.card (Fin N × Fin N) * M ^ 2) ≤ 1 / 2 →
      WW ≤ VV + e * GG + ENNReal.ofReal t * (e * R) := by
    intro t ht htM
    set T := ENNReal.ofReal t with hT
    have hT0 : T ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
    have hTtop : T ≠ ∞ := ENNReal.ofReal_ne_top
    have hsq : ‖((√t : ℝ) : ℂ)‖ₑ ^ 2 = T := by
      rw [Flow.enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht.le]
    set g : Option (Fin N × Fin N) → (C.Ω × C.Ω) × (Fin N ⊕ Fin N → Pt d q) → ℂ := fun a =>
      match a with
      | none => fun z => (smallG u t none (pos z.2) : ℂ) * f z
      | some i => fun z => ((√t : ℝ) : ℂ) * F i z with hg
    have hgm : ∀ a, Measurable (g a) := by
      rintro (_ | i)
      · exact (Complex.measurable_ofReal.comp ((measurable_smallG (fun i => (hL i).continuous)
          none).comp (measurable_pos.comp measurable_snd))).mul hfm
      · exact (hFm i).const_mul _
    set Q : (Fin N ⊕ Fin N → Pt d q) → ℝ≥0∞ :=
      fun z => ENNReal.ofReal (smallG u t none (pos z) ^ 2) with hQ
    have hQm : Measurable Q := (((measurable_smallG (fun i => (hL i).continuous)
          none).comp measurable_pos).pow_const 2).ennreal_ofReal
    have hone : ∀ z, Q z + ∑ i, T * ENNReal.ofReal (u i (pos z) ^ 2) = 1 := by
      intro z
      have h1 := sum_smallG_sq hM ht.le htM (pos z)
      rw [Fintype.sum_option] at h1
      rw [← ENNReal.ofReal_one, ← h1, ENNReal.ofReal_add (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _), ENNReal.ofReal_sum_of_nonneg
          fun _ _ => sq_nonneg _]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [smallG]
      rw [mul_pow, Real.sq_sqrt ht.le, ENNReal.ofReal_mul ht.le]
    have hgn : ∀ O : (Fin N ⊕ Fin N → Pt d q) → ℝ≥0∞,
        expect μ (g none) O = expect μ f (fun z => Q z * O z) := fun O =>
      expect_mul_left μ f (fun z => smallG u t none (pos z)) O
    have hgs : ∀ i (O : (Fin N ⊕ Fin N → Pt d q) → ℝ≥0∞), Measurable O →
        (∀ π : Equiv.Perm (Fin N ⊕ Fin N), (∀ j, j ∈ group N (some i) ↔ π j ∈ group N (some i)) →
          ∀ z, O (z ∘ π) = O z) →
        expect μ (g (some i)) O
          = expect μ f (fun z => T * ENNReal.ofReal (u i (pos z) ^ 2) * O z) := by
      intro i O hO hOs
      have e1 : expect μ (g (some i)) O = T * expect μ (F i) O := by
        unfold expect
        rw [← lintegral_const_mul' _ _ hTtop]
        refine lintegral_congr fun z => ?_
        simp only [hg]
        rw [eNorm_mul, mul_pow, hsq]; ring
      rw [e1, hF3 i O hO hOs, expect_mul_left μ f (fun z => u i (pos z)) O,
        ← expect_const_mul μ hTtop]
      simp_rw [mul_assoc]
    -- the sum of the expectations
    have hsum : ∀ O : Option (Fin N × Fin N) → (Fin N ⊕ Fin N → Pt d q) → ℝ≥0∞, (∀ a, Measurable (O a)) →
        (∀ i, ∀ π : Equiv.Perm (Fin N ⊕ Fin N), (∀ j, j ∈ group N (some i) ↔ π j ∈ group N (some i)) → ∀ z,
          O (some i) (z ∘ π) = O (some i) z) →
        ∑ a, expect μ (g a) (O a) = expect μ f (fun z => Q z * O none z
          + ∑ i, T * ENNReal.ofReal (u i (pos z) ^ 2) * O (some i) z) := by
      intro O hO hOs
      rw [Fintype.sum_option, hgn]
      have e1 : ∀ i, expect μ (g (some i)) (O (some i))
        = expect μ f (fun z => T * ENNReal.ofReal (u i (pos z) ^ 2) * O (some i) z) := fun i =>
        hgs i _ (hO _) (hOs i)
      simp_rw [e1]
      rw [expect_add μ hfm (hQm.fun_mul (hO none)), expect_sum μ hfm
        (fun i => ((hUm i).const_mul T).fun_mul (hO (some i)))]
    have hconst : ∀ O : (Fin N ⊕ Fin N → Pt d q) → ℝ≥0∞, Measurable O →
        (∀ (π : Equiv.Perm (Fin N ⊕ Fin N)) z, O (z ∘ π) = O z) →
        ∑ a, expect μ (g a) O = expect μ f O := by
      intro O hO hOs
      rw [hsum (fun _ => O) (fun _ => hO) (fun i p _ z => hOs _ z)]
      congr 1; ext1 z
      rw [← Finset.sum_mul, ← add_mul, hone, one_mul]
    -- the variational principle
    have key := h.master hw hwe μ (group N) group_card group_compl_card (f := g) hgm
      (by
        rintro (_ | i)
        · exact hadm1 t
        · exact (hF1 i).const_mul _)
      (by
        rintro (_ | i)
        · exact hadm2 t
        · exact (hF2 i).const_mul _)
      (by
        simp_rw [mass_eq_expect]
        rw [hconst 1 measurable_one (fun _ _ => rfl), ← mass_eq_expect, hfmass])
      (by
        intro φ hφ
        rw [hconst _ (measurable_oneSum hφ _) (fun π z => oneSum_univ_comp φ π z), hff]
        exact expect_tens_oneSum _ _ hφ)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at key
    -- the kinetic energy
    have hkin : ∑ a, kin μ (g a) ≤ kin μ f + T * GG + T * (T * R) := by
      have h1 := sum_kin_smallG_le μ hL hM hM0 ht.le htM hfm hffin
      have h2 : ENNReal.ofReal (t ^ 2) = T * T := by rw [pow_two, ENNReal.ofReal_mul ht.le]
      rw [h2, mul_assoc] at h1
      refine le_trans ?_ h1
      rw [Fintype.sum_option, Fintype.sum_option]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
      have e1 : kin μ (g (some i)) = T * kin μ (F i) := by
        rw [← hsq]; exact kin_const_mul μ _ _
      have e2 : kin μ (fun z => (smallG u t (some i) (pos z.2) : ℂ) * f z)
          = T * kin μ (fun z => (u i (pos z.2) : ℂ) * f z) := by
        rw [← hsq, ← kin_const_mul μ]
        congr 1; ext1 z
        simp only [smallG]; push_cast; ring
      rw [e1, e2]
      exact mul_le_mul_right (hF4 i) _
    -- the interaction
    have hcost : ∑ a, (expect μ (g a) (pairSum w (group N a))
          + expect μ (g a) (pairSum w (group N a)ᶜ)) + 2 * (T * WW)
        = expect μ f O₀ + 2 * (T * VV) := by
      have e1 : ∀ a, expect μ (g a) (pairSum w (group N a))
          + expect μ (g a) (pairSum w (group N a)ᶜ)
          = expect μ (g a) (fun z => pairSum w (group N a) z + pairSum w (group N a)ᶜ z) :=
        fun a => (expect_add μ (hgm a) (hps _)).symm
      simp_rw [e1]
      rw [hsum (fun a z => pairSum w (group N a) z + pairSum w (group N a)ᶜ z)
        (fun a => (hps _).add (hps _)) (fun i π hp z => by
          rw [pairSum_comp w hp, pairSum_comp w (π := π) (S := (group N (some i))ᶜ)
            (fun j => by simpa using not_congr (hp j))])]
      have e2 : ∀ H : Fin N × Fin N → (Fin N ⊕ Fin N → Pt d q) → ℝ≥0∞, (∀ i, Measurable (H i)) →
          2 * (T * ∑ i, expect μ f (fun z => ENNReal.ofReal (u i (pos z) ^ 2) * H i z))
          = expect μ f (fun z => 2 * (T * ∑ i, ENNReal.ofReal (u i (pos z) ^ 2) * H i z)) := by
        intro H hH
        rw [expect_const_mul μ (by simp), expect_const_mul μ hTtop, expect_sum μ hfm
          (fun i => (hUm i).fun_mul (hH i))]
      rw [hWW, hVV, e2 _ hsm, e2 _ hmm]
      have m1 : Measurable fun z : Fin N ⊕ Fin N → Pt d q => Q z * (pairSum w (group N none) z
          + pairSum w (group N none)ᶜ z) + ∑ i, T * ENNReal.ofReal (u i (pos z) ^ 2)
          * (pairSum w (group N (some i)) z + pairSum w (group N (some i))ᶜ z) :=
        (hQm.mul ((hps _).add (hps _))).add (Finset.measurable_fun_sum _ fun i _ =>
          ((hUm i).const_mul T).mul ((hps _).add (hps _)))
      rw [← expect_add μ hfm m1, ← expect_add μ hfm hO₀m]
      congr 1; ext1 z
      have h3 : ∀ i, T * ENNReal.ofReal (u i (pos z) ^ 2)
          * (pairSum w (group N (some i)) z + pairSum w (group N (some i))ᶜ z)
          + 2 * (T * (ENNReal.ofReal (u i (pos z) ^ 2) * loss w i z))
          = T * ENNReal.ofReal (u i (pos z) ^ 2) * O₀ z
            + 2 * (T * (ENNReal.ofReal (u i (pos z) ^ 2) * gain w i z)) := by
        intro i
        simp only [hO₀]
        have e := congrArg (fun A : ℝ≥0∞ => T * ENNReal.ofReal (u i (pos z) ^ 2) * A)
          (cost_swap hwe i z)
        convert e using 1 <;> ring
      have h4 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N × Fin N)) = Finset.univ)
        fun i _ => h3 i
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at h4
      simp_rw [Finset.mul_sum]
      rw [add_assoc, h4, ← add_assoc]
      have h5 := hone z
      have h6 : Q z * (pairSum w (group N none) z + pairSum w (group N none)ᶜ z)
          = Q z * O₀ z := rfl
      rw [h6, ← add_mul, h5, one_mul]
    -- conclusion
    have h2T : 2 * T ≠ 0 := mul_ne_zero (by simp) hT0
    have h2T' : 2 * T ≠ ∞ := ENNReal.mul_ne_top (by simp) hTtop
    have h7 : 2 * (e * kin μ f) + expect μ f O₀ + 2 * T * WW
        ≤ 2 * (e * kin μ f) + expect μ f O₀ + 2 * T * (VV + e * GG + T * (e * R)) := by
      calc _ = 2 * (C.trace * C.energy ħ w + C.trace * C.energy ħ w)
            + 2 * (T * WW) := by rw [hE]; ring
        _ ≤ 2 * (e * ∑ a, kin μ (g a)) + (∑ a, (expect μ (g a) (pairSum w (group N a))
          + expect μ (g a) (pairSum w (group N a)ᶜ)) + 2 * (T * WW)) := by
            rw [← add_assoc]; gcongr
        _ ≤ 2 * (e * (kin μ f + T * GG + T * (T * R))) + (expect μ f O₀ + 2 * (T * VV)) := by
            rw [hcost]; gcongr
        _ = _ := by ring
    rw [hE] at hEfin
    have h8 := (ENNReal.add_le_add_iff_left hEfin).1 h7
    exact (ENNReal.mul_le_mul_iff_right h2T h2T').1 h8
  -- the limit of a small rate
  set D : ℝ := 2 * (Fintype.card (Fin N × Fin N) * M ^ 2) + 1 with hD
  have hD0 : 0 < D := by positivity
  have htend : Tendsto (fun n : ℕ => VV + e * GG + ENNReal.ofReal (1 / D * (1 / ((n : ℝ) + 1)))
      * (e * R)) atTop (𝓝 (VV + e * GG + 0 * (e * R))) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / D * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / D)
      rw [mul_zero] at this
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp this
      rw [ENNReal.ofReal_zero] at h2
      exact h2
    exact tendsto_const_nhds.add (ENNReal.Tendsto.mul_const h1
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRfin)))
  rw [zero_mul, add_zero] at htend
  refine ge_of_tendsto' htend fun n => main _ (by positivity) ?_
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : (Fintype.card (Fin N × Fin N) * M ^ 2 : ℝ) ≤ D / 2 := by rw [hD]; linarith
  calc 1 / D * (1 / ((n : ℝ) + 1)) * (Fintype.card (Fin N × Fin N) * M ^ 2)
      ≤ 1 / D * 1 * (D / 2) := by gcongr
    _ = 1 / 2 := by field_simp

end GCOT


