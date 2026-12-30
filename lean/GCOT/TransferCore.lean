import GCOT.Master
import GCOT.Tensor
import GCOT.SmallLoc
import GCOT.Antisym

/-!
# The one-particle transfer: the variational argument

The particle `i` of the component `Γ_N` is moved to the component `Γ_K` with the small rate `t uᵢ²`,
where `uᵢ` is a function of the positions of all the particles. The argument is the same for the two
statistics, once we are given the wave functions `F i` of the system after the transfer.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### Linearity of expectations, symmetric observables -/

section expect

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

lemma expect_const_mul {f : P × (ι → Pt d q) → ℂ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (F : (ι → Pt d q) → ℝ≥0∞) : expect μ f (fun z => c * F z) = c * expect μ f F := by
  unfold expect
  simp_rw [mul_assoc]
  exact lintegral_const_mul' _ _ hc

lemma expect_sum {A : Type} [Fintype A] {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f)
    {F : A → (ι → Pt d q) → ℝ≥0∞} (hF : ∀ a, Measurable (F a)) :
    expect μ f (fun z => ∑ a, F a z) = ∑ a, expect μ f (F a) := by
  unfold expect
  simp_rw [Finset.sum_mul]
  exact lintegral_finsetSum _ fun a _ =>
    ((hF a).comp measurable_snd).mul (hf.eNorm.pow_const 2)

lemma expect_mul_left (f : P × (ι → Pt d q) → ℂ) (G : (ι → Pt d q) → ℝ) (F : (ι → Pt d q) → ℝ≥0∞) :
    expect μ (fun z => (G z.2 : ℂ) * f z) F
      = expect μ f (fun z => ENNReal.ofReal (G z ^ 2) * F z) := by
  unfold expect
  refine lintegral_congr fun z => ?_
  have : ‖(G z.2 : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (G z.2 ^ 2) := by
    rw [Flow.enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [eNorm_mul, mul_pow, this]; ring

lemma kin_const_mul (c : ℂ) (f : P × (ι → Pt d q) → ℂ) :
    kin μ (fun z => c * f z) = ‖c‖ₑ ^ 2 * kin μ f := by
  unfold kin kinOne
  simp_rw [Flow.energy_const_mul, Finset.mul_sum]

lemma Stat.Adm.const_mul {s : Stat} {S : Finset ι} {f : P × (ι → Pt d q) → ℂ} (h : s.Adm S f)
    (c : ℂ) : s.Adm S (fun z => c * f z) := by
  cases s with
  | boson => trivial
  | fermion =>
    intro π hπ p z
    show c * f (p, z ∘ π) = _ * (c * f (p, z))
    rw [h π hπ p z]; ring

lemma oneSum_univ_comp (φ : X d → ℝ≥0∞) (π : Equiv.Perm ι) (z : ι → Pt d q) :
    oneSum φ Finset.univ (z ∘ π) = oneSum φ Finset.univ z :=
  Equiv.sum_comp π fun i => φ (z i).1

lemma pairSum_comp (w : X d → ℝ≥0∞) {S : Finset ι} {π : Equiv.Perm ι} (hπ : ∀ i, i ∈ S ↔ π i ∈ S)
    (z : ι → Pt d q) : pairSum w S (z ∘ π) = pairSum w S z := by
  unfold pairSum
  refine Finset.sum_equiv π hπ fun i hi => ?_
  refine Finset.sum_equiv π (fun j => ?_) fun j _ => rfl
  simp only [Finset.mem_erase, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  rw [hπ j]

lemma pairSum_insert {w : X d → ℝ≥0∞} (hwe : ∀ x, w (-x) = w x) {T : Finset ι} {a : ι} (ha : a ∉ T)
    (z : ι → Pt d q) :
    pairSum w (insert a T) z = pairSum w T z + 2 * ∑ j ∈ T, w ((z a).1 - (z j).1) := by
  unfold pairSum
  rw [Finset.sum_insert ha, Finset.erase_insert ha]
  have h1 : ∀ i ∈ T, ∑ j ∈ (insert a T).erase i, w ((z i).1 - (z j).1)
      = w ((z a).1 - (z i).1) + ∑ j ∈ T.erase i, w ((z i).1 - (z j).1) := by
    intro i hi
    have hai : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hai, Finset.sum_insert fun h => ha (Finset.mem_of_mem_erase h),
      ← hwe ((z i).1 - (z a).1), neg_sub]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  ring

end expect

/-! ### The particles of the two systems -/

section two

variable {d q N K : ℕ}

/-- The particles of the first system. -/
def leftS (N K : ℕ) : Finset (Fin N ⊕ Fin K) := Finset.univ.filter fun i => i.isLeft

@[simp] lemma inl_mem_leftS (i : Fin N) : (Sum.inl i : Fin N ⊕ Fin K) ∈ leftS N K := by simp [leftS]
@[simp] lemma inr_mem_leftS (k : Fin K) : (Sum.inr k : Fin N ⊕ Fin K) ∉ leftS N K := by simp [leftS]

/-- The particles which remain in the first system after the transfer. -/
def transS (N K : ℕ) : Option (Fin N) → Finset (Fin N ⊕ Fin K)
  | none => leftS N K
  | some i => (leftS N K).erase (Sum.inl i)

@[simp] lemma inl_mem_transS (i j : Fin N) :
    (Sum.inl j : Fin N ⊕ Fin K) ∈ transS N K (some i) ↔ j ≠ i := by simp [transS]

@[simp] lemma inr_mem_transS (i : Fin N) (k : Fin K) :
    (Sum.inr k : Fin N ⊕ Fin K) ∉ transS N K (some i) := by simp [transS]

/-- Interaction of the particle `i` with the other particles of the first system. -/
noncomputable def selfInt (w : X d → ℝ≥0∞) (i : Fin N) (z : Fin N ⊕ Fin K → Pt d q) : ℝ≥0∞ :=
  ∑ j ∈ Finset.univ.erase i, w ((z (Sum.inl i)).1 - (z (Sum.inl j)).1)

/-- Interaction of the particle `i` of the first system with the second system. -/
noncomputable def mutInt (w : X d → ℝ≥0∞) (i : Fin N) (z : Fin N ⊕ Fin K → Pt d q) : ℝ≥0∞ :=
  ∑ k, w ((z (Sum.inl i)).1 - (z (Sum.inr k)).1)

lemma measurable_selfInt {w : X d → ℝ≥0∞} (hw : Measurable w) (i : Fin N) :
    Measurable (selfInt (q := q) (K := K) w i) := by unfold selfInt; fun_prop

lemma measurable_mutInt {w : X d → ℝ≥0∞} (hw : Measurable w) (i : Fin N) :
    Measurable (mutInt (q := q) (K := K) w i) := by unfold mutInt; fun_prop

lemma pairSum_left {w : X d → ℝ≥0∞} (hwe : ∀ x, w (-x) = w x) (i : Fin N)
    (z : Fin N ⊕ Fin K → Pt d q) :
    pairSum w (leftS N K) z = pairSum w (transS N K (some i)) z + 2 * selfInt w i z := by
  have h1 : leftS N K = insert (Sum.inl i) (transS N K (some i)) := by
    unfold transS; rw [Finset.insert_erase (inl_mem_leftS i)]
  have h2 : (Sum.inl i : Fin N ⊕ Fin K) ∉ transS N K (some i) := by simp [transS]
  conv_lhs => rw [h1]
  rw [pairSum_insert hwe h2]
  congr 2
  unfold selfInt
  symm
  refine Finset.sum_bij (fun k _ => Sum.inl k) ?_ ?_ ?_ ?_
  · intro k hk; simpa using hk
  · intro k _ k' _ h; simpa using h
  · rintro (j | j) hj
    · exact ⟨j, by simpa using hj, rfl⟩
    · simp at hj
  · intro k _; rfl

lemma pairSum_right {w : X d → ℝ≥0∞} (hwe : ∀ x, w (-x) = w x) (i : Fin N)
    (z : Fin N ⊕ Fin K → Pt d q) :
    pairSum w (transS N K (some i))ᶜ z = pairSum w (leftS N K)ᶜ z + 2 * mutInt w i z := by
  have h1 : (transS N K (some i))ᶜ = insert (Sum.inl i) (leftS N K)ᶜ := by
    unfold transS; rw [Finset.compl_erase]
  have h2 : (Sum.inl i : Fin N ⊕ Fin K) ∉ (leftS N K)ᶜ := by simp
  rw [h1, pairSum_insert hwe h2]
  congr 2
  unfold mutInt
  symm
  refine Finset.sum_bij (fun k _ => Sum.inr k) ?_ ?_ ?_ ?_
  · intro k _; simp
  · intro k _ k' _ h; simpa using h
  · rintro (j | j) hj
    · simp at hj
    · exact ⟨j, by simp, rfl⟩
  · intro k _; rfl

lemma pairSum_leftS (w : X d → ℝ≥0∞) (z : Fin N ⊕ Fin K → Pt d q) :
    pairSum w (leftS N K) z = pairSum w Finset.univ (z ∘ Sum.inl) := by
  unfold pairSum
  symm
  refine Finset.sum_bij (fun k _ => Sum.inl k) ?_ ?_ ?_ ?_
  · intro k _; simp
  · intro k _ k' _ h; simpa using h
  · rintro (j | j) hj
    · exact ⟨j, by simp, rfl⟩
    · simp at hj
  · intro i _
    refine Finset.sum_bij (fun k _ => Sum.inl k) ?_ ?_ ?_ ?_
    · intro k hk; simpa using hk
    · intro k _ k' _ h; simpa using h
    · rintro (j | j) hj
      · exact ⟨j, by simpa using hj, rfl⟩
      · simp at hj
    · intro k _; rfl

lemma pairSum_leftS_compl (w : X d → ℝ≥0∞) (z : Fin N ⊕ Fin K → Pt d q) :
    pairSum w (leftS N K)ᶜ z = pairSum w Finset.univ (z ∘ Sum.inr) := by
  unfold pairSum
  symm
  refine Finset.sum_bij (fun k _ => Sum.inr k) ?_ ?_ ?_ ?_
  · intro k _; simp
  · intro k _ k' _ h; simpa using h
  · rintro (j | j) hj
    · simp at hj
    · exact ⟨j, by simp, rfl⟩
  · intro i _
    refine Finset.sum_bij (fun k _ => Sum.inr k) ?_ ?_ ?_ ?_
    · intro k hk; simpa using hk
    · intro k _ k' _ h; simpa using h
    · rintro (j | j) hj
      · simp at hj
      · exact ⟨j, by simpa using hj, rfl⟩
    · intro k _; rfl

end two

/-! ### The variational argument -/

/-- **One-particle transfer**, before normalizing the components. `F i` is the wave function after
the transfer of the particle `i` with the amplitude `uᵢ`: its particles in `transS N K (some i)`
form the first system. -/
theorem GC.IsMinimizer.transfer_core {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞}
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {Γ : GC d q s} (h : Γ.IsMinimizer ħ w) (N K : ℕ)
    {u : Fin N → (Fin N ⊕ Fin K → X d) → ℝ} {L : ℝ≥0} {M : ℝ} (hL : ∀ i, LipschitzWith L (u i))
    (hM : ∀ i x, |u i x| ≤ M)
    {f : ((Γ N).Ω × (Γ K).Ω) × (Fin N ⊕ Fin K → Pt d q) → ℂ} (hff : f = tens (Γ N).ψ (Γ K).ψ)
    (hadm1 : ∀ t, s.Adm (leftS N K) fun z => (smallG u t none (pos z.2) : ℂ) * f z)
    (hadm2 : ∀ t, s.Adm (leftS N K)ᶜ fun z => (smallG u t none (pos z.2) : ℂ) * f z)
    {F : Fin N → ((Γ N).Ω × (Γ K).Ω) × (Fin N ⊕ Fin K → Pt d q) → ℂ} (hFm : ∀ i, Measurable (F i))
    (hF1 : ∀ i, s.Adm (transS N K (some i)) (F i)) (hF2 : ∀ i, s.Adm (transS N K (some i))ᶜ (F i))
    (hF3 : ∀ i (O : (Fin N ⊕ Fin K → Pt d q) → ℝ≥0∞), Measurable O →
      (∀ p ∈ (transS N K (some i))ᶜ, ∀ z, O (z ∘ Equiv.swap (Sum.inl i) p) = O z) →
      expect ((Γ N).μ.prod (Γ K).μ) (F i) O
        = expect ((Γ N).μ.prod (Γ K).μ) (fun z => (u i (pos z.2) : ℂ) * f z) O)
    (hF4 : ∀ i, kin ((Γ N).μ.prod (Γ K).μ) (F i)
      ≤ kin ((Γ N).μ.prod (Γ K).μ) (fun z => (u i (pos z.2) : ℂ) * f z)) :
    ∑ i, expect ((Γ N).μ.prod (Γ K).μ) f (fun z => ENNReal.ofReal (u i (pos z) ^ 2) * selfInt w i z)
      ≤ ∑ i, expect ((Γ N).μ.prod (Γ K).μ) f
            (fun z => ENNReal.ofReal (u i (pos z) ^ 2) * mutInt w i z)
        + ENNReal.ofReal (ħ ^ 2) * ∑ i, expect ((Γ N).μ.prod (Γ K).μ) f
            (fun z => gradSqP (u i) (pos z)) := by
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0; simp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, hN0⟩ 0)
  set μ := (Γ N).μ.prod (Γ K).μ with hμ
  have hfm : Measurable f := hff ▸ measurable_tens (Γ N).meas (Γ K).meas
  have hfmass : mass μ f = (Γ N).trace * (Γ K).trace := by rw [hff]; exact mass_tens _ _
  have hffin : mass μ f ≠ ∞ := by
    rw [hfmass]; exact ENNReal.mul_ne_top (Γ N).trace_ne_top (Γ K).trace_ne_top
  have hum : ∀ i, Measurable fun z : Fin N ⊕ Fin K → Pt d q => u i (pos z) := fun i =>
    (hL i).continuous.measurable.comp measurable_pos
  have hUm : ∀ i, Measurable fun z : Fin N ⊕ Fin K → Pt d q => ENNReal.ofReal (u i (pos z) ^ 2) :=
    fun i => ((hum i).pow_const 2).ennreal_ofReal
  have hsm := fun i => measurable_selfInt (q := q) (K := K) hw (i : Fin N)
  have hmm := fun i => measurable_mutInt (q := q) (K := K) hw (i : Fin N)
  have hps := fun S : Finset (Fin N ⊕ Fin K) => measurable_pairSum (q := q) hw S
  set WW := ∑ i, expect μ f (fun z => ENNReal.ofReal (u i (pos z) ^ 2) * selfInt w i z) with hWW
  set VV := ∑ i, expect μ f (fun z => ENNReal.ofReal (u i (pos z) ^ 2) * mutInt w i z) with hVV
  set GG := ∑ i, expect μ f (fun z => gradSqP (u i) (pos z)) with hGG
  set e := ENNReal.ofReal (ħ ^ 2) with he
  set R := ((Fintype.card (Fin N ⊕ Fin K) * d : ℕ) : ℝ≥0∞)
    * ENNReal.ofReal ((2 * Fintype.card (Fin N) * M * L) ^ 2) * mass μ f with hR
  have hRfin : R ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    ENNReal.ofReal_ne_top) hffin
  -- the energy of the two components
  set O₀ : (Fin N ⊕ Fin K → Pt d q) → ℝ≥0∞ :=
    fun z => pairSum w (leftS N K) z + pairSum w (leftS N K)ᶜ z with hO₀
  have hO₀m : Measurable O₀ := (hps _).add (hps _)
  have hE : 2 * ((Γ K).trace * (Γ N).energy ħ w + (Γ N).trace * (Γ K).energy ħ w)
      = 2 * (e * kin μ f) + expect μ f O₀ := by
    have e1 : kin μ f = (Γ K).trace * (Γ N).kinetic + (Γ N).trace * (Γ K).kinetic := by
      rw [hff, kin_tens _ _ (Γ N).meas (Γ K).meas, mul_comm]; rfl
    have e2 : expect μ f O₀ = 2 * ((Γ K).trace * (Γ N).cost w + (Γ N).trace * (Γ K).cost w) := by
      have c1 : pairSum (q := q) w (leftS N K) = fun z => pairSum w Finset.univ (z ∘ Sum.inl) :=
        funext fun z => pairSum_leftS w z
      have c2 : pairSum (q := q) w (leftS N K)ᶜ = fun z => pairSum w Finset.univ (z ∘ Sum.inr) :=
        funext fun z => pairSum_leftS_compl w z
      rw [hO₀, expect_add μ hfm (hps _), hff, c1, c2,
        expect_tens_left _ _ (measurable_pairSum hw _),
        expect_tens_right _ _ (measurable_pairSum hw _), ← Comp.two_mul_cost hw hwe,
        ← Comp.two_mul_cost hw hwe]
      ring
    rw [e1, e2]; unfold Comp.energy; ring
  have hEfin : 2 * ((Γ K).trace * (Γ N).energy ħ w + (Γ N).trace * (Γ K).energy ħ w) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (Γ K).trace_ne_top (h.comp_energy_ne_top N),
        ENNReal.mul_ne_top (Γ N).trace_ne_top (h.comp_energy_ne_top K)⟩)
  -- the inequality for a small rate
  have main : ∀ t : ℝ, 0 < t → t * (Fintype.card (Fin N) * M ^ 2) ≤ 1 / 2 →
      WW ≤ VV + e * GG + ENNReal.ofReal t * (e * R) := by
    intro t ht htM
    set T := ENNReal.ofReal t with hT
    have hT0 : T ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
    have hTtop : T ≠ ∞ := ENNReal.ofReal_ne_top
    have hsq : ‖((√t : ℝ) : ℂ)‖ₑ ^ 2 = T := by
      rw [Flow.enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht.le]
    set g : Option (Fin N) → ((Γ N).Ω × (Γ K).Ω) × (Fin N ⊕ Fin K → Pt d q) → ℂ := fun a =>
      match a with
      | none => fun z => (smallG u t none (pos z.2) : ℂ) * f z
      | some i => fun z => ((√t : ℝ) : ℂ) * F i z with hg
    have hgm : ∀ a, Measurable (g a) := by
      rintro (_ | i)
      · exact (Complex.measurable_ofReal.comp ((measurable_smallG (fun i => (hL i).continuous)
          none).comp (measurable_pos.comp measurable_snd))).mul hfm
      · exact (hFm i).const_mul _
    set Q : (Fin N ⊕ Fin K → Pt d q) → ℝ≥0∞ :=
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
    have hgn : ∀ O : (Fin N ⊕ Fin K → Pt d q) → ℝ≥0∞,
        expect μ (g none) O = expect μ f (fun z => Q z * O z) := fun O =>
      expect_mul_left μ f (fun z => smallG u t none (pos z)) O
    have hgs : ∀ i (O : (Fin N ⊕ Fin K → Pt d q) → ℝ≥0∞), Measurable O →
        (∀ p ∈ (transS N K (some i))ᶜ, ∀ z, O (z ∘ Equiv.swap (Sum.inl i) p) = O z) →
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
    have hsum : ∀ O : Option (Fin N) → (Fin N ⊕ Fin K → Pt d q) → ℝ≥0∞, (∀ a, Measurable (O a)) →
        (∀ i, ∀ p ∈ (transS N K (some i))ᶜ, ∀ z,
          O (some i) (z ∘ Equiv.swap (Sum.inl i) p) = O (some i) z) →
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
    have hconst : ∀ O : (Fin N ⊕ Fin K → Pt d q) → ℝ≥0∞, Measurable O →
        (∀ (π : Equiv.Perm (Fin N ⊕ Fin K)) z, O (z ∘ π) = O z) →
        ∑ a, expect μ (g a) O = expect μ f O := by
      intro O hO hOs
      rw [hsum (fun _ => O) (fun _ => hO) (fun i p _ z => hOs _ z)]
      congr 1; ext1 z
      rw [← Finset.sum_mul, ← add_mul, hone, one_mul]
    have hswap : ∀ i, ∀ p ∈ (transS N K (some i))ᶜ, ∀ j,
        (j ∈ (transS N K (some i))ᶜ ↔ Equiv.swap (Sum.inl i) p j ∈ (transS N K (some i))ᶜ) := by
      intro i p hp j
      have h0 : (Sum.inl i : Fin N ⊕ Fin K) ∈ (transS N K (some i))ᶜ := by simp [transS]
      refine ⟨fun hj => swap_mem h0 hp hj, fun hj => ?_⟩
      have := swap_mem h0 hp hj
      simpa using this
    have hswap' : ∀ i, ∀ p ∈ (transS N K (some i))ᶜ, ∀ j,
        (j ∈ transS N K (some i) ↔ Equiv.swap (Sum.inl i) p j ∈ transS N K (some i)) := by
      intro i p hp j
      have := not_congr (hswap i p hp j)
      simpa using this
    -- the variational principle
    have key := h.master hw hwe N K μ (transS N K) (f := g) hgm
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
        rw [hconst 1 measurable_one (fun _ _ => rfl), ← mass_eq_expect, hfmass, mul_comm])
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
    have hcost : ∑ a, (expect μ (g a) (pairSum w (transS N K a))
          + expect μ (g a) (pairSum w (transS N K a)ᶜ)) + 2 * (T * WW)
        = expect μ f O₀ + 2 * (T * VV) := by
      have e1 : ∀ a, expect μ (g a) (pairSum w (transS N K a))
          + expect μ (g a) (pairSum w (transS N K a)ᶜ)
          = expect μ (g a) (fun z => pairSum w (transS N K a) z + pairSum w (transS N K a)ᶜ z) :=
        fun a => (expect_add μ (hgm a) (hps _)).symm
      simp_rw [e1]
      rw [hsum (fun a z => pairSum w (transS N K a) z + pairSum w (transS N K a)ᶜ z)
        (fun a => (hps _).add (hps _)) (fun i p hp z => by
          rw [pairSum_comp w (hswap' i p hp), pairSum_comp w (hswap i p hp)])]
      have e2 : ∀ H : Fin N → (Fin N ⊕ Fin K → Pt d q) → ℝ≥0∞, (∀ i, Measurable (H i)) →
          2 * (T * ∑ i, expect μ f (fun z => ENNReal.ofReal (u i (pos z) ^ 2) * H i z))
          = expect μ f (fun z => 2 * (T * ∑ i, ENNReal.ofReal (u i (pos z) ^ 2) * H i z)) := by
        intro H hH
        rw [expect_const_mul μ (by simp), expect_const_mul μ hTtop, expect_sum μ hfm
          (fun i => (hUm i).fun_mul (hH i))]
      rw [hWW, hVV, e2 _ hsm, e2 _ hmm]
      have m1 : Measurable fun z : Fin N ⊕ Fin K → Pt d q => Q z * (pairSum w (transS N K none) z
          + pairSum w (transS N K none)ᶜ z) + ∑ i, T * ENNReal.ofReal (u i (pos z) ^ 2)
          * (pairSum w (transS N K (some i)) z + pairSum w (transS N K (some i))ᶜ z) :=
        (hQm.mul ((hps _).add (hps _))).add (Finset.measurable_fun_sum _ fun i _ =>
          ((hUm i).const_mul T).mul ((hps _).add (hps _)))
      rw [← expect_add μ hfm m1, ← expect_add μ hfm hO₀m]
      congr 1; ext1 z
      have h3 : ∀ i, T * ENNReal.ofReal (u i (pos z) ^ 2)
          * (pairSum w (transS N K (some i)) z + pairSum w (transS N K (some i))ᶜ z)
          + 2 * (T * (ENNReal.ofReal (u i (pos z) ^ 2) * selfInt w i z))
          = T * ENNReal.ofReal (u i (pos z) ^ 2) * O₀ z
            + 2 * (T * (ENNReal.ofReal (u i (pos z) ^ 2) * mutInt w i z)) := by
        intro i
        simp only [hO₀]
        rw [pairSum_left hwe i z, pairSum_right hwe i z]; ring
      have h4 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = Finset.univ)
        fun i _ => h3 i
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at h4
      simp_rw [Finset.mul_sum]
      rw [add_assoc, h4, ← add_assoc]
      have h5 := hone z
      have h6 : Q z * (pairSum w (transS N K none) z + pairSum w (transS N K none)ᶜ z)
          = Q z * O₀ z := rfl
      rw [h6, ← add_mul, h5, one_mul]
    -- conclusion
    have h2T : 2 * T ≠ 0 := mul_ne_zero (by simp) hT0
    have h2T' : 2 * T ≠ ∞ := ENNReal.mul_ne_top (by simp) hTtop
    have h7 : 2 * (e * kin μ f) + expect μ f O₀ + 2 * T * WW
        ≤ 2 * (e * kin μ f) + expect μ f O₀ + 2 * T * (VV + e * GG + T * (e * R)) := by
      calc _ = 2 * ((Γ K).trace * (Γ N).energy ħ w + (Γ N).trace * (Γ K).energy ħ w)
            + 2 * (T * WW) := by rw [hE]; ring
        _ ≤ 2 * (e * ∑ a, kin μ (g a)) + (∑ a, (expect μ (g a) (pairSum w (transS N K a))
          + expect μ (g a) (pairSum w (transS N K a)ᶜ)) + 2 * (T * WW)) := by
            rw [← add_assoc]; gcongr
        _ ≤ 2 * (e * (kin μ f + T * GG + T * (T * R))) + (expect μ f O₀ + 2 * (T * VV)) := by
            rw [hcost]; gcongr
        _ = _ := by ring
    rw [hE] at hEfin
    have h8 := (ENNReal.add_le_add_iff_left hEfin).1 h7
    exact (ENNReal.mul_le_mul_iff_right h2T h2T').1 h8
  -- the limit of a small rate
  set D : ℝ := 2 * (Fintype.card (Fin N) * M ^ 2) + 1 with hD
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
  have h2 : (Fintype.card (Fin N) * M ^ 2 : ℝ) ≤ D / 2 := by rw [hD]; linarith
  calc 1 / D * (1 / ((n : ℝ) + 1)) * (Fintype.card (Fin N) * M ^ 2)
      ≤ 1 / D * 1 * (D / 2) := by gcongr
    _ = 1 / 2 := by field_simp

end GCOT
