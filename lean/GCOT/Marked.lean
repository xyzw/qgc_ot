import GCOT.DiagBound

/-!
# One marked particle

The weighted diagonal estimate in the form of the paper, for one function `G`. If `G` is symmetric in
the unmarked particles, it follows from the version for families and from the invariance of the law
under the permutations of the particles. In general we replace `G` by `(∑_σ G_σ²)^{1/2}`, where
`G_σ(x) = G(x ∘ σ)` and the sum is over the permutations `σ` of the unmarked particles.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-- The law of the positions is invariant under permutations. -/
lemma Comp.lintegral_plaw_perm {n : ℕ} (C : Comp d q s n) (π : Equiv.Perm (Fin n))
    {F : (Fin n → X d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (x ∘ π) ∂C.plaw = ∫⁻ x, F x ∂C.plaw := by
  have hF' : Measurable fun x : Fin n → X d => F (x ∘ π) := hF.comp (by fun_prop)
  have m1 : Measurable fun z : Fin n → Pt d q => F (pos z) := hF.comp measurable_pos
  have m2 : Measurable fun z : Fin n → Pt d q => F (pos z ∘ π) := hF'.comp measurable_pos
  unfold Comp.plaw
  rw [lintegral_map hF' measurable_pos, lintegral_map hF measurable_pos, C.lintegral_law m1,
    C.lintegral_law m2]
  unfold Comp.ex expect
  have hm : Measurable fun z : C.Ω × (Fin n → Pt d q) => F (pos z.2) * ‖C.ψ z‖ₑ ^ 2 :=
    (m1.comp measurable_snd).mul C.measurable_sq
  rw [← ((MeasurePreserving.id C.μ).prod (measurePreserving_relabel π)).lintegral_comp hm]
  refine lintegral_congr fun z => ?_
  have h1 := C.symm π z.1 z.2
  show F (pos z.2 ∘ π) * ‖C.ψ z‖ₑ ^ 2 = F (pos z.2 ∘ π) * ‖C.ψ (z.1, z.2 ∘ π)‖ₑ ^ 2
  rw [h1, eNorm_mul, Stat.enorm_sgn, one_mul]

lemma selfP_perm (w : X d → ℝ≥0∞) {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) (x : Fin n → X d) :
    selfP w i (x ∘ π) = selfP w (π i) x := by
  unfold selfP
  refine Finset.sum_bij (fun j _ => π j) (fun j hj => ?_) (fun j _ k _ h => π.injective h)
    (fun j hj => ⟨π.symm j, ?_, by simp⟩) fun j _ => rfl
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hj ⊢
    exact fun h => hj (π.injective h)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hj ⊢
    exact fun h => hj (by rw [← h]; simp)

lemma gradSqP_perm {n : ℕ} (G : (Fin n → X d) → ℝ) (π : Equiv.Perm (Fin n)) (x : Fin n → X d) :
    gradSqP (fun x => G (x ∘ π)) x = gradSqP G (x ∘ π) := by
  unfold gradSqP
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  have e : (fun t : ℝ => G ((x + t • dirP (π i) c) ∘ π)) = fun t => G (x ∘ π + t • dirP i c) := by
    ext1 t
    congr 1
    ext1 j
    by_cases h : j = i
    · subst h; simp [dirP]
    · simp [dirP, h]
  show ‖deriv (fun t : ℝ => G ((x + t • dirP (π i) c) ∘ π)) 0‖ₑ ^ 2 = _
  rw [e]; rfl

/-- The weighted diagonal estimate for one marked particle and a function `G` which is symmetric in
the particles `j ≠ i₀`. The symmetry is removed in `GC.DiagBound.marked`. -/
theorem GC.DiagBound.marked_symm {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞} {B : ℝ≥0∞}
    (h : Γ.DiagBound ħ w B) (hw : Measurable w) {N : ℕ} (i₀ : Fin N) {G : (Fin N → X d) → ℝ}
    (hG : BL G) (hsym : ∀ π : Equiv.Perm (Fin N), π i₀ = i₀ → ∀ x, G (x ∘ π) = G x) :
    ∫⁻ x, ENNReal.ofReal (G x ^ 2) * selfP w i₀ x ∂(Γ N).plaw
      ≤ ∫⁻ x, ENNReal.ofReal (G x ^ 2) * B + ENNReal.ofReal (ħ ^ 2) * gradSqP G x ∂(Γ N).plaw := by
  have hGm := hG.continuous.measurable
  have hlip : ∀ π : Equiv.Perm (Fin N), LipschitzWith 1 fun x : Fin N → X d => x ∘ π := fun π =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul]
      exact (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist x y (π j)
  set F : Fin N → (Fin N → X d) → ℝ := fun i x => G (x ∘ Equiv.swap i₀ i) with hF
  have hFe : EquivG F := by
    intro π i x
    have h0 : ((Equiv.swap i₀ (π i)) * (π * Equiv.swap i₀ i)) i₀ = i₀ := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have h1 := hsym _ h0 (x ∘ Equiv.swap i₀ (π i))
    simp only [hF]
    rw [← h1]
    congr 1
    ext1 j
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  have h1 := h N F (fun i => hG.comp (hlip _)) hFe
  have hs : ∀ i x, selfP w i x = selfP w i₀ (x ∘ Equiv.swap i₀ i) := fun i x => by
    rw [selfP_perm, Equiv.swap_apply_left]
  have hg : ∀ i x, gradSqP (F i) x = gradSqP G (x ∘ Equiv.swap i₀ i) := fun i x =>
    gradSqP_perm G _ x
  have m1 : Measurable fun x => ENNReal.ofReal (G x ^ 2) * selfP w i₀ x :=
    (hGm.pow_const 2).ennreal_ofReal.mul (measurable_selfP hw i₀)
  have m2 : Measurable fun x => ENNReal.ofReal (G x ^ 2) * B
      + ENNReal.ofReal (ħ ^ 2) * gradSqP G x :=
    ((hGm.pow_const 2).ennreal_ofReal.mul_const _).add
      ((measurable_gradSqP hG.continuous).const_mul _)
  have e1 : ∀ i, ∫⁻ x, ENNReal.ofReal (F i x ^ 2) * selfP w i x ∂(Γ N).plaw
      = ∫⁻ x, ENNReal.ofReal (G x ^ 2) * selfP w i₀ x ∂(Γ N).plaw := fun i => by
    rw [← (Γ N).lintegral_plaw_perm (Equiv.swap i₀ i) m1]
    exact lintegral_congr fun x => by rw [hs i x]
  have e2 : ∀ i, ∫⁻ x, ENNReal.ofReal (F i x ^ 2) * B
        + ENNReal.ofReal (ħ ^ 2) * gradSqP (F i) x ∂(Γ N).plaw
      = ∫⁻ x, ENNReal.ofReal (G x ^ 2) * B + ENNReal.ofReal (ħ ^ 2) * gradSqP G x ∂(Γ N).plaw :=
    fun i => by
      rw [← (Γ N).lintegral_plaw_perm (Equiv.swap i₀ i) m2]
      exact lintegral_congr fun x => by rw [hg i x]
  simp_rw [e1, e2] at h1
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul] at h1
  have hN : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fin.pos i₀).ne'
  exact (ENNReal.mul_le_mul_iff_right hN (ENNReal.natCast_ne_top N)).1 h1

/-! ### Functions without symmetry -/

/-- The function `(∑ₐ fₐ²)^{1/2}` is bounded and Lipschitz. -/
lemma BL.sqrt_sum_sq {E A : Type*} [PseudoMetricSpace E] [Fintype A] {f : A → E → ℝ}
    (hf : ∀ a, BL (f a)) : BL fun x => √(∑ a, f a x ^ 2) := by
  obtain ⟨L, M, hL, hM⟩ := BL.uniform hf
  have h1 : LipschitzWith L fun x a => f a x := LipschitzWith.of_dist_le_mul fun x y =>
    (dist_pi_le_iff (by positivity)).2 fun a => (hL a).dist_le_mul x y
  have h2 := lipschitzWith_one_norm.comp ((PiLp.lipschitzWith_toLp 2 fun _ : A => ℝ).comp h1)
  have e : (norm ∘ (WithLp.toLp 2 ∘ fun x a => f a x) : E → ℝ) = fun x => √(∑ a, f a x ^ 2) := by
    ext1 x
    simp [EuclideanSpace.norm_eq]
  rw [e] at h2
  refine ⟨⟨_, h2⟩, √(∑ _a : A, M ^ 2), fun x => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM a x) 2

/-- The derivative of `(∑ₐ fₐ²)^{1/2}`, by the Cauchy-Schwarz inequality. -/
lemma lineDeriv_sqrt_sum_sq_le {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype A]
    {f : A → E → ℝ} {x v : E} (h : ∀ a, LineDifferentiableAt ℝ (f a) x v) :
    lineDeriv ℝ (fun x => √(∑ a, f a x ^ 2)) x v ^ 2 ≤ ∑ a, lineDeriv ℝ (f a) x v ^ 2 := by
  have hS : 0 ≤ ∑ a, f a x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hS.eq_or_lt with h0 | h0
  · have h1 : IsLocalMin (fun t : ℝ => √(∑ a, f a (x + t • v) ^ 2)) 0 := by
      refine Eventually.of_forall fun t => ?_
      simp only [zero_smul, add_zero]
      rw [← h0, Real.sqrt_zero]
      exact Real.sqrt_nonneg _
    have h2 : lineDeriv ℝ (fun x => √(∑ a, f a x ^ 2)) x v = 0 := h1.deriv_eq_zero
    rw [h2, zero_pow two_ne_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have h1 : ∀ a, HasDerivAt (fun t : ℝ => f a (x + t • v)) (lineDeriv ℝ (f a) x v) 0 :=
      fun a => (h a).hasLineDerivAt
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (h1 a).fun_pow 2
    have h3 := h2.sqrt (by simpa using h0.ne')
    have h4 : lineDeriv ℝ (fun x => √(∑ a, f a x ^ 2)) x v
        = (∑ a, f a x * lineDeriv ℝ (f a) x v) / √(∑ a, f a x ^ 2) := by
      refine h3.deriv.trans ?_
      simp only [zero_smul, add_zero]
      rw [← mul_div_mul_left (∑ a, f a x * lineDeriv ℝ (f a) x v) _ (two_ne_zero (α := ℝ)),
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      norm_num [mul_assoc]
    rw [h4, div_pow, Real.sq_sqrt hS, div_le_iff₀ h0, mul_comm]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- `|∇(∑ₐ fₐ²)^{1/2}|² ≤ ∑ₐ |∇fₐ|²`. -/
lemma gradSqP_sqrt_sum_sq_le {A : Type*} [Fintype A] {n : ℕ} {f : A → (Fin n → X d) → ℝ}
    (hf : ∀ a, BL (f a)) :
    ∀ᵐ x, gradSqP (fun x => √(∑ a, f a x ^ 2)) x ≤ ∑ a, gradSqP (f a) x := by
  have h1 : ∀ᵐ x, ∀ (a : A) (i : Fin n) (c : Fin d), LineDifferentiableAt ℝ (f a) x (dirP i c) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun i => ae_all_iff.2 fun c =>
      (hf a).1.choose_spec.ae_lineDifferentiableAt (μ := volume) (dirP i c)
  filter_upwards [h1] with x hx
  have e : ∑ a, gradSqP (f a) x = ∑ i, ∑ c, ∑ a, ‖lineDeriv ℝ (f a) x (dirP i c)‖ₑ ^ 2 := by
    unfold gradSqP
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [e]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => ?_
  simp_rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]
  exact (ENNReal.ofReal_le_ofReal (lineDeriv_sqrt_sum_sq_le fun a => hx a i c)).trans
    (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).le

/-- The sum over a finite family of permutations of the particles. -/
lemma Comp.lintegral_plaw_sum_perm {n : ℕ} (C : Comp d q s n) {A : Type*} [Fintype A]
    (π : A → Equiv.Perm (Fin n)) {F : (Fin n → X d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∑ a, F (x ∘ π a) ∂C.plaw = Fintype.card A * ∫⁻ x, F x ∂C.plaw := by
  have h1 : ∀ a, Measurable fun x : Fin n → X d => F (x ∘ π a) := fun a => hF.comp (by fun_prop)
  rw [lintegral_finsetSum _ fun a _ => h1 a]
  simp_rw [C.lintegral_plaw_perm _ hF]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The weighted diagonal estimate for one marked particle** (`eq:weighted_diagonal_estimate`):
for every bounded Lipschitz function `G`,
`E_N[G² ∑_{j ≠ i₀} w(x_{i₀}-xⱼ)] ≤ E_N[B G² + ħ² |∇G|²]`. -/
theorem GC.DiagBound.marked {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞} {B : ℝ≥0∞}
    (h : Γ.DiagBound ħ w B) (hw : Measurable w) {N : ℕ} (i₀ : Fin N) {G : (Fin N → X d) → ℝ}
    (hG : BL G) :
    ∫⁻ x, ENNReal.ofReal (G x ^ 2) * selfP w i₀ x ∂(Γ N).plaw
      ≤ ∫⁻ x, ENNReal.ofReal (G x ^ 2) * B + ENNReal.ofReal (ħ ^ 2) * gradSqP G x ∂(Γ N).plaw := by
  classical
  let H := MulAction.stabilizer (Equiv.Perm (Fin N)) i₀
  have hGm := hG.continuous.measurable
  have hlip : ∀ π : Equiv.Perm (Fin N), LipschitzWith 1 fun x : Fin N → X d => x ∘ π := fun π =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul]
      exact (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist x y (π j)
  set F : H → (Fin N → X d) → ℝ := fun σ x => G (x ∘ (σ : Equiv.Perm (Fin N))) with hF
  have hFb : ∀ σ, BL (F σ) := fun σ => hG.comp (hlip _)
  have hsq : ∀ x, ENNReal.ofReal (√(∑ σ, F σ x ^ 2) ^ 2) = ∑ σ, ENNReal.ofReal (F σ x ^ 2) :=
    fun x => by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  have h1 := h.marked_symm hw i₀ (BL.sqrt_sum_sq hFb) fun π hπ x => by
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨π, hπ⟩ : H)) _ _ fun σ => ?_
    rfl
  have m1 : Measurable fun x => ENNReal.ofReal (G x ^ 2) * selfP w i₀ x :=
    (hGm.pow_const 2).ennreal_ofReal.mul (measurable_selfP hw i₀)
  have m2 : Measurable fun x => ENNReal.ofReal (G x ^ 2) * B
      + ENNReal.ofReal (ħ ^ 2) * gradSqP G x :=
    ((hGm.pow_const 2).ennreal_ofReal.mul_const _).add
      ((measurable_gradSqP hG.continuous).const_mul _)
  have e1 : ∫⁻ x, ENNReal.ofReal (√(∑ σ, F σ x ^ 2) ^ 2) * selfP w i₀ x ∂(Γ N).plaw
      = Fintype.card H * ∫⁻ x, ENNReal.ofReal (G x ^ 2) * selfP w i₀ x ∂(Γ N).plaw := by
    rw [← (Γ N).lintegral_plaw_sum_perm (fun σ : H => (σ : Equiv.Perm (Fin N))) m1]
    refine lintegral_congr fun x => ?_
    rw [hsq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [selfP_perm, show (σ : Equiv.Perm (Fin N)) i₀ = i₀ from σ.2]
  have e2 : ∫⁻ x, ENNReal.ofReal (√(∑ σ, F σ x ^ 2) ^ 2) * B
        + ENNReal.ofReal (ħ ^ 2) * gradSqP (fun x => √(∑ σ, F σ x ^ 2)) x ∂(Γ N).plaw
      ≤ Fintype.card H * ∫⁻ x, ENNReal.ofReal (G x ^ 2) * B
          + ENNReal.ofReal (ħ ^ 2) * gradSqP G x ∂(Γ N).plaw := by
    rw [← (Γ N).lintegral_plaw_sum_perm (fun σ : H => (σ : Equiv.Perm (Fin N))) m2]
    refine lintegral_mono_ae ?_
    filter_upwards [(Γ N).plaw_ac.ae_le (gradSqP_sqrt_sum_sq_le hFb)] with x hx
    rw [hsq, Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add le_rfl (mul_le_mul_right (hx.trans (le_of_eq ?_)) _)
    exact Finset.sum_congr rfl fun σ _ => gradSqP_perm G _ x
  have hc : (Fintype.card H : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (ENNReal.mul_le_mul_iff_right hc (ENNReal.natCast_ne_top _)).1 ((e1.symm.le.trans h1).trans e2)

end GCOT
