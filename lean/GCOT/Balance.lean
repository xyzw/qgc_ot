import GCOT.Resample
import GCOT.Vary
import GCOT.ExcRemove

/-!
# Correlating the particles in `B`

If `Ψ` has the product structure in `B` for every particle, the families
`h_a(x_i) h'_a(x_k)` and `h_a(x_i) h'_{¬a}(x_k)`, `i ≠ k`, `a ∈ {true, false}` are balanced, as soon as `∫ h_a² ρ` and
`∫ h'_a² ρ` do not depend on `a`. The first variation then gives an identity for the interaction
(`GC.IsMinimizer.correlation_identity`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q m : ℕ} {s : Stat}

lemma bool_sum_eq {X : Bool → Bool → ℝ≥0∞} (h : (∀ a b b', X a b = X a b') ∨ ∀ a a' b, X a b = X a' b) :
    ∑ a, X a a = ∑ a, X a (!a) := by
  simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false]
  rcases h with h | h
  · rw [h true true false, h false false true]
  · rw [h true false true, h false true false, add_comm]

section kinetic

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {r : X d → ℝ} {B : Set (X d)}
  {Ψ : Ω × (Fin (m + 1) → Pt d q) → ℂ}

lemma PS.kinOne_eq (hr : Measurable r) (hΨ : Measurable Ψ) {k l : Fin (m + 1)} (hl : l ≠ k) (h : PS μ k r B Ψ)
    {u : Ω × (Fin (m + 1) → Pt d q) → ℂ} (hu : Measurable u) (hui : IndepOf k u) {f f' : X d → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, x ∉ B → f x = 0) (hf' : Measurable f') (hf'0 : ∀ x, x ∉ B → f' x = 0)
    (he : massR r (fun x => ENNReal.ofReal (f x ^ 2)) = massR r fun x => ENNReal.ofReal (f' x ^ 2)) :
    kinOne μ l (fun z => (f (z.2 k).1 : ℂ) * (u z * Ψ z)) = kinOne μ l fun z => (f' (z.2 k).1 : ℂ) * (u z * Ψ z) := by
  unfold kinOne
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold Flow.energy
  congr 1; ext1 j
  unfold Flow.quot Flow.incr
  congr 1
  set T := (partFlow d q (Fin (m + 1)) l (coord c)).prodRight μ with hT
  set Ψ₂ : Ω × (Fin (m + 1) → Pt d q) → ℂ := fun z => u (T.act (step j) z) * Ψ (T.act (step j) z) - u z * Ψ z with hΨ₂
  have hPS : PS μ k r B Ψ₂ := ((h.mul hui).shift hl (coord c) (step j)).sub (h.mul hui)
  have hm : Measurable Ψ₂ := ((hu.mul hΨ).comp (T.mp _).measurable).sub (hu.mul hΨ)
  have e : ∀ g : X d → ℝ, ∀ z, ‖(g ((T.act (step j) z).2 k).1 : ℂ) * (u (T.act (step j) z) * Ψ (T.act (step j) z))
      - (g (z.2 k).1 : ℂ) * (u z * Ψ z)‖ₑ ^ 2 = ENNReal.ofReal (g (z.2 k).1 ^ 2) * 1 * ‖Ψ₂ z‖ₑ ^ 2 := by
    intro g z
    have e1 : (T.act (step j) z).2 k = z.2 k := by
      show moveOne l (step j • coord c) z.2 k = z.2 k
      rw [moveOne_apply, ite_eq_right (Ne.symm hl)]
    rw [e1, ← mul_sub, eNorm_mul, mul_pow, enorm_ofReal_sq, Flow.enorm_real_sq, mul_one]
  simp only [e]
  exact hPS.resample_eq hr hm (W := fun _ => 1) measurable_const (fun _ _ _ => rfl)
    (φ := fun x => ENNReal.ofReal (f x ^ 2)) (φ' := fun x => ENNReal.ofReal (f' x ^ 2))
    (hf.pow_const 2).ennreal_ofReal (fun x hx => by rw [hf0 x hx]; simp) (hf'.pow_const 2).ennreal_ofReal
    (fun x hx => by rw [hf'0 x hx]; simp) he

end kinetic

/-! ### The gradient of a product -/

lemma lineDeriv_mul_constR (f : X d → ℝ) (x v : X d) (b : ℝ) :
    deriv (fun t : ℝ => f (x + t • v) * b) 0 = lineDeriv ℝ f x v * b := by
  rw [deriv_mul_const_field]; rfl

lemma gradSqP_pair (f g : X d → ℝ) {i k : Fin (m + 1)} (hik : i ≠ k) (x : Fin (m + 1) → X d) :
    gradSqP (fun x => f (x i) * g (x k)) x
      = gradSq f (x i) * ENNReal.ofReal (g (x k) ^ 2) + ENNReal.ofReal (f (x i) ^ 2) * gradSq g (x k) := by
  have hd : ∀ (l : Fin (m + 1)) (c : Fin d), lineDeriv ℝ (fun x : Fin (m + 1) → X d => f (x i) * g (x k)) x (dirP l c)
      = if l = i then lineDeriv ℝ f (x i) (coord c) * g (x k) else
        if l = k then lineDeriv ℝ g (x k) (coord c) * f (x i) else 0 := by
    intro l c
    have e : ∀ (j : Fin (m + 1)) (t : ℝ), (x + t • (dirP l c : Fin (m + 1) → X d)) j
        = if l = j then x j + t • coord c else x j := fun j t => by
      unfold dirP
      rw [Pi.add_apply, Pi.smul_apply]
      split_ifs with h
      · subst h; rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (Ne.symm h), smul_zero, add_zero]
    unfold lineDeriv
    simp only [e]
    split_ifs with h1 h2 h3
    · exact absurd (h1.symm.trans h2) hik
    · exact lineDeriv_mul_constR f (x i) (coord c) (g (x k))
    · simp only [mul_comm (f (x i))]
      exact lineDeriv_mul_constR g (x k) (coord c) (f (x i))
    · simp
  unfold gradSqP
  simp only [hd]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ k⟩), Finset.sum_eq_zero (s := (Finset.univ.erase i).erase k)]
  · rw [add_zero]
    simp only [ite_true, ite_eq_right (Ne.symm hik)]
    unfold gradSq
    rw [Finset.sum_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [eNorm_mul, mul_pow, Flow.enorm_real_sq (g (x k))]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [eNorm_mul, mul_pow, Flow.enorm_real_sq (f (x i)), mul_comm]
  · intro l hl
    have h1 : l ≠ k := (Finset.mem_erase.1 hl).1
    have h2 : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
    simp [h1, h2]

/-! ### The families -/

/-- The ordered pairs of distinct particles, and a sign. -/
abbrev PairIx (m : ℕ) := {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2} × Bool

instance : MeasurableSpace (PairIx m) := ⊤
instance : MeasurableSingletonClass (PairIx m) := ⟨fun _ => trivial⟩

/-- The functions `g_a(x_i) g'_a(x_k)`, or `g_a(x_i) g'_{¬a}(x_k)`. -/
def pairFam (g g' : Bool → X d → ℝ) (a : PairIx m) (x : Fin (m + 1) → X d) : ℝ := g a.2 (x a.1.1.1) * g' a.2 (x a.1.1.2)

/-- The hypotheses on the functions. -/
structure TestFam (r : X d → ℝ) (B : Set (X d)) (g : Bool → X d → ℝ) : Prop where
  bl : ∀ a, BL (g a)
  zero : ∀ a x, x ∉ B → g a x = 0
  mass : ∀ a b, massR r (fun x => ENNReal.ofReal (g a x ^ 2)) = massR r fun x => ENNReal.ofReal (g b x ^ 2)

lemma TestFam.not {r : X d → ℝ} {B : Set (X d)} {g : Bool → X d → ℝ} (h : TestFam r B g) :
    TestFam r B fun a => g (!a) := ⟨fun a => h.bl (!a), fun a => h.zero (!a), fun a b => h.mass (!a) (!b)⟩

lemma BL.eval {f : X d → ℝ} (hf : BL f) (i : Fin (m + 1)) : BL fun x : Fin (m + 1) → X d => f (x i) := by
  obtain ⟨⟨L, hL⟩, M, hM⟩ := hf
  exact ⟨⟨L, LipschitzWith.of_dist_le_mul fun x y => (hL.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) L.coe_nonneg)⟩, M, fun x => hM _⟩

lemma indep_fn {Ω : Type} {Y : Type*} [MeasurableSpace Ω] {i l : Fin (m + 1)} (hl : l ≠ i) (f : X d → Y) :
    IndepOf i fun z : Ω × (Fin (m + 1) → Pt d q) => f (z.2 l).1 := fun y x x' =>
  congrArg (fun p : Pt d q => f p.1) (indepOf_eval hl y x x')

section pair

variable (C : Comp d q s (m + 1)) {r : X d → ℝ} {B : Set (X d)} {g g' : Bool → X d → ℝ} {i k : Fin (m + 1)}

/-- The expectation of `O` in the state `g_a(x_i) g'_b(x_k) ψ`. -/
noncomputable def pairEx (g g' : Bool → X d → ℝ) (i k : Fin (m + 1)) (O : (Fin (m + 1) → Pt d q) → ℝ≥0∞) (a b : Bool) : ℝ≥0∞ :=
  C.ex fun z => ENNReal.ofReal ((g a (z i).1 * g' b (z k).1) ^ 2) * O z

lemma pairEx_comm (O : (Fin (m + 1) → Pt d q) → ℝ≥0∞) (a b : Bool) :
    pairEx C g g' i k O a b = pairEx C g' g k i O b a := by
  unfold pairEx; simp only [mul_comm]

variable (hr : Measurable r) (hik : i ≠ k) (hk : PS C.μ k r B C.ψ) (hi : PS C.μ i r B C.ψ) (hg : TestFam r B g) (hg' : TestFam r B g')
include hr hik hk hg hg'

lemma pairEx_eq {O : (Fin (m + 1) → Pt d q) → ℝ≥0∞} (hO : Measurable O)
    (hOi : IndepOf k fun z : C.Ω × (Fin (m + 1) → Pt d q) => O z.2) (a b b' : Bool) :
    pairEx C g g' i k O a b = pairEx C g g' i k O a b' := by
  have hgm : Measurable (g a) := (hg.bl a).continuous.measurable
  have hp : Measurable fun z : C.Ω × (Fin (m + 1) → Pt d q) => (z.2 i).1 :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have h := hk.resample_eq hr C.meas (W := fun z => ENNReal.ofReal (g a (z.2 i).1 ^ 2) * O z.2)
    ((((hgm.comp hp).pow_const 2).ennreal_ofReal).mul (hO.comp measurable_snd))
    (fun y x x' => congrArg₂ (· * ·) (indep_fn hik (fun x => ENNReal.ofReal (g a x ^ 2)) y x x') (hOi y x x'))
    (φ := fun x => ENNReal.ofReal (g' b x ^ 2)) (φ' := fun x => ENNReal.ofReal (g' b' x ^ 2))
    (((hg'.bl b).continuous.measurable.pow_const 2).ennreal_ofReal) (fun x hx => by rw [hg'.zero b x hx]; simp)
    (((hg'.bl b').continuous.measurable.pow_const 2).ennreal_ofReal) (fun x hx => by rw [hg'.zero b' x hx]; simp)
    (hg'.mass b b')
  have e : ∀ c, pairEx C g g' i k O a c = ∫⁻ z, ENNReal.ofReal (g' c (z.2 k).1 ^ 2)
      * (ENNReal.ofReal (g a (z.2 i).1 ^ 2) * O z.2) * ‖C.ψ z‖ₑ ^ 2 ∂(C.μ.prod (confMeas d q (Fin (m + 1)))) := by
    intro c
    unfold pairEx Comp.ex expect
    refine lintegral_congr fun z => ?_
    show ENNReal.ofReal ((g a (z.2 i).1 * g' c (z.2 k).1) ^ 2) * O z.2 * ‖C.ψ z‖ₑ ^ 2 = _
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]; ring
  rw [e, e]; exact h

include hi in
/-- The sums over the signs agree, for the observables which do not depend on one of the two particles. -/
lemma pairEx_sum {O : (Fin (m + 1) → Pt d q) → ℝ≥0∞} (hO : Measurable O)
    (hOi : IndepOf k (fun z : C.Ω × (Fin (m + 1) → Pt d q) => O z.2) ∨ IndepOf i fun z : C.Ω × (Fin (m + 1) → Pt d q) => O z.2) :
    ∑ a, pairEx C g g' i k O a a = ∑ a, pairEx C g g' i k O a (!a) := by
  refine bool_sum_eq ?_
  rcases hOi with h | h
  · exact Or.inl fun a b b' => pairEx_eq C hr hik hk hg hg' hO h a b b'
  · refine Or.inr fun a a' b => ?_
    rw [pairEx_comm, pairEx_comm C (a := a')]
    exact pairEx_eq C hr (Ne.symm hik) hi hg' hg hO h b a a'

lemma pairKin_eq {l : Fin (m + 1)} (hl : l ≠ k) (a b b' : Bool) :
    kinOne C.μ l (fun z => ((g a (z.2 i).1 * g' b (z.2 k).1 : ℝ) : ℂ) * C.ψ z)
      = kinOne C.μ l fun z => ((g a (z.2 i).1 * g' b' (z.2 k).1 : ℝ) : ℂ) * C.ψ z := by
  have hp : Measurable fun z : C.Ω × (Fin (m + 1) → Pt d q) => (z.2 i).1 :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have h := hk.kinOne_eq hr C.meas hl (u := fun z => (g a (z.2 i).1 : ℂ))
    (Complex.measurable_ofReal.comp ((hg.bl a).continuous.measurable.comp hp))
    (indep_fn hik fun x => (g a x : ℂ))
    (f := g' b) (f' := g' b') (hg'.bl b).continuous.measurable (hg'.zero b) (hg'.bl b').continuous.measurable (hg'.zero b')
    (hg'.mass b b')
  have e : ∀ c, (fun z : C.Ω × (Fin (m + 1) → Pt d q) => ((g a (z.2 i).1 * g' c (z.2 k).1 : ℝ) : ℂ) * C.ψ z)
      = fun z => (g' c (z.2 k).1 : ℂ) * ((g a (z.2 i).1 : ℂ) * C.ψ z) := fun c => by
    ext1 z; push_cast; ring
  rw [e, e]; exact h

include hi in
lemma pairKin_sum : ∑ a, kin C.μ (fun z => ((g a (z.2 i).1 * g' a (z.2 k).1 : ℝ) : ℂ) * C.ψ z)
    = ∑ a, kin C.μ fun z => ((g a (z.2 i).1 * g' (!a) (z.2 k).1 : ℝ) : ℂ) * C.ψ z := by
  unfold kin
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset Bool))]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine bool_sum_eq (X := fun a b => kinOne C.μ l fun z => ((g a (z.2 i).1 * g' b (z.2 k).1 : ℝ) : ℂ) * C.ψ z) ?_
  by_cases hl : l = k
  · refine Or.inr fun a a' b => ?_
    have h := pairKin_eq C hr (Ne.symm hik) hi hg' hg (l := l) (by rw [hl]; exact Ne.symm hik) b a a'
    simp only [mul_comm (g' b _)] at h
    exact h
  · exact Or.inl fun a b b' => pairKin_eq C hr hik hk hg hg' hl a b b'

omit hg hg' in
lemma pair_indep {φ φ' : X d → ℝ≥0∞} {ξ : X d → ℝ≥0∞} (hξ : Measurable ξ) (hφ : Measurable φ) (hφ0 : ∀ x, x ∉ B → φ x = 0)
    (hφ' : Measurable φ') (hφ'0 : ∀ x, x ∉ B → φ' x = 0) (he : massR r φ = massR r φ') :
    C.ex (fun z => ξ (z i).1 * φ (z k).1) = C.ex fun z => ξ (z i).1 * φ' (z k).1 := by
  have hp : Measurable fun z : C.Ω × (Fin (m + 1) → Pt d q) => (z.2 i).1 :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have h := hk.resample_eq hr C.meas (W := fun z => ξ (z.2 i).1) (hξ.comp hp) (indep_fn hik ξ) hφ hφ0 hφ' hφ'0 he
  unfold Comp.ex expect
  simp only [mul_comm (ξ _)]
  exact h

include hi in
lemma pairGrad_sum : ∑ a, expect C.μ C.ψ (fun z => gradSqP (fun x => g a (x i) * g' a (x k)) (pos z))
    = ∑ a, expect C.μ C.ψ fun z => gradSqP (fun x => g a (x i) * g' (!a) (x k)) (pos z) := by
  have hm1 : ∀ a, Measurable fun x => ENNReal.ofReal (g a x ^ 2) := fun a =>
    ((hg.bl a).continuous.measurable.pow_const 2).ennreal_ofReal
  have hm2 : ∀ a, Measurable fun x => ENNReal.ofReal (g' a x ^ 2) := fun a =>
    ((hg'.bl a).continuous.measurable.pow_const 2).ennreal_ofReal
  have hG1 : ∀ a, Measurable (gradSq (g a)) := fun a => measurable_gradSq (hg.bl a).continuous
  have hG2 : ∀ a, Measurable (gradSq (g' a)) := fun a => measurable_gradSq (hg'.bl a).continuous
  have hp : ∀ l, Measurable fun z : Fin (m + 1) → Pt d q => (z l).1 := fun l => measurable_fst.comp (measurable_pi_apply l)
  have e : ∀ a b, expect C.μ C.ψ (fun z => gradSqP (fun x => g a (x i) * g' b (x k)) (pos z))
      = C.ex (fun z => gradSq (g a) (z i).1 * ENNReal.ofReal (g' b (z k).1 ^ 2))
        + C.ex fun z => ENNReal.ofReal (g a (z i).1 ^ 2) * gradSq (g' b) (z k).1 := by
    intro a b
    have hmm : Measurable fun z : Fin (m + 1) → Pt d q => gradSq (g a) (z i).1 * ENNReal.ofReal (g' b (z k).1 ^ 2) :=
      ((hG1 a).comp (hp i)).fun_mul ((hm2 b).comp (hp k))
    refine Eq.trans ?_ (expect_add C.μ C.meas hmm)
    congr 1; ext1 z
    exact gradSqP_pair (g a) (g' b) hik (pos z)
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · refine bool_sum_eq (X := fun a b => C.ex fun z => gradSq (g a) (z i).1 * ENNReal.ofReal (g' b (z k).1 ^ 2)) (Or.inl fun a b b' => ?_)
    have h := pair_indep C hr hik hk (ξ := gradSq (g a)) (φ := fun x => ENNReal.ofReal (g' b x ^ 2))
      (φ' := fun x => ENNReal.ofReal (g' b' x ^ 2)) (hG1 a) (hm2 b) (fun x hx => by rw [hg'.zero b x hx]; simp) (hm2 b')
      (fun x hx => by rw [hg'.zero b' x hx]; simp) (hg'.mass b b')
    exact h
  · refine bool_sum_eq (X := fun a b => C.ex fun z => ENNReal.ofReal (g a (z i).1 ^ 2) * gradSq (g' b) (z k).1) (Or.inr fun a a' b => ?_)
    have h := pair_indep C hr (Ne.symm hik) hi (ξ := gradSq (g' b)) (φ := fun x => ENNReal.ofReal (g a x ^ 2))
      (φ' := fun x => ENNReal.ofReal (g a' x ^ 2)) (hG2 b) (hm1 a) (fun x hx => by rw [hg.zero a x hx]; simp) (hm1 a')
      (fun x hx => by rw [hg.zero a' x hx]; simp) (hg.mass a a')
    have e2 : ∀ c, (fun z : Fin (m + 1) → Pt d q => ENNReal.ofReal (g c (z i).1 ^ 2) * gradSq (g' b) (z k).1)
        = fun z => gradSq (g' b) (z k).1 * ENNReal.ofReal (g c (z i).1 ^ 2) := fun c => by ext1 z; exact mul_comm _ _
    show C.ex (fun z => ENNReal.ofReal (g a (z i).1 ^ 2) * gradSq (g' b) (z k).1)
      = C.ex (fun z => ENNReal.ofReal (g a' (z i).1 ^ 2) * gradSq (g' b) (z k).1)
    rw [e2, e2]; exact h

end pair

lemma famEx_pair (C : Comp d q s (m + 1)) (g g' : Bool → X d → ℝ) (O : (Fin (m + 1) → Pt d q) → ℝ≥0∞) :
    famEx C (pairFam (m := m) g g') O = ∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∑ a, pairEx C g g' p.1.1 p.1.2 O a a := by
  unfold famEx
  rw [Fintype.sum_prod_type]
  rfl

/-- The expectations are additive in the observable. -/
lemma pairEx_finsetSum (C : Comp d q s (m + 1)) {g g' : Bool → X d → ℝ} (hg : ∀ a, Measurable (g a)) (hg' : ∀ a, Measurable (g' a))
    {i k : Fin (m + 1)} {L : Type} [Fintype L] {O : L → (Fin (m + 1) → Pt d q) → ℝ≥0∞} (hO : ∀ l, Measurable (O l)) (a b : Bool) :
    pairEx C g g' i k (fun z => ∑ l, O l z) a b = ∑ l, pairEx C g g' i k (O l) a b := by
  have hp : ∀ l, Measurable fun z : Fin (m + 1) → Pt d q => (z l).1 := fun l => measurable_fst.comp (measurable_pi_apply l)
  have hm : ∀ l, Measurable fun z : Fin (m + 1) → Pt d q => ENNReal.ofReal ((g a (z i).1 * g' b (z k).1) ^ 2) * O l z := fun l =>
    (((((hg a).comp (hp i)).fun_mul ((hg' b).comp (hp k))).pow_const 2).ennreal_ofReal).fun_mul (hO l)
  have h := expect_sum C.μ C.meas hm
  have e : (fun z : Fin (m + 1) → Pt d q => ENNReal.ofReal ((g a (z i).1 * g' b (z k).1) ^ 2) * ∑ l, O l z)
      = fun z => ∑ l, ENNReal.ofReal ((g a (z i).1 * g' b (z k).1) ^ 2) * O l z := by
    ext1 z; exact Finset.mul_sum _ _ _
  unfold pairEx Comp.ex
  rw [e]; exact h

theorem balanced_pair (C : Comp d q s (m + 1)) {r : X d → ℝ} (hr : Measurable r) {B : Set (X d)} {g g' : Bool → X d → ℝ}
    (hP : ∀ i, PS C.μ i r B C.ψ) (hg : TestFam r B g) (hg' : TestFam r B g') :
    Balanced C (pairFam (m := m) g g') (pairFam (m := m) g fun a => g' (!a)) where
  bl := fun a => ((hg.bl a.2).eval a.1.1.1).mul ((hg'.bl a.2).eval a.1.1.2)
  bl' := fun a => ((hg.bl a.2).eval a.1.1.1).mul ((hg'.bl (!a.2)).eval a.1.1.2)
  sym := by
    intro π x
    have key : ∀ G G' : Bool → X d → ℝ, ∑ a : PairIx m, pairFam G G' a (x ∘ π) ^ 2 = ∑ a : PairIx m, pairFam G G' a x ^ 2 := by
      intro G G'
      let e : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2} ≃ {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2} :=
        (Equiv.prodCongr π π).subtypeEquiv fun p => by simp
      refine Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl Bool)) _ _ fun a => rfl
    rw [key, key]
  kin := by
    have e : ∀ G G' : Bool → X d → ℝ, ∑ a : PairIx m, kin C.μ (fun z => (pairFam G G' a (pos z.2) : ℂ) * C.ψ z)
        = ∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∑ a, kin C.μ fun z =>
            ((G a (z.2 p.1.1).1 * G' a (z.2 p.1.2).1 : ℝ) : ℂ) * C.ψ z := fun G G' => Fintype.sum_prod_type _
    rw [e, e]
    exact Finset.sum_congr rfl fun p _ => pairKin_sum C hr p.2 (hP p.1.2) (hP p.1.1) hg hg'
  grad := by
    have e : ∀ G G' : Bool → X d → ℝ, ∑ a : PairIx m, expect C.μ C.ψ (fun z => gradSqP (pairFam G G' a) (pos z))
        = ∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∑ a, expect C.μ C.ψ fun z =>
            gradSqP (fun x => G a (x p.1.1) * G' a (x p.1.2)) (pos z) := fun G G' => Fintype.sum_prod_type _
    rw [e, e]
    exact Finset.sum_congr rfl fun p _ => pairGrad_sum C hr p.2 (hP p.1.2) (hP p.1.1) hg hg'
  mass := by
    rw [famEx_pair, famEx_pair]
    refine Finset.sum_congr rfl fun p _ => pairEx_sum C hr p.2 (hP p.1.2) (hP p.1.1) hg hg' measurable_one (Or.inl ?_)
    intro y x x'
    rfl
  dens := by
    intro S hS
    rw [famEx_pair, famEx_pair]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hSm : Measurable (S.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hS
    have hp : ∀ l, Measurable fun z : Fin (m + 1) → Pt d q => S.indicator (1 : X d → ℝ≥0∞) (z l).1 := fun l =>
      hSm.comp (measurable_fst.comp (measurable_pi_apply l))
    have e : ∀ a b, pairEx C g g' p.1.1 p.1.2 (oneSum (S.indicator 1) Finset.univ) a b
        = ∑ l, pairEx C g g' p.1.1 p.1.2 (fun z => S.indicator (1 : X d → ℝ≥0∞) (z l).1) a b := fun a b =>
      pairEx_finsetSum C (fun a => (hg.bl a).continuous.measurable) (fun a => (hg'.bl a).continuous.measurable)
        (O := fun l z => S.indicator (1 : X d → ℝ≥0∞) (z l).1) hp a b
    show ∑ a, pairEx C g g' p.1.1 p.1.2 (oneSum (S.indicator 1) Finset.univ) a a
      = ∑ a, pairEx C g g' p.1.1 p.1.2 (oneSum (S.indicator 1) Finset.univ) a (!a)
    simp only [e]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset Bool))]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine pairEx_sum C hr p.2 (hP p.1.2) (hP p.1.1) hg hg' (hp l) ?_
    have hind : ∀ j, l ≠ j → IndepOf j fun z : C.Ω × (Fin (m + 1) → Pt d q) => S.indicator (1 : X d → ℝ≥0∞) (z.2 l).1 := fun j hj =>
      indep_fn hj (S.indicator (1 : X d → ℝ≥0∞))
    by_cases hl : l = p.1.2
    · exact Or.inr (hind _ (by rw [hl]; exact Ne.symm p.2))
    · exact Or.inl (hind _ hl)

end GCOT
