import GCOT.Orb

/-!
# Slater determinants

A function which belongs to the span of `φ_1, ..., φ_N` in every variable is a combination of the products of these functions. If it is
antisymmetric and has `N` variables, it is a multiple of the Slater determinant.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GCOT

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
  {K : Type*} [Fintype K]

/-- The function `ψ` belongs to the span of the functions `φ_a` in the variable `i`. -/
def InSpan (φ : K → Y → ℂ) {m : ℕ} (i : Fin (m + 1)) (ψ : Ω × (Fin (m + 1) → Y) → ℂ) : Prop :=
  ∃ h : K → Ω × (Fin m → Y) → ℂ, (∀ a, Measurable (h a)) ∧ (∀ a, ∫⁻ y, ‖h a y‖ₑ ^ 2 ∂(cfgM ν μ m) ≠ ∞) ∧
    ψ =ᵐ[cfgM ν μ (m + 1)] fun z => ∑ a, lft (φ a) i (h a) z

/-- The same in all the variables. -/
def AllSpan (φ : K → Y → ℂ) : (n : ℕ) → (Ω × (Fin n → Y) → ℂ) → Prop
  | 0, _ => True
  | _ + 1, ψ => ∀ i, InSpan ν μ φ i ψ

variable {φ : K → Y → ℂ} (hφ : ∀ a, Measurable (φ a)) (hφ2 : ∀ a, ∫⁻ p, ‖φ a p‖ₑ ^ 2 ∂ν = 1)
  (hφ0 : ∀ a b, a ≠ b → ∫ p, conj (φ a p) * φ b p ∂ν = 0)

/-- Annihilation of a sum. -/
lemma ann_sum {χ : Y → ℂ} (hχ : Measurable χ) (hχ2 : ∫⁻ p, ‖χ p‖ₑ ^ 2 ∂ν ≠ ∞) {m : ℕ} (i : Fin (m + 1)) {F : K → Ω × (Fin (m + 1) → Y) → ℂ}
    (hF : ∀ a, Measurable (F a)) (hF2 : ∀ a, ∫⁻ z, ‖F a z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) ≠ ∞) :
    ann ν χ i (fun z => ∑ a, F a z) =ᵐ[cfgM ν μ m] fun y => ∑ a, ann ν χ i (F a) y := by
  have h1 : ∀ a, ∀ᵐ y ∂(cfgM ν μ m), ∫⁻ p, ‖F a (insO i (y, p))‖ₑ ^ 2 ∂ν ≠ ∞ := fun a => by
    have hm := (hF a).eNorm.pow_const 2
    have hm' : Measurable fun y : Ω × (Fin m → Y) => ∫⁻ p, ‖F a (insO i (y, p))‖ₑ ^ 2 ∂ν := (hm.comp (measurable_insO i)).lintegral_prod_right'
    have := ae_lt_top hm' (by rw [lintegral_insO ν μ i hm]; exact hF2 a)
    filter_upwards [this] with y hy using hy.ne
  filter_upwards [ae_all_iff.2 h1] with y hy
  unfold ann
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun a _ => ?_]
  have hm2 : Measurable fun p => F a (insO i (y, p)) := (hF a).comp ((measurable_insO i).comp measurable_prodMk_left)
  exact integrable_conj_mul (Flow.memLp_two hχ hχ2) (Flow.memLp_two hm2 (hy a))

/-- The determinant of the matrix `φ_j(z_k)`. -/
noncomputable def slater {N : ℕ} (φ : Fin N → Y → ℂ) (z : Fin N → Y) : ℂ := Matrix.det (Matrix.of fun k j => φ j (z k))

include hφ hφ2 hφ0

lemma lft_ne_top (a : K) {m : ℕ} (i : Fin (m + 1)) {g : Ω × (Fin m → Y) → ℂ} (hg : Measurable g) (hg2 : ∫⁻ y, ‖g y‖ₑ ^ 2 ∂(cfgM ν μ m) ≠ ∞) :
    ∫⁻ z, ‖lft (φ a) i g z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) ≠ ∞ := by
  rw [lintegral_lft ν μ (hφ a) i hg, hφ2, one_mul]; exact hg2

lemma phi_ne_top (a : K) : ∫⁻ p, ‖φ a p‖ₑ ^ 2 ∂ν ≠ ∞ := by rw [hφ2]; exact ENNReal.one_ne_top

lemma integral_conj_self (a : K) : ∫ p, conj (φ a p) * φ a p ∂ν = 1 := by
  have e1 : ∀ p, conj (φ a p) * φ a p = ((‖φ a p‖ ^ 2 : ℝ) : ℂ) := fun p => by rw [Complex.conj_mul']; push_cast; rfl
  simp_rw [e1]
  rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _) ((hφ a).norm.pow_const 2).aestronglyMeasurable]
  have : ∫⁻ p, ENNReal.ofReal (‖φ a p‖ ^ 2) ∂ν = 1 := by
    rw [← hφ2 a]
    refine lintegral_congr fun p => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [this, ENNReal.toReal_one]; rfl

/-- The coefficients are the annihilated functions. -/
lemma InSpan.ann_eq {m : ℕ} {i : Fin (m + 1)} {ψ : Ω × (Fin (m + 1) → Y) → ℂ} (h : InSpan ν μ φ i ψ) :
    ψ =ᵐ[cfgM ν μ (m + 1)] fun z => ∑ a, lft (φ a) i (ann ν (φ a) i ψ) z := by
  classical
  obtain ⟨g, g1, g2, g3⟩ := h
  have h1 : ∀ a, ann ν (φ a) i ψ =ᵐ[cfgM ν μ m] g a := fun a => by
    have e1 := ann_congr ν μ (φ := φ a) i g3
    have e2 := ann_sum ν μ (hφ a) (phi_ne_top ν hφ hφ2 hφ0 a) i (fun b => measurable_lft (hφ b) i (g1 b))
      fun b => lft_ne_top ν μ hφ hφ2 hφ0 b i (g1 b) (g2 b)
    filter_upwards [e1, e2] with y h1 h2
    rw [h1, h2, Finset.sum_eq_single a]
    · rw [ann_lft_self, integral_conj_self ν hφ hφ2 hφ0, one_mul]
    · intro b _ hb
      rw [ann_lft_self, hφ0 a b hb.symm, zero_mul]
    · simp
  have h2 : ∀ a, lft (φ a) i (ann ν (φ a) i ψ) =ᵐ[cfgM ν μ (m + 1)] lft (φ a) i (g a) := fun a => lft_congr ν μ i (h1 a)
  filter_upwards [g3, ae_all_iff.2 h2] with z a1 a2
  rw [a1]
  exact Finset.sum_congr rfl fun a _ => (a2 a).symm

/-- The annihilated functions inherit the property. -/
lemma AllSpan.ann {m : ℕ} {ψ : Ω × (Fin (m + 1) → Y) → ℂ} (hψ : Measurable ψ) (hψ2 : ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(cfgM ν μ (m + 1)) ≠ ∞)
    (h : AllSpan ν μ φ (m + 1) ψ) (a : K) : AllSpan ν μ φ m (GCOT.ann ν (φ a) 0 ψ) := by
  cases m with
  | zero => exact trivial
  | succ m =>
    intro k
    have h1 := (h ((0 : Fin (m + 2)).succAbove k)).ann_eq ν μ hφ hφ2 hφ0
    have hg := fun b => measurable_ann ν (hφ b) ((0 : Fin (m + 2)).succAbove k) hψ
    have hg2 := fun b => ann_ne_top ν μ (hφ b) (hφ2 b) ((0 : Fin (m + 2)).succAbove k) hψ hψ2
    refine ⟨fun b => GCOT.ann ν (φ a) (k.predAbove 0) (GCOT.ann ν (φ b) ((0 : Fin (m + 2)).succAbove k) ψ), fun b => measurable_ann ν (hφ a) _ (hg b),
      fun b => ann_ne_top ν μ (hφ a) (hφ2 a) _ (hg b) (hg2 b), ?_⟩
    have e1 := ann_congr ν μ (φ := φ a) 0 h1
    have e2 := ann_sum ν μ (hφ a) (phi_ne_top ν hφ hφ2 hφ0 a) 0 (fun b => measurable_lft (hφ b) ((0 : Fin (m + 2)).succAbove k) (hg b))
      fun b => lft_ne_top ν μ hφ hφ2 hφ0 b _ (hg b) (hg2 b)
    filter_upwards [e1, e2] with y a1 a2
    rw [a1, a2]
    exact Finset.sum_congr rfl fun b _ => ann_lft_ne ν 0 k _ y

/-- **Expansion in products of orbitals.** -/
theorem AllSpan.expand : ∀ (n : ℕ) {ψ : Ω × (Fin n → Y) → ℂ}, Measurable ψ → ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(cfgM ν μ n) ≠ ∞ → AllSpan ν μ φ n ψ →
    ∃ c : (Fin n → K) → Ω → ℂ, (∀ f, Measurable (c f)) ∧ ψ =ᵐ[cfgM ν μ n] fun z => ∑ f, c f z.1 * ∏ j, φ (f j) (z.2 j)
  | 0, ψ, hψ, _, _ => by
    refine ⟨fun _ ω => ψ (ω, Fin.elim0), fun _ => hψ.comp measurable_prodMk_right, ae_of_all _ fun z => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_pi, one_smul]
    congr 1
    exact Prod.ext rfl (Subsingleton.elim _ _)
  | m + 1, ψ, hψ, hψ2, h => by
    have hg := fun a => measurable_ann ν (hφ a) 0 hψ
    have hg2 := fun a => ann_ne_top ν μ (hφ a) (hφ2 a) 0 hψ hψ2
    choose c c1 c2 using fun a => AllSpan.expand m (hg a) (hg2 a) (AllSpan.ann ν μ hφ hφ2 hφ0 hψ hψ2 h a)
    refine ⟨fun f => c (f 0) (Fin.tail f), fun f => c1 _ _, ?_⟩
    have h1 := (h 0).ann_eq ν μ hφ hφ2 hφ0
    have h2 := fun a => lft_congr ν μ (φ := φ a) 0 (c2 a)
    filter_upwards [h1, ae_all_iff.2 h2] with z a1 a2
    rw [a1]
    simp_rw [a2]
    unfold lft remO
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => K).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons, Fin.prod_univ_succ, Fin.cons_succ, Fin.zero_succAbove]
    ring

end GCOT
