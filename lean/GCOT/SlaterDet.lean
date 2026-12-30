import GCOT.Slater

/-!
# The marginals of a Slater determinant
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GCOT

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν] {N : ℕ} {φ : Fin N → Y → ℂ}

/-! ### Antisymmetric functions in the span of the orbitals -/

lemma slater_eq (φ : Fin N → Y → ℂ) (z : Fin N → Y) :
    slater φ z = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k, φ (σ k) (z k) := by
  unfold slater
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

lemma measurable_slater (hφ : ∀ a, Measurable (φ a)) : Measurable (slater φ) := by
  have : slater φ = fun z => ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k, φ (σ k) (z k) := funext (slater_eq φ)
  rw [this]
  exact Finset.measurable_fun_sum _ fun σ _ => (Finset.measurable_fun_prod _ fun k _ => (hφ _).comp (measurable_pi_apply k)).const_mul _

/-- The determinants with other rows. -/
lemma exists_slater_coef (f : Fin N → Fin N) : ∃ e : ℂ, ∀ (φ : Fin N → Y → ℂ) (z : Fin N → Y),
    ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ j, φ (f j) (z (π j)) = e * slater φ z := by
  have h : ∀ (φ : Fin N → Y → ℂ) (z : Fin N → Y), ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ j, φ (f j) (z (π j))
      = Matrix.det (Matrix.of fun k j => φ (f j) (z k)) := fun φ z => by rw [Matrix.det_apply']; rfl
  by_cases hf : Function.Injective f
  · set σ : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
    refine ⟨((Equiv.Perm.sign σ : ℤ) : ℂ), fun φ z => ?_⟩
    rw [h]
    exact Matrix.det_permute' σ (Matrix.of fun k j => φ j (z k))
  · refine ⟨0, fun φ z => ?_⟩
    rw [h, zero_mul]
    simp only [Function.Injective, not_forall] at hf
    obtain ⟨a, b, hab, hne⟩ := hf
    exact Matrix.det_zero_of_column_eq hne fun k => by simp [hab]

lemma measurePreserving_permY (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun z : Fin N → Y => z ∘ π) (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin N => ν) π.symm
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Y) π.symm : (Fin N → Y) → Fin N → Y) = fun z => z ∘ π := by
    ext z k
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin N => Y) (e := π.symm) z (π k)
    simpa using this
  rw [e] at h
  exact h

/-- **An antisymmetric function in the span of `N` orbitals is a multiple of the Slater determinant.** -/
theorem slater_form {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (hφ : ∀ a, Measurable (φ a))
    (hφ2 : ∀ a, ∫⁻ p, ‖φ a p‖ₑ ^ 2 ∂ν = 1) (hφ0 : ∀ a b, a ≠ b → ∫ p, conj (φ a p) * φ b p ∂ν = 0)
    {ψ : Ω × (Fin N → Y) → ℂ} (hψ : Measurable ψ) (hψ2 : ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(cfgM ν μ N) ≠ ∞) (h : AllSpan ν μ φ N ψ)
    (ha : ∀ (π : Equiv.Perm (Fin N)) ω z, ψ (ω, z ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ (ω, z)) :
    ∃ C : Ω → ℂ, Measurable C ∧ ψ =ᵐ[cfgM ν μ N] fun z => C z.1 * slater φ z.2 := by
  obtain ⟨c, hc, h1⟩ := AllSpan.expand ν μ hφ hφ2 hφ0 N hψ hψ2 h
  choose e he using fun f : Fin N → Fin N => exists_slater_coef (Y := Y) f
  refine ⟨fun ω => (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹ * ∑ f, c f ω * e f,
    (Finset.measurable_fun_sum _ fun f _ => (hc f).mul_const _).const_mul _, ?_⟩
  have h2 : ∀ π : Equiv.Perm (Fin N), ∀ᵐ z ∂(cfgM ν μ N), ψ (z.1, z.2 ∘ π) = ∑ f, c f z.1 * ∏ j, φ (f j) (z.2 (π j)) := fun π =>
    ((MeasurePreserving.id μ).prod (measurePreserving_permY ν π)).quasiMeasurePreserving.ae h1
  filter_upwards [ae_all_iff.2 h2] with z hz
  have h3 : (Fintype.card (Equiv.Perm (Fin N)) : ℂ) * ψ z = (∑ f, c f z.1 * e f) * slater φ z.2 := by
    calc _ = ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ (z.1, z.2 ∘ π) := by
          have : ∀ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ (z.1, z.2 ∘ π) = ψ z := fun π => by
            rw [ha, ← mul_assoc]
            rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
          simp_rw [this]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ f, c f z.1 * ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ j, φ (f j) (z.2 (π j)) := by
          simp_rw [hz, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun π _ => by ring
      _ = _ := by
          simp_rw [he]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun f _ => by ring
  rw [mul_assoc, ← h3, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

/-! ### Partial integrals -/

/-- The norm of a sum of products. -/
lemma integral_sum_prod_sq {ι : Type*} [Fintype ι] {m : ℕ} {χ : ι → Fin m → Y → ℂ} (hχ : ∀ s j, MemLp (χ s j) 2 ν) (u : ι → ℂ) :
    Integrable (fun y : Fin m → Y => ‖∑ s, u s * ∏ j, χ s j (y j)‖ ^ 2) (Measure.pi fun _ => ν) ∧
    ((∫ y, ‖∑ s, u s * ∏ j, χ s j (y j)‖ ^ 2 ∂(Measure.pi fun _ : Fin m => ν) : ℝ) : ℂ)
      = ∑ s, ∑ t, conj (u s) * u t * ∏ j, ∫ p, conj (χ s j p) * χ t j p ∂ν := by
  have hI : ∀ s t, Integrable (fun y : Fin m → Y => ∏ j, (conj (χ s j (y j)) * χ t j (y j))) (Measure.pi fun _ => ν) := fun s t =>
    Integrable.fintype_prod (f := fun j p => conj (χ s j p) * χ t j p) fun j => integrable_conj_mul (hχ s j) (hχ t j)
  have e : ∀ y : Fin m → Y, ((‖∑ s, u s * ∏ j, χ s j (y j)‖ ^ 2 : ℝ) : ℂ)
      = ∑ s, ∑ t, conj (u s) * u t * ∏ j, (conj (χ s j (y j)) * χ t j (y j)) := fun y => by
    push_cast
    rw [← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, map_prod, Finset.prod_mul_distrib]; ring
  have hI2 : Integrable (fun y : Fin m → Y => ∑ s, ∑ t, conj (u s) * u t * ∏ j, (conj (χ s j (y j)) * χ t j (y j))) (Measure.pi fun _ => ν) :=
    integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (hI s t).const_mul _
  constructor
  · have := hI2.re
    refine this.congr (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← e y]; exact Complex.ofReal_re _
  · rw [← integral_complex_ofReal]
    simp_rw [e]
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (hI s t).const_mul _]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ fun t _ => (hI s t).const_mul _]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_const_mul]
    congr 1
    exact integral_fintype_prod_eq_prod (μ := fun _ : Fin m => ν) (fun j p => conj (χ s j p) * χ t j p)

section marg

variable (hφ : ∀ a, Measurable (φ a)) (hφ2 : ∀ a, ∫⁻ p, ‖φ a p‖ₑ ^ 2 ∂ν = 1) (hφ0 : ∀ a b, a ≠ b → ∫ p, conj (φ a p) * φ b p ∂ν = 0)
include hφ hφ2 hφ0

lemma prod_delta {m : ℕ} (e : Fin m → Fin N) (σ τ : Equiv.Perm (Fin N)) :
    ∏ j, ∫ p, conj (φ (σ (e j)) p) * φ (τ (e j)) p ∂ν = if ∀ j, σ (e j) = τ (e j) then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun j _ => by rw [h j]; exact integral_conj_self ν hφ hφ2 hφ0 _
  · obtain ⟨j, hj⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hφ0 _ _ hj)

omit hφ hφ2 hφ0 in
lemma sign_mul_conj (σ : Equiv.Perm (Fin N)) (a b : ℂ) :
    conj (((Equiv.Perm.sign σ : ℤ) : ℂ) * a) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * b) = conj a * b := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

omit hφ hφ2 hφ0 in
/-- Integration over all the variables but one. -/
lemma slater_marg_one {m : ℕ} {φ : Fin (m + 1) → Y → ℂ} (hφ : ∀ a, Measurable (φ a)) (hφ2 : ∀ a, ∫⁻ p, ‖φ a p‖ₑ ^ 2 ∂ν = 1)
    (hφ0 : ∀ a b, a ≠ b → ∫ p, conj (φ a p) * φ b p ∂ν = 0) (i : Fin (m + 1)) (a : Y) :
    Integrable (fun y : Fin m → Y => ‖slater φ (i.insertNth (α := fun _ => Y) a y)‖ ^ 2) (Measure.pi fun _ => ν) ∧
    ∫ y : Fin m → Y, ‖slater φ (i.insertNth (α := fun _ => Y) a y)‖ ^ 2 ∂(Measure.pi fun _ => ν)
      = ∑ σ : Equiv.Perm (Fin (m + 1)), ‖φ (σ i) a‖ ^ 2 := by
  have e1 : ∀ y : Fin m → Y, slater φ (i.insertNth (α := fun _ => Y) a y) = ∑ σ : Equiv.Perm (Fin (m + 1)),
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * φ (σ i) a) * ∏ j, φ (σ (i.succAbove j)) (y j) := fun y => by
    rw [slater_eq]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring
  have hL : ∀ a, MemLp (φ a) 2 ν := fun a => Flow.memLp_two (hφ a) (phi_ne_top ν hφ hφ2 hφ0 a)
  have h := integral_sum_prod_sq ν (χ := fun (σ : Equiv.Perm (Fin (m + 1))) j => φ (σ (i.succAbove j))) (fun σ j => hL _)
    fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ) * φ (σ i) a
  simp_rw [← e1] at h
  refine ⟨h.1, Complex.ofReal_injective (h.2.trans ?_)⟩
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single σ]
  · rw [prod_delta ν hφ hφ2 hφ0 i.succAbove σ σ, ite_eq_left fun j => rfl, mul_one, sign_mul_conj, Complex.conj_mul']
  · intro τ _ hτ
    rw [prod_delta ν hφ hφ2 hφ0 i.succAbove σ τ, ite_eq_right fun h => hτ ?_, mul_zero]
    have h1 : ∀ x, x ≠ i → σ x = τ x := fun x hx => by obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx; exact h j
    ext1 x
    by_cases hx : x = i
    · subst hx
      by_contra hne
      obtain ⟨z, hz⟩ := σ.surjective (τ x)
      have hzx : z ≠ x := fun h => hne (by rw [← hz, h])
      exact hzx (τ.injective (by rw [← h1 z hzx, hz]))
    · exact (h1 x hx).symm
  · simp

omit hφ hφ2 hφ0 in
/-- Permutations which agree outside of two points. -/
lemma perm_two {i j : Fin N} (hij : i ≠ j) {σ τ : Equiv.Perm (Fin N)} (h : ∀ x, x ≠ i → x ≠ j → σ x = τ x) : τ = σ ∨ τ = σ * Equiv.swap i j := by
  have h1 : ∀ x, τ x = σ i ∨ τ x = σ j ∨ τ x = σ x := fun x => by
    by_cases a1 : x = i
    · by_contra hc
      rw [not_or, not_or] at hc
      obtain ⟨z, hz⟩ := σ.surjective (τ x)
      have z1 : z ≠ i := fun h => hc.1 (by rw [← hz, h])
      have z2 : z ≠ j := fun h => hc.2.1 (by rw [← hz, h])
      exact z1 ((τ.injective (by rw [← h z z1 z2, hz])).trans a1)
    by_cases a2 : x = j
    · by_contra hc
      rw [not_or, not_or] at hc
      obtain ⟨z, hz⟩ := σ.surjective (τ x)
      have z1 : z ≠ i := fun h => hc.1 (by rw [← hz, h])
      have z2 : z ≠ j := fun h => hc.2.1 (by rw [← hz, h])
      exact z2 ((τ.injective (by rw [← h z z1 z2, hz])).trans a2)
    · exact Or.inr (Or.inr (h x a1 a2).symm)
  have hi : τ i = σ i ∨ τ i = σ j := by rcases h1 i with h | h | h <;> simp [h]
  have hj : τ j = σ i ∨ τ j = σ j := by rcases h1 j with h | h | h <;> simp [h]
  rcases hi with hi | hi
  · have hj' : τ j = σ j := hj.resolve_left fun h => hij (τ.injective (hi.trans h.symm))
    left; ext1 x
    by_cases a1 : x = i
    · rw [a1, hi]
    by_cases a2 : x = j
    · rw [a2, hj']
    exact (h x a1 a2).symm
  · have hj' : τ j = σ i := hj.resolve_right fun h => hij (τ.injective (hi.trans h.symm))
    right; ext1 x
    rw [Equiv.Perm.mul_apply]
    by_cases a1 : x = i
    · rw [a1, hi, Equiv.swap_apply_left]
    by_cases a2 : x = j
    · rw [a2, hj', Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne a1 a2]
    exact (h x a1 a2).symm

/-- The kernel of the pair density. -/
noncomputable def pairG (φ : Fin N → Y → ℂ) (a b : Y) (p r : Fin N) : ℝ :=
  ‖φ p a‖ ^ 2 * ‖φ r b‖ ^ 2 - (conj (φ p a * φ r b) * (φ r a * φ p b)).re

omit hφ hφ2 hφ0 in
/-- Integration over all the variables but two. -/
lemma slater_marg_two {m : ℕ} {φ : Fin (m + 2) → Y → ℂ} (hφ : ∀ a, Measurable (φ a)) (hφ2 : ∀ a, ∫⁻ p, ‖φ a p‖ₑ ^ 2 ∂ν = 1)
    (hφ0 : ∀ a b, a ≠ b → ∫ p, conj (φ a p) * φ b p ∂ν = 0) (i : Fin (m + 2)) (k : Fin (m + 1)) (a b : Y) :
    Integrable (fun y : Fin m → Y => ‖slater φ (i.insertNth (α := fun _ => Y) a (k.insertNth (α := fun _ => Y) b y))‖ ^ 2) (Measure.pi fun _ => ν) ∧
    ∫ y : Fin m → Y, ‖slater φ (i.insertNth (α := fun _ => Y) a (k.insertNth (α := fun _ => Y) b y))‖ ^ 2 ∂(Measure.pi fun _ => ν)
      = ∑ σ : Equiv.Perm (Fin (m + 2)), pairG φ a b (σ i) (σ (i.succAbove k)) := by
  have hne : i ≠ i.succAbove k := (Fin.succAbove_ne i k).symm
  have e1 : ∀ y : Fin m → Y, slater φ (i.insertNth (α := fun _ => Y) a (k.insertNth (α := fun _ => Y) b y)) = ∑ σ : Equiv.Perm (Fin (m + 2)),
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (φ (σ i) a * φ (σ (i.succAbove k)) b)) * ∏ j, φ (σ (i.succAbove (k.succAbove j))) (y j) := fun y => by
    rw [slater_eq]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ k]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring
  have hL : ∀ a, MemLp (φ a) 2 ν := fun a => Flow.memLp_two (hφ a) (phi_ne_top ν hφ hφ2 hφ0 a)
  have h := integral_sum_prod_sq ν (χ := fun (σ : Equiv.Perm (Fin (m + 2))) j => φ (σ (i.succAbove (k.succAbove j)))) (fun σ j => hL _)
    fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ) * (φ (σ i) a * φ (σ (i.succAbove k)) b)
  simp_rw [← e1] at h
  refine ⟨h.1, ?_⟩
  have h2 := congrArg Complex.re h.2
  rw [Complex.ofReal_re] at h2
  rw [h2, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  set σ' := σ * Equiv.swap i (i.succAbove k) with hσ'
  have hσσ : σ ≠ σ' := fun h => by
    have := congrArg (fun π : Equiv.Perm (Fin (m + 2)) => π i) h
    simp only [hσ', Equiv.Perm.mul_apply, Equiv.swap_apply_left] at this
    exact hne (σ.injective this)
  have hag : ∀ j, σ (i.succAbove (k.succAbove j)) = σ' (i.succAbove (k.succAbove j)) := fun j => by
    rw [hσ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _)]
    exact fun h => Fin.succAbove_ne k j (Fin.succAbove_right_injective h)
  rw [Finset.sum_eq_add σ σ' hσσ]
  · rw [prod_delta ν hφ hφ2 hφ0 (fun j => i.succAbove (k.succAbove j)) σ σ, prod_delta ν hφ hφ2 hφ0 (fun j => i.succAbove (k.succAbove j)) σ σ',
      ite_eq_left fun j => rfl, ite_eq_left hag, mul_one, mul_one, sign_mul_conj]
    have e3 : ((Equiv.Perm.sign σ' : ℤ) : ℂ) = - ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      rw [hσ', Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]; push_cast; ring
    have e4 : σ' i = σ (i.succAbove k) := by rw [hσ', Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have e5 : σ' (i.succAbove k) = σ i := by rw [hσ', Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    rw [e3, e4, e5, neg_mul, mul_neg, sign_mul_conj, Complex.conj_mul', norm_mul]
    unfold pairG
    rw [Complex.add_re, Complex.neg_re, ← sub_eq_add_neg]
    congr 1
    rw [← Complex.ofReal_pow, Complex.ofReal_re, mul_pow]
  · intro τ _ hτ
    rw [prod_delta ν hφ hφ2 hφ0 (fun j => i.succAbove (k.succAbove j)) σ τ, ite_eq_right fun h => ?_, mul_zero]
    have h1 : ∀ x, x ≠ i → x ≠ i.succAbove k → σ x = τ x := fun x hx hx' => by
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hx
      have hl : l ≠ k := fun h => hx' (by rw [h])
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hl
      exact h j
    rcases perm_two hne h1 with h | h
    · exact hτ.1 h
    · exact hτ.2 h
  · simp
  · simp

end marg

end GCOT
