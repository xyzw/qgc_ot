import GCOT.FerSlater

/-!
# The state given by a Slater determinant

Its density, its kinetic energy and an upper bound on its interaction energy.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GCOT

section col

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν] {m : ℕ}

/-- The determinant with other functions in the variable `i`. -/
noncomputable def slaterR (φ g : Fin (m + 1) → Y → ℂ) (i : Fin (m + 1)) (z : Fin (m + 1) → Y) : ℂ :=
  ∑ σ : Equiv.Perm (Fin (m + 1)), (((Equiv.Perm.sign σ : ℤ) : ℂ) * g (σ i) (z i)) * ∏ j, φ (σ (i.succAbove j)) (z (i.succAbove j))

lemma slater_eq_slaterR (φ : Fin (m + 1) → Y → ℂ) (i : Fin (m + 1)) (z : Fin (m + 1) → Y) : slater φ z = slaterR φ φ i z := by
  rw [slater_eq]
  unfold slaterR
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_succAbove _ i]; ring

lemma measurable_slaterR {φ g : Fin (m + 1) → Y → ℂ} (hφ : ∀ a, Measurable (φ a)) (hg : ∀ a, Measurable (g a)) (i : Fin (m + 1)) : Measurable (slaterR φ g i) := by
  unfold slaterR
  exact Finset.measurable_fun_sum _ fun σ _ => (((hg _).comp (measurable_pi_apply i)).const_mul _).mul
    (Finset.measurable_fun_prod _ fun k _ => (hφ _).comp (measurable_pi_apply _))

/-- Integration over all the variables but one. -/
lemma slaterR_marg {φ : Fin (m + 1) → Y → ℂ} (hφ : ∀ a, Measurable (φ a)) (hφ2 : ∀ a, ∫⁻ p, ‖φ a p‖ₑ ^ 2 ∂ν = 1)
    (hφ0 : ∀ a b, a ≠ b → ∫ p, conj (φ a p) * φ b p ∂ν = 0) (i : Fin (m + 1)) (u : Fin (m + 1) → ℂ) :
    Integrable (fun y : Fin m → Y => ‖∑ σ : Equiv.Perm (Fin (m + 1)), (((Equiv.Perm.sign σ : ℤ) : ℂ) * u (σ i)) * ∏ j, φ (σ (i.succAbove j)) (y j)‖ ^ 2)
      (Measure.pi fun _ => ν) ∧
    ∫ y : Fin m → Y, ‖∑ σ : Equiv.Perm (Fin (m + 1)), (((Equiv.Perm.sign σ : ℤ) : ℂ) * u (σ i)) * ∏ j, φ (σ (i.succAbove j)) (y j)‖ ^ 2 ∂(Measure.pi fun _ => ν)
      = ∑ σ : Equiv.Perm (Fin (m + 1)), ‖u (σ i)‖ ^ 2 := by
  have hL : ∀ a, MemLp (φ a) 2 ν := fun a => Flow.memLp_two (hφ a) (phi_ne_top ν hφ hφ2 hφ0 a)
  have h := integral_sum_prod_sq ν (χ := fun (σ : Equiv.Perm (Fin (m + 1))) j => φ (σ (i.succAbove j))) (fun σ j => hL _)
    fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ) * u (σ i)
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

/-- The number of permutations with a given value at one point. -/
lemma sum_perm_apply (i : Fin (m + 1)) (f : Fin (m + 1) → ℝ) : ∑ σ : Equiv.Perm (Fin (m + 1)), f (σ i) = m.factorial * ∑ a, f a := by
  have h1 : ∀ j, ∑ σ : Equiv.Perm (Fin (m + 1)), f (σ j) = ∑ σ : Equiv.Perm (Fin (m + 1)), f (σ i) := fun j => by
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) fun σ : Equiv.Perm (Fin (m + 1)) => f (σ j)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Equiv.Perm.mul_apply]
  have h2 : ∑ j, ∑ σ : Equiv.Perm (Fin (m + 1)), f (σ j) = (m + 1).factorial * ∑ a, f a := by
    rw [Finset.sum_comm]
    simp_rw [fun σ : Equiv.Perm (Fin (m + 1)) => Equiv.sum_comp σ f]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [h1] at h2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ] at h2
  push_cast at h2
  have h3 : ((m : ℝ) + 1) ≠ 0 := by positivity
  refine mul_left_cancel₀ h3 ?_
  linarith

/-- The norm of these functions. -/
lemma slaterR_norm {φ g : Fin (m + 1) → Y → ℂ} (hφ : ∀ a, Measurable (φ a)) (hφ2 : ∀ a, ∫⁻ p, ‖φ a p‖ₑ ^ 2 ∂ν = 1)
    (hφ0 : ∀ a b, a ≠ b → ∫ p, conj (φ a p) * φ b p ∂ν = 0) (hg : ∀ a, Measurable (g a)) (i : Fin (m + 1)) :
    ∫⁻ z, ‖slaterR φ g i z‖ₑ ^ 2 ∂(Measure.pi fun _ => ν) = m.factorial * ∑ a, ∫⁻ p, ‖g a p‖ₑ ^ 2 ∂ν := by
  rw [lintegral_insN ν i ((measurable_slaterR hφ hg i).eNorm.pow_const 2), ← lintegral_finsetSum _ fun a _ => (hg a).eNorm.pow_const 2,
    ← lintegral_const_mul _ (Finset.measurable_fun_sum _ fun a _ => (hg a).eNorm.pow_const 2)]
  refine lintegral_congr fun p => ?_
  have h := slaterR_marg ν hφ hφ2 hφ0 i fun a => g a p
  unfold slaterR
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  simp_rw [enorm_sq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun _ => sq_nonneg _), h.2, sum_perm_apply i fun a => ‖g a p‖ ^ 2,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun a _ => sq_nonneg _]

end col

variable {d q N : ℕ}

lemma lintegral_unit_conf' (n : ℕ) {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z.2 ∂((Measure.dirac ()).prod (confMeas d q (Fin n))) = ∫⁻ z, F z ∂(confMeas d q (Fin n)) :=
  (measurePreserving_snd (μ := Measure.dirac ())).lintegral_comp hF

/-- The kinetic energy of an orbital. -/
noncomputable def ptE (φ : Pt d q → ℂ) : ℝ≥0∞ := ∑ c, (ptFlow d q (coord c)).energy φ

/-- The kinetic energy of the normalized Slater determinant. -/
lemma kinOne_slaterN {m : ℕ} {φ : Fin (m + 1) → Pt d q → ℂ} (hφ : Orth φ) (i : Fin (m + 1)) :
    kinOne (Measure.dirac ()) i (fun z : Unit × (Fin (m + 1) → Pt d q) => slaterN φ z.2) ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ a, ptE (φ a) := by
  unfold kinOne ptE
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  refine iSup_le fun k => ?_
  unfold Flow.quot Flow.incr
  set v := step k • (coord c : X d) with hv
  set g : Fin (m + 1) → Pt d q → ℂ := fun a p => φ a (Pt.shift v p) - φ a p with hg
  have hgm : ∀ a, Measurable (g a) := fun a => ((hφ.meas a).comp (Pt.measurePreserving_shift v).measurable).sub (hφ.meas a)
  have e1 : ∀ z : Fin (m + 1) → Pt d q, slaterN φ (moveOne i v z) - slaterN φ z = ((Real.sqrt ((m + 1).factorial : ℝ))⁻¹ : ℝ) * slaterR φ g i z := fun z => by
    unfold slaterN
    rw [← mul_sub, slater_eq_slaterR φ i, slater_eq_slaterR φ i]
    congr 1
    unfold slaterR
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have e2 : ∀ j, moveOne i v z (i.succAbove j) = z (i.succAbove j) := fun j => moveOne_of_ne (Fin.succAbove_ne i j) v z
    simp_rw [e2]
    rw [moveOne_same, hg]; ring
  have h0 : (0 : ℝ) < (m + 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hR := measurable_slaterR hφ.meas hgm i
  have e3 : ∫⁻ z : Unit × (Fin (m + 1) → Pt d q), ‖slaterN φ (moveOne i v z.2) - slaterN φ z.2‖ₑ ^ 2 ∂((Measure.dirac ()).prod (confMeas d q (Fin (m + 1))))
      = ((m + 1).factorial : ℝ≥0∞)⁻¹ * (m.factorial * ∑ a, ∫⁻ p, ‖g a p‖ₑ ^ 2 ∂(ptMeas d q)) := by
    simp_rw [e1]
    rw [lintegral_unit_conf' (m + 1) (F := fun z => ‖(((Real.sqrt ((m + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) * slaterR φ g i z‖ₑ ^ 2) ((hR.const_mul _).eNorm.pow_const 2)]
    simp_rw [eNorm_mul, mul_pow]
    rw [lintegral_const_mul _ (hR.eNorm.pow_const 2)]
    congr 1
    · rw [enorm_ofReal', Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity), inv_pow,
        Real.sq_sqrt h0.le, ENNReal.ofReal_inv_of_pos h0, ENNReal.ofReal_natCast]
    · exact slaterR_norm (ptMeas d q) hφ.meas hφ.unit hφ.orth hgm i
  refine (le_of_eq (congrArg (4 ^ k * ·) e3)).trans ?_
  have e4 : ((m + 1).factorial : ℝ≥0∞)⁻¹ * m.factorial = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr (Nat.cast_ne_zero.2 m.factorial_ne_zero)), mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 m.factorial_ne_zero) (ENNReal.natCast_ne_top _), mul_one]
  rw [← mul_assoc _ (m.factorial : ℝ≥0∞), e4, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_right (Finset.sum_le_sum fun a _ => ?_) _
  exact (ptFlow d q (coord c)).quot_le_energy (φ a) k

/-- The component given by the Slater determinant of orthonormal orbitals. -/
noncomputable def slaterC {φ : Fin N → Pt d q → ℂ} (hφ : Orth φ) : Comp d q .fermion N where
  Ω := Unit
  mΩ := inferInstance
  μ := Measure.dirac ()
  sf := inferInstance
  ψ := fun z => slaterN φ z.2
  meas := (measurable_slaterN hφ).comp measurable_snd
  symm := fun π ω z => by
    show slaterN φ (z ∘ π) = _
    unfold slaterN slater
    have : (Matrix.of fun k j => φ j ((z ∘ π) k)) = (Matrix.of fun k j => φ j (z k)).submatrix π id := rfl
    rw [this, Matrix.det_permute]
    simp only [Stat.sgn]
    push_cast
    ring
  fin := by
    unfold mass
    rw [lintegral_unit_conf' N (F := fun z => ‖slaterN φ z‖ₑ ^ 2) ((measurable_slaterN hφ).eNorm.pow_const 2), slaterN_norm hφ]
    exact ENNReal.one_ne_top

variable {φ : Fin N → Pt d q → ℂ} (hφ : Orth φ)

lemma slaterC_trace : (slaterC hφ).trace = 1 := by
  refine Eq.trans ?_ (slaterN_norm hφ)
  exact lintegral_unit_conf' N (F := fun z => ‖slaterN φ z‖ₑ ^ 2) ((measurable_slaterN hφ).eNorm.pow_const 2)

lemma slaterC_ex {F : (Fin N → Pt d q) → ℝ≥0∞} (hF : Measurable F) : (slaterC hφ).ex F = ∫⁻ z, F z * ‖slaterN φ z‖ₑ ^ 2 ∂(confMeas d q (Fin N)) :=
  lintegral_unit_conf' N (F := fun z => F z * ‖slaterN φ z‖ₑ ^ 2) (hF.mul ((measurable_slaterN hφ).eNorm.pow_const 2))

lemma slaterC_dens {f : X d → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂(slaterC hφ).dens = ∫⁻ a, f a.1 * den φ a ∂(ptMeas d q) := by
  rw [Comp.lintegral_dens _ hf, slaterC_ex hφ (measurable_oneSum hf _), slaterN_one hφ hf]

lemma slaterC_kinetic : (slaterC hφ).kinetic ≤ ∑ a, ptE (φ a) := by
  cases N with
  | zero => exact le_of_eq (by unfold Comp.kinetic kin; simp)
  | succ m =>
    have h : (slaterC hφ).kinetic ≤ ∑ _i : Fin (m + 1), ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ a, ptE (φ a) := by
      unfold Comp.kinetic kin
      exact Finset.sum_le_sum fun i _ => kinOne_slaterN hφ i
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)) (ENNReal.natCast_ne_top _), one_mul]

/-- The interaction energy of two orbitals, without the exchange. -/
noncomputable def pairE (w : X d → ℝ≥0∞) (φ χ : Pt d q → ℂ) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ b, w (a.1 - b.1) * (‖φ a‖ₑ ^ 2 * ‖χ b‖ₑ ^ 2) ∂(ptMeas d q) ∂(ptMeas d q)

/-- The pair density without the exchange. -/
lemma den_mul_den_le (φ : Fin N → Pt d q → ℂ) (a b : Pt d q) :
    den φ a * den φ b ≤ ‖gam φ a b‖ₑ ^ 2 + 2 * ∑ p, ∑ r ∈ Finset.univ.erase p, ‖φ p a‖ₑ ^ 2 * ‖φ r b‖ₑ ^ 2 := by
  set x : Fin N → Fin N → ℝ := fun p r => ‖φ p a‖ ^ 2 * ‖φ r b‖ ^ 2 with hx
  have h1 : ∀ p r, pairG φ a b p r ≤ x p r + (x p r + x r p) / 2 := fun p r => by
    unfold pairG
    have h2 : |(conj (φ p a * φ r b) * (φ r a * φ p b)).re| ≤ (x p r + x r p) / 2 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj, norm_mul, norm_mul, hx]
      nlinarith [sq_nonneg (‖φ p a‖ * ‖φ r b‖ - ‖φ r a‖ * ‖φ p b‖)]
    have h3 := neg_abs_le (conj (φ p a * φ r b) * (φ r a * φ p b)).re
    have h4 : x p r = ‖φ p a‖ ^ 2 * ‖φ r b‖ ^ 2 := rfl
    linarith
  have h5 : ∑ p, ∑ r, pairG φ a b p r ≤ 2 * ∑ p, ∑ r ∈ Finset.univ.erase p, x p r := by
    have e1 : ∀ p, ∑ r, pairG φ a b p r = ∑ r ∈ Finset.univ.erase p, pairG φ a b p r := fun p => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), pairG_self, zero_add]
    have e2 : ∑ p, ∑ r ∈ Finset.univ.erase p, x r p = ∑ p, ∑ r ∈ Finset.univ.erase p, x p r := by
      refine Finset.sum_comm' fun p r => ?_
      simp [eq_comm]
    simp_rw [e1]
    calc ∑ p, ∑ r ∈ Finset.univ.erase p, pairG φ a b p r ≤ ∑ p, ∑ r ∈ Finset.univ.erase p, (x p r + (x p r + x r p) / 2) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ => h1 p r
      _ = ∑ p, ∑ r ∈ Finset.univ.erase p, x p r + (∑ p, ∑ r ∈ Finset.univ.erase p, x p r + ∑ p, ∑ r ∈ Finset.univ.erase p, x r p) / 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
      _ = _ := by rw [e2]; ring
  rw [sum_pairG] at h5
  have hx0 : ∀ p r, 0 ≤ x p r := fun p r => by positivity
  have e3 : ∑ p, ∑ r ∈ Finset.univ.erase p, ‖φ p a‖ₑ ^ 2 * ‖φ r b‖ₑ ^ 2 = ENNReal.ofReal (∑ p, ∑ r ∈ Finset.univ.erase p, x p r) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ => Finset.sum_nonneg fun r _ => hx0 p r]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun r _ => hx0 p r]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [enorm_sq_ofReal, enorm_sq_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have e4 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have h6 : 0 ≤ ∑ p, ∑ r ∈ Finset.univ.erase p, x p r := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => hx0 p r
  rw [e3, den_eq, den_eq, enorm_sq_ofReal, e4, ← ENNReal.ofReal_mul (p := 2) (by norm_num), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun p _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma slaterC_cost {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hfin : ∀ p r, pairE w (φ p) (φ r) ≠ ∞) :
    (slaterC hφ).cost w ≤ ∑ p, ∑ r ∈ Finset.univ.erase p, pairE w (φ p) (φ r) := by
  have h1 : 2 * (slaterC hφ).cost w + exchT w φ = ∫⁻ a, ∫⁻ b, w (a.1 - b.1) * (den φ a * den φ b) ∂(ptMeas d q) ∂(ptMeas d q) := by
    rw [Comp.two_mul_cost hw hwe, slaterC_ex hφ (measurable_pairSum hw _), slaterN_two hφ hw]
  have hm : ∀ p r, Measurable fun z : Pt d q × Pt d q => w (z.1.1 - z.2.1) * (‖φ p z.1‖ₑ ^ 2 * ‖φ r z.2‖ₑ ^ 2) := fun p r =>
    (hw.comp (by fun_prop)).mul ((((hφ.meas p).comp measurable_fst).eNorm.pow_const 2).mul (((hφ.meas r).comp measurable_snd).eNorm.pow_const 2))
  have hg : Measurable fun z : Pt d q × Pt d q => w (z.1.1 - z.2.1) * ‖gam φ z.1 z.2‖ₑ ^ 2 := (hw.comp (by fun_prop)).mul ((measurable_gam hφ.meas).eNorm.pow_const 2)
  have hd : Measurable fun z : Pt d q × Pt d q => w (z.1.1 - z.2.1) * (den φ z.1 * den φ z.2) :=
    (hw.comp (by fun_prop)).mul (((measurable_den hφ.meas).comp measurable_fst).mul ((measurable_den hφ.meas).comp measurable_snd))
  have hp : ∀ p r, pairE w (φ p) (φ r) = ∫⁻ z, w (z.1.1 - z.2.1) * (‖φ p z.1‖ₑ ^ 2 * ‖φ r z.2‖ₑ ^ 2) ∂((ptMeas d q).prod (ptMeas d q)) := fun p r =>
    (lintegral_prod _ (hm p r).aemeasurable).symm
  have hgp : exchT w φ = ∫⁻ z, w (z.1.1 - z.2.1) * ‖gam φ z.1 z.2‖ₑ ^ 2 ∂((ptMeas d q).prod (ptMeas d q)) := (lintegral_prod _ hg.aemeasurable).symm
  have hdp : ∫⁻ a, ∫⁻ b, w (a.1 - b.1) * (den φ a * den φ b) ∂(ptMeas d q) ∂(ptMeas d q)
      = ∫⁻ z, w (z.1.1 - z.2.1) * (den φ z.1 * den φ z.2) ∂((ptMeas d q).prod (ptMeas d q)) := (lintegral_prod _ hd.aemeasurable).symm
  -- the direct term is finite
  have hD : ∫⁻ z, w (z.1.1 - z.2.1) * (den φ z.1 * den φ z.2) ∂((ptMeas d q).prod (ptMeas d q)) ≠ ∞ := by
    have e : ∀ z : Pt d q × Pt d q, w (z.1.1 - z.2.1) * (den φ z.1 * den φ z.2) = ∑ p, ∑ r, w (z.1.1 - z.2.1) * (‖φ p z.1‖ₑ ^ 2 * ‖φ r z.2‖ₑ ^ 2) := fun z => by
      unfold den; rw [Finset.sum_mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    simp_rw [e]
    rw [lintegral_finsetSum _ fun p _ => Finset.measurable_fun_sum _ fun r _ => hm p r]
    refine ENNReal.sum_ne_top.2 fun p _ => ?_
    rw [lintegral_finsetSum _ fun r _ => hm p r]
    exact ENNReal.sum_ne_top.2 fun r _ => by rw [← hp]; exact hfin p r
  have hX : exchT w φ ≠ ∞ := by
    refine ne_top_of_le_ne_top hD ?_
    rw [← hdp, ← h1]; exact le_add_self
  have h2 : ∫⁻ z, w (z.1.1 - z.2.1) * (den φ z.1 * den φ z.2) ∂((ptMeas d q).prod (ptMeas d q))
      ≤ 2 * ∑ p, ∑ r ∈ Finset.univ.erase p, pairE w (φ p) (φ r) + exchT w φ := by
    have e1 : ∑ p, ∑ r ∈ Finset.univ.erase p, pairE w (φ p) (φ r)
        = ∫⁻ z, ∑ p, ∑ r ∈ Finset.univ.erase p, w (z.1.1 - z.2.1) * (‖φ p z.1‖ₑ ^ 2 * ‖φ r z.2‖ₑ ^ 2) ∂((ptMeas d q).prod (ptMeas d q)) := by
      rw [lintegral_finsetSum _ fun p _ => Finset.measurable_fun_sum _ fun r _ => hm p r]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [lintegral_finsetSum _ fun r _ => hm p r]
      exact Finset.sum_congr rfl fun r _ => hp p r
    have hms : Measurable fun z : Pt d q × Pt d q => ∑ p, ∑ r ∈ Finset.univ.erase p, w (z.1.1 - z.2.1) * (‖φ p z.1‖ₑ ^ 2 * ‖φ r z.2‖ₑ ^ 2) :=
      Finset.measurable_fun_sum _ fun p _ => Finset.measurable_fun_sum _ fun r _ => hm p r
    rw [e1, hgp, ← lintegral_const_mul _ hms, ← lintegral_add_right _ hg]
    refine lintegral_mono fun z => ?_
    refine (mul_le_mul_right (den_mul_den_le φ z.1 z.2) _).trans (le_of_eq ?_)
    rw [mul_add, add_comm]
    congr 1
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
  rw [← hdp, ← h1] at h2
  have h3 := (ENNReal.add_le_add_iff_right hX).1 h2
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h3

end GCOT
