import GCOT.QuasiFree

/-!
# Quasi-free states with a given one-particle density matrix

Let `v_1, ..., v_k` be orbitals with `∑_a |⟨φ, v_a⟩|² ≤ 1` for all normalized `φ`, that is, `γ = ∑_a |v_a⟩⟨v_a| ≤ 1`. The diagonalization of
the Gram matrix gives orthogonal orbitals with the same density and the same kinetic energy, hence a quasi-free state with the one-particle
density matrix `γ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q k : ℕ}

/-- Diagonalization of a Hermitian matrix. -/
lemma exists_diag {G : Matrix (Fin k) (Fin k) ℂ} (hG : G.IsHermitian) :
    ∃ U : Fin k → Fin k → ℂ, (∀ b c, b ≠ c → ∑ a, ∑ a', conj (U a b) * U a' c * G a a' = 0) ∧
      ∀ x : Fin k → ℂ, ∑ b, ‖∑ a, U a b * x a‖ₑ ^ 2 = ∑ a, ‖x a‖ₑ ^ 2 := by
  set U := (hG.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) with hU
  have h1 : star U * G * U = Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) := by
    have := hG.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  have h2 : U * star U = 1 := Unitary.mul_star_self_of_mem hG.eigenvectorUnitary.2
  refine ⟨fun a b => U a b, fun b c hbc => ?_, fun x => ?_⟩
  · have h3 := congrFun (congrFun h1 b) c
    rw [Matrix.diagonal_apply_ne _ hbc, Matrix.mul_apply] at h3
    rw [← h3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.star_apply]
    show conj (U a b) * U a' c * G a a' = conj (U a b) * G a a' * U a' c
    ring
  · have h4 : ∀ a a', ∑ b, U a' b * conj (U a b) = if a' = a then 1 else 0 := fun a a' => by
      have := congrFun (congrFun h2 a') a
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      exact this
    have h5 : (∑ b, ‖∑ a, U a b * x a‖ ^ 2 : ℝ) = ∑ a, ‖x a‖ ^ 2 := by
      have h6 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      refine Complex.ofReal_injective ?_
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp_rw [h6, map_sum, map_mul, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_comm]
      calc ∑ a, ∑ b, U a' b * x a' * (conj (U a b) * conj (x a)) = ∑ a, (x a' * conj (x a)) * ∑ b, U a' b * conj (U a b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
        _ = x a' * conj (x a') := by
            simp_rw [h4]
            simp
    simp_rw [Flow.enorm_sq_eq_ofReal]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, h5]

/-- Sums of the energies of linear combinations. -/
lemma sum_ptE {v u : Fin k → Pt d q → ℂ} (hv : ∀ a, Measurable (v a)) (hum : ∀ a, Measurable (u a)) {U : Fin k → Fin k → ℂ}
    (hu : ∀ b p, u b p = ∑ a, U a b * v a p) (hU : ∀ x : Fin k → ℂ, ∑ b, ‖∑ a, U a b * x a‖ₑ ^ 2 = ∑ a, ‖x a‖ₑ ^ 2) :
    ∑ b, ptE (u b) = ∑ a, ptE (v a) := by
  unfold ptE
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a c => (ptFlow d q (coord c)).energy (v a))]
  refine Finset.sum_congr rfl fun c _ => ?_
  set τ := ptFlow d q (coord c)
  unfold Flow.energy
  rw [ENNReal.finsetSum_iSup_of_monotone fun a => τ.quot_mono (hum a), ENNReal.finsetSum_iSup_of_monotone fun a => τ.quot_mono (hv a)]
  refine iSup_congr fun j => ?_
  unfold Flow.quot Flow.incr
  have hmu : ∀ b, Measurable fun p => ‖u b (τ.act (step j) p) - u b p‖ₑ ^ 2 := fun b => (((hum b).comp (τ.mp _).measurable).sub (hum b)).eNorm.pow_const 2
  have hmv : ∀ b, Measurable fun p => ‖v b (τ.act (step j) p) - v b p‖ₑ ^ 2 := fun b => (((hv b).comp (τ.mp _).measurable).sub (hv b)).eNorm.pow_const 2
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← lintegral_finsetSum _ fun b _ => hmu b, ← lintegral_finsetSum _ fun b _ => hmv b]
  congr 1
  refine lintegral_congr fun p => ?_
  rw [← hU fun a => v a (τ.act (step j) p) - v a p]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hu, hu, ← Finset.sum_sub_distrib]
  simp_rw [mul_sub]

/-- **The quasi-free state** with the one-particle density matrix `γ = ∑_a |v_a⟩⟨v_a| ≤ 1`. -/
theorem exists_quasiFree_gram {v : Fin k → Pt d q → ℂ} (hv : ∀ a, Measurable (v a)) (hv2 : ∀ a, ∫⁻ p, ‖v a p‖ₑ ^ 2 ∂(ptMeas d q) ≠ ∞)
    (hP : ∀ φ : Pt d q → ℂ, Measurable φ → ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂(ptMeas d q) = 1 → ∑ a, ‖∫ p, conj (φ p) * v a p ∂(ptMeas d q)‖ₑ ^ 2 ≤ 1)
    {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hfin : ∫⁻ a, ∫⁻ b, w (a.1 - b.1) * ((∑ j, ‖v j a‖ₑ ^ 2) * ∑ j, ‖v j b‖ₑ ^ 2) ∂(ptMeas d q) ∂(ptMeas d q) ≠ ∞) :
    ∃ Γ : GC d q .fermion, Γ.tot = 1 ∧ (∀ f : X d → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂Γ.dens = ∑ a, ∫⁻ p, f p.1 * ‖v a p‖ₑ ^ 2 ∂(ptMeas d q)) ∧
      Γ.kinetic ≤ ∑ a, ptE (v a) ∧
      Γ.cost w ≤ ∫⁻ a, ∫⁻ b, w (a.1 - b.1) * ((∑ j, ‖v j a‖ₑ ^ 2) * ∑ j, ‖v j b‖ₑ ^ 2) ∂(ptMeas d q) ∂(ptMeas d q) := by
  have hL : ∀ a, MemLp (v a) 2 (ptMeas d q) := fun a => memLp_two_of (hv a) (hv2 a)
  set G : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a a' => ∫ p, conj (v a p) * v a' p ∂(ptMeas d q) with hG
  have hGH : G.IsHermitian := by
    ext a a'
    rw [Matrix.conjTranspose_apply, hG]
    show conj (∫ p, conj (v a' p) * v a p ∂(ptMeas d q)) = ∫ p, conj (v a p) * v a' p ∂(ptMeas d q)
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp [mul_comm]
  obtain ⟨U, hU1, hU2⟩ := exists_diag hGH
  set u : Fin k → Pt d q → ℂ := fun b p => ∑ a, U a b * v a p with hu
  have hum : ∀ b, Measurable (u b) := fun b => by rw [hu]; exact Finset.measurable_fun_sum _ fun a _ => (hv a).const_mul _
  have hus : ∀ p, ∑ b, ‖u b p‖ₑ ^ 2 = ∑ a, ‖v a p‖ₑ ^ 2 := fun p => hU2 fun a => v a p
  have huL : ∀ b, MemLp (u b) 2 (ptMeas d q) := fun b => by
    rw [hu]; exact memLp_finsetSum _ fun a _ => (hL a).const_mul _
  have hu2 : ∀ b, ∫⁻ p, ‖u b p‖ₑ ^ 2 ∂(ptMeas d q) ≠ ∞ := fun b => by
    refine ne_top_of_le_ne_top (b := ∑ a, ∫⁻ p, ‖v a p‖ₑ ^ 2 ∂(ptMeas d q)) (ENNReal.sum_ne_top.2 fun a _ => hv2 a) ?_
    rw [← lintegral_finsetSum _ fun a _ => (hv a).eNorm.pow_const 2]
    refine lintegral_mono fun p => ?_
    rw [← hus p]; exact Finset.single_le_sum (f := fun b => ‖u b p‖ₑ ^ 2) (fun _ _ => zero_le) (Finset.mem_univ b)
  -- scalar products with the new orbitals
  have hlin : ∀ φ : Pt d q → ℂ, MemLp φ 2 (ptMeas d q) → ∀ b, ∫ p, conj (φ p) * u b p ∂(ptMeas d q) = ∑ a, U a b * ∫ p, conj (φ p) * v a p ∂(ptMeas d q) := by
    intro φ hφ b
    have h1 : ∀ p, conj (φ p) * u b p = ∑ a, U a b * (conj (φ p) * v a p) := fun p => by
      rw [hu]; simp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [h1]
    rw [integral_finsetSum _ fun a _ => (integrable_conj_mul hφ (hL a)).const_mul _]
    exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
  have h0 : ∀ b c, b ≠ c → ∫ p, conj (u b p) * u c p ∂(ptMeas d q) = 0 := fun b c hbc => by
    rw [hlin _ (huL b), ← hU1 b c hbc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have h2 : ∫ p, conj (u b p) * v a' p ∂(ptMeas d q) = ∑ a, conj (U a b) * G a a' := by
      have h3 : ∀ p, conj (u b p) * v a' p = ∑ a, conj (U a b) * (conj (v a p) * v a' p) := fun p => by
        rw [hu]; simp only; rw [map_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by rw [map_mul]; ring
      simp_rw [h3]
      rw [integral_finsetSum _ fun a _ => (integrable_conj_mul (hL a) (hL a')).const_mul _]
      exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
    rw [h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h1 : ∀ b, ∫⁻ p, ‖u b p‖ₑ ^ 2 ∂(ptMeas d q) ≤ 1 := fun b => by
    set n := ∫⁻ p, ‖u b p‖ₑ ^ 2 ∂(ptMeas d q) with hn
    by_cases hn0 : n = 0
    · rw [hn0]; exact zero_le
    have hnt := hu2 b
    set t := n.toReal with ht
    have ht0 : 0 < t := ENNReal.toReal_pos hn0 hnt
    have htn : ENNReal.ofReal t = n := ENNReal.ofReal_toReal hnt
    have hc : ‖(((√t)⁻¹ : ℝ) : ℂ)‖ₑ ^ 2 = n⁻¹ := by
      rw [enorm_ofReal', Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity), inv_pow,
        Real.sq_sqrt ht0.le, ENNReal.ofReal_inv_of_pos ht0, htn]
    set φ : Pt d q → ℂ := fun p => (((√t)⁻¹ : ℝ) : ℂ) * u b p with hφ
    have hφm : Measurable φ := (hum b).const_mul _
    have hφ1 : ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂(ptMeas d q) = 1 := by
      have e : ∀ p, ‖φ p‖ₑ ^ 2 = n⁻¹ * ‖u b p‖ₑ ^ 2 := fun p => by rw [hφ]; simp only; rw [eNorm_mul, mul_pow, hc]
      simp_rw [e]
      rw [lintegral_const_mul _ ((hum b).eNorm.pow_const 2), ← hn]
      exact ENNReal.inv_mul_cancel hn0 hnt
    have hφL : MemLp φ 2 (ptMeas d q) := memLp_two_of hφm (by rw [hφ1]; exact ENNReal.one_ne_top)
    have h2 := hP φ hφm hφ1
    rw [← hU2 fun a => ∫ p, conj (φ p) * v a p ∂(ptMeas d q)] at h2
    simp_rw [← hlin φ hφL] at h2
    have h3 := (Finset.single_le_sum (f := fun b => ‖∫ p, conj (φ p) * u b p ∂(ptMeas d q)‖ₑ ^ 2) (fun _ _ => zero_le) (Finset.mem_univ b)).trans h2
    have h4 : ∫ p, conj (φ p) * u b p ∂(ptMeas d q) = (((√t)⁻¹ : ℝ) : ℂ) * (t : ℂ) := by
      have e : ∀ p, conj (φ p) * u b p = (((√t)⁻¹ : ℝ) : ℂ) * ((‖u b p‖ ^ 2 : ℝ) : ℂ) := fun p => by
        rw [hφ]; simp only; rw [map_mul, Complex.conj_ofReal, mul_assoc]
        congr 1
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [e]
      rw [integral_const_mul, show ∫ p, ((‖u b p‖ ^ 2 : ℝ) : ℂ) ∂(ptMeas d q) = ((∫ p, ‖u b p‖ ^ 2 ∂(ptMeas d q) : ℝ) : ℂ) from integral_complex_ofReal]
      congr 2
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => by positivity) ((hum b).norm.pow_const 2).aestronglyMeasurable, ht, hn]
      congr 1
      exact lintegral_congr fun p => (Flow.enorm_sq_eq_ofReal _).symm
    have h5 : ‖(t : ℂ)‖ₑ = n := by
      rw [enorm_ofReal', Real.eNorm_eq_ofReal_abs, abs_of_pos ht0, htn]
    beta_reduce at h3
    rw [h4, eNorm_mul, mul_pow, hc, h5, sq, ← mul_assoc, ENNReal.inv_mul_cancel hn0 hnt, one_mul] at h3
    exact h3
  have hpair : ∑ a, ∑ b, pairE w (u a) (u b) = ∫⁻ a, ∫⁻ b, w (a.1 - b.1) * ((∑ j, ‖v j a‖ₑ ^ 2) * ∑ j, ‖v j b‖ₑ ^ 2) ∂(ptMeas d q) ∂(ptMeas d q) := by
    have hm : ∀ a b, Measurable fun z : Pt d q × Pt d q => w (z.1.1 - z.2.1) * (‖u a z.1‖ₑ ^ 2 * ‖u b z.2‖ₑ ^ 2) := fun a b =>
      (hw.comp (by fun_prop)).fun_mul ((((hum a).comp measurable_fst).eNorm.pow_const 2).fun_mul (((hum b).comp measurable_snd).eNorm.pow_const 2))
    unfold pairE
    simp_rw [← hus]
    have e1 : ∀ a, ∑ b, ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * (‖u a x‖ₑ ^ 2 * ‖u b y‖ₑ ^ 2) ∂(ptMeas d q) ∂(ptMeas d q)
        = ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * (‖u a x‖ₑ ^ 2 * ∑ b, ‖u b y‖ₑ ^ 2) ∂(ptMeas d q) ∂(ptMeas d q) := fun a => by
      rw [← lintegral_finsetSum _ fun b _ => (hm a b).lintegral_prod_right']
      refine lintegral_congr fun x => ?_
      dsimp only
      rw [← lintegral_finsetSum _ fun b _ => show Measurable fun y => w (x.1 - y.1) * (‖u a x‖ₑ ^ 2 * ‖u b y‖ₑ ^ 2) from (hm a b).comp measurable_prodMk_left]
      refine lintegral_congr fun y => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have hm' : ∀ a, Measurable fun z : Pt d q × Pt d q => w (z.1.1 - z.2.1) * (‖u a z.1‖ₑ ^ 2 * ∑ b, ‖u b z.2‖ₑ ^ 2) := fun a =>
      (hw.comp (by fun_prop)).fun_mul ((((hum a).comp measurable_fst).eNorm.pow_const 2).fun_mul
        (Finset.measurable_fun_sum _ fun b _ => ((hum b).comp measurable_snd).eNorm.pow_const 2))
    simp_rw [e1]
    rw [← lintegral_finsetSum _ fun a _ => (hm' a).lintegral_prod_right']
    refine lintegral_congr fun x => ?_
    dsimp only
    rw [← lintegral_finsetSum _ fun a _ => show Measurable fun y => w (x.1 - y.1) * (‖u a x‖ₑ ^ 2 * ∑ b, ‖u b y‖ₑ ^ 2) from (hm' a).comp measurable_prodMk_left]
    refine lintegral_congr fun y => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  obtain ⟨Γ, a1, a2, a3, a4⟩ := exists_quasiFree' hum h1 h0 hw hwe fun a b => by
    refine ne_top_of_le_ne_top (hpair ▸ hfin) ?_
    exact (Finset.single_le_sum (f := fun b => pairE w (u a) (u b)) (fun _ _ => zero_le) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, pairE w (u a) (u b)) (fun _ _ => zero_le) (Finset.mem_univ a))
  refine ⟨Γ, a1, fun f hf => ?_, a3.trans (le_of_eq (sum_ptE hv hum (fun _ _ => rfl) hU2)), a4.trans hpair.le⟩
  have hfm : Measurable fun p : Pt d q => f p.1 := hf.comp measurable_fst
  rw [a2 f hf, ← lintegral_finsetSum _ fun a _ => hfm.fun_mul ((hum a).eNorm.pow_const 2), ← lintegral_finsetSum _ fun a _ => hfm.fun_mul ((hv a).eNorm.pow_const 2)]
  refine lintegral_congr fun p => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, hus]

end GCOT
