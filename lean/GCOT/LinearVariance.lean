import GCOT.LinearExcess

/-!
# The projected interaction in Step 4 of `thm:exc_linear`

With μ = ρ restricted to B, the squared distance between two conditional
vectors integrates to twice the mass times their weighted variance. This
controls the error from replacing their real inner product by one.
-/

open MeasureTheory Set

noncomputable section
namespace GCOT.Linear

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The weighted variance identity used for the gap and the main term. -/
lemma mean_variance {f : X → E} {v : E} (hf : MemLp f 2 μ)
    (hv : ∫ x, f x ∂μ = μ.real univ • v) :
    (∫ x, ‖f x - v‖ ^ 2 ∂μ) = (∫ x, ‖f x‖ ^ 2 ∂μ) - μ.real univ * ‖v‖ ^ 2 := by
  have hi := hf.integrable (by norm_num)
  have he (x : X) : ‖f x - v‖ ^ 2 = ‖f x‖ ^ 2 - 2 * inner ℝ v (f x) + ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  simp_rw [he]
  have ht := (hi.const_inner (𝕜 := ℝ) v).const_mul (2 : ℝ)
  have hs : Integrable (fun x => ‖f x‖ ^ 2 - 2 * inner ℝ v (f x)) μ :=
    hf.norm.integrable_sq.sub ht
  rw [integral_add hs (integrable_const _),
    integral_sub hf.norm.integrable_sq ht, integral_const_mul, integral_inner hi,
    hv, real_inner_smul_right, real_inner_self_eq_norm_sq, integral_const, smul_eq_mul]
  ring

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma pair_integrable {f : X → E} (hf : MemLp f 2 μ) :
    Integrable (fun z => ‖f z.1 - f z.2‖ ^ 2) (μ.prod μ) :=
  ((hf.comp_fst μ).sub (hf.comp_snd μ)).norm.integrable_sq

/-- The pairwise variance identity for the conditional vector Υ. -/
theorem pair_variance {f : X → E} {v : E} {m A : ℝ} (hm : μ.real univ = m)
    (hf : MemLp f 2 μ) (hv : ∫ x, f x ∂μ = μ.real univ • v)
    (hA : ∫ x, ‖f x - v‖ ^ 2 ∂μ = A) :
    (∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂μ.prod μ) = 2 * m * A := by
  have hi := hf.integrable (by norm_num)
  have hrow (x : X) : (∫ y, ‖f x - f y‖ ^ 2 ∂μ) = m * ‖f x - v‖ ^ 2 + A := by
    have ht := (hi.const_inner (𝕜 := ℝ) (f x)).const_mul (2 : ℝ)
    have hs : Integrable (fun y => ‖f x‖ ^ 2 - 2 * inner ℝ (f x) (f y)) μ :=
      (integrable_const _).sub ht
    simp_rw [norm_sub_sq_real]
    rw [integral_add hs hf.norm.integrable_sq, integral_sub (integrable_const _) ht,
      integral_const_mul, integral_inner hi, hv, real_inner_smul_right, integral_const,
      smul_eq_mul, ← hA, mean_variance hf hv, hm]
    ring
  rw [integral_prod _ (pair_integrable hf)]
  simp_rw [hrow]
  have hd : Integrable (fun x => ‖f x - v‖ ^ 2) μ :=
    (hf.sub (memLp_const v)).norm.integrable_sq
  rw [integral_add (hd.const_mul m) (integrable_const _), integral_const_mul, hA,
    integral_const, smul_eq_mul, hm]
  ring

/-- Error of the projected form on the projected mass P₀. Here W is ξ
times the convolution of w with ψρ, and K = p² ω √m. -/
theorem projected_integral_bound {f : X → E} {v : E} {W : X × X → ℝ}
    {m A P₀ c D K L₀ : ℝ} (hm : μ.real univ = m) (hm' : 0 < m)
    (hf : MemLp f 2 μ) (hv : ∫ x, f x ∂μ = μ.real univ • v)
    (hA : ∫ x, ‖f x - v‖ ^ 2 ∂μ = A) (hP₀ : 0 ≤ P₀)
    (hW : AEStronglyMeasurable W (μ.prod μ)) (hW' : ∀ᵐ z ∂μ.prod μ, |W z| ≤ 2 * K)
    (hD : ∫ z, W z ∂μ.prod μ = c * D)
    (hL : L₀ = 2 * (P₀ / m ^ 2) * ∫ z, W z * (1 - 1 / 2 * ‖f z.1 - f z.2‖ ^ 2) ∂μ.prod μ) :
    |L₀ - 2 * c * D / m ^ 2 * P₀| ≤ 4 * K * (A / m) * P₀ := by
  let d := fun z : X × X => ‖f z.1 - f z.2‖ ^ 2
  have hd : Integrable d (μ.prod μ) := pair_integrable hf
  have hb : ∀ᵐ z ∂μ.prod μ, ‖W z‖ ≤ 2 * K := by simpa only [Real.norm_eq_abs] using hW'
  have hmain := Integrable.of_bound hW (2 * K) hb
  have herr := (hd.const_mul (1 / 2 : ℝ)).bdd_mul hW hb
  have hdiff : L₀ - 2 * c * D / m ^ 2 * P₀ =
      -(2 * (P₀ / m ^ 2)) * ∫ z, W z * (1 / 2 * d z) ∂μ.prod μ := by
    rw [hL]
    simp_rw [mul_sub, mul_one]
    rw [integral_sub hmain herr, hD]
    ring
  have herror : |∫ z, W z * (1 / 2 * d z) ∂μ.prod μ| ≤ K * (2 * m * A) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hd.const_mul K) ?_).trans_eq ?_
    · filter_upwards [hW'] with z hz
      have hn : 0 ≤ d z := sq_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / 2 * d z)]
      exact (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ 1 / 2 * d z)).trans_eq
        (by ring)
    rw [integral_const_mul, pair_variance hm hf hv hA]
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * (P₀ / m ^ 2))]
  refine (mul_le_mul_of_nonneg_left herror (by positivity : 0 ≤ 2 * (P₀ / m ^ 2))).trans_eq ?_
  field_simp
  ring

end GCOT.Linear
end
