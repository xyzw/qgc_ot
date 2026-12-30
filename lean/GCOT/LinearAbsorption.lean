import GCOT.LinearExcess

/-!
# The quantitative conclusion of `thm:exc_linear`

For either statistic, combine the swap identity and the termwise estimates
of Steps 1–4. The geometric mean in Step 4 gives a bound for every value of
the excess. We retain the test amplitude p throughout, as in `rmk:exc_constant`.
The separate spinless fermion bound in `LinearExcess` needs no swap estimates.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace GCOT.Linear

/-- Step 5. Square the bound and cancel a pair count only when it is positive. -/
lemma absorb {α C P T : ℝ} (ha : 0 ≤ α) (hC : 0 < C) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (h : α * P ≤ C * √(P * T)) : (α / C) ^ 2 * P ≤ T := by
  rcases hP.eq_or_lt with hP | hP
  · simpa [← hP] using hT
  apply le_of_mul_le_mul_right _ hP
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hC)
  calc
    _ = (α * P) ^ 2 := by field_simp
    _ ≤ (C * √(P * T)) ^ 2 := pow_le_pow_left₀ (by positivity) h _
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ P * T)]; ring

/-- Test function data. Here `m = ρ(B)`, `p = ‖ψ‖∞`, `g = ‖∇ψ‖∞`,
`b = ‖∇χ‖∞`, `c = ∫χρ`, and `D = 𝒟 = 2 D_w(ψρ)` is the full signed
double integral, which can have either sign. -/
structure Tests (m : ℝ) (N : ℕ) where
  γ : ℝ
  p : ℝ
  g : ℝ
  b : ℝ
  c : ℝ
  D : ℝ
  ω : ℝ
  hN : 2 ≤ N
  hγ : 0 < γ
  hp : 0 < p
  hg : 0 ≤ g
  hb : 0 ≤ b
  hc : 0 < c
  hcm : c ≤ m
  hD : D ≠ 0
  hω : 0 < ω

/-- Maximum number of remaining particles after tagging one. -/
def M (N : ℕ) : ℝ := N - 1

variable {m : ℝ} {N : ℕ} (t : Tests m N) (ħ : ℝ)

include t in
lemma Tests.mass_pos : 0 < m := t.hc.trans_le t.hcm
include t in
lemma Tests.M_pos : 0 < M N := sub_pos.mpr (by exact_mod_cast (show 1 < N from t.hN))

include t in
lemma Tests.one_le_M : 1 ≤ M N := by
  have h : (2 : ℝ) ≤ N := by exact_mod_cast t.hN
  unfold M
  linarith

/-- Signed coefficient of the ordered pair count in the interaction term. -/
def Tests.main : ℝ := 2 * t.c * t.D / m ^ 2

/-- The bound on the kernel in Steps 3 and 4, before numerical factors. -/
def Tests.K : ℝ := t.p ^ 2 * t.ω * √m

/-- The error scale ε of Step 3 with the factor p² restored. -/
def Tests.errorScale (P T : ℝ) : ℝ := t.K * √(P * (M N * (T / t.γ)))

/-- The denominator in `rmk:exc_constant`, with M^(3/2) written as M √M. -/
def Tests.C : ℝ :=
  4 * ħ ^ 2 * m * √(M N) * t.p * (2 * t.g + t.p * t.b) +
    25 * M N * √(M N) * t.ω * t.p ^ 2 * √(m / t.γ)

/-- The coefficient c_B. Since D is the full signed integral, the numerator
in the paper is 2 c |D| = 4 c |D_w(ψρ)|. -/
def Tests.coeff : ℝ := (|t.main| / t.C ħ) ^ 2

lemma Tests.main_abs : |t.main| = 2 * t.c * |t.D| / m ^ 2 := by
  have hc := t.hc
  rw [main, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * t.c),
    abs_of_nonneg (sq_nonneg m)]

lemma Tests.K_pos : 0 < t.K :=
  mul_pos (mul_pos (sq_pos_of_pos t.hp) t.hω) (Real.sqrt_pos.mpr t.mass_pos)

lemma Tests.C_pos : 0 < t.C ħ := by
  have := t.mass_pos
  have := t.M_pos
  have := t.hγ
  have := t.hω
  have := t.hp
  have := t.hg
  have := t.hb
  unfold C
  positivity

lemma Tests.coeff_pos : 0 < t.coeff ħ := by
  have hm := t.mass_pos
  have hc := t.hc
  have hD := abs_pos.mpr t.hD
  unfold coeff
  rw [t.main_abs]
  exact sq_pos_of_pos (div_pos (by positivity) (t.C_pos ħ))

/-- An explicit comparison with the paper's convention D_w = D / 2. -/
lemma Tests.coeff_eq :
    t.coeff ħ = (4 * t.c * |t.D / 2| / (m ^ 2 * t.C ħ)) ^ 2 := by
  rw [coeff, t.main_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The two simultaneous estimates for the projected term in Step 4.
A is the squared norm of the one-coordinate fluctuation, P₀ the projected
pair mass and P₁ the residual pair mass. -/
lemma projected_mass_bound {A P P₀ P₁ k m : ℝ} (hm : 0 < m)
    (hA : 0 ≤ A) (hAm : A ≤ m) (h₀ : 0 ≤ P₀) (h₁ : 0 ≤ P₁)
    (hsum : P₀ + P₁ = P) (hP : P ≤ k * m) (hrem : P₁ ≤ 2 * k * A) :
    2 * P₁ + 4 * (A / m) * P₀ ≤ min (4 * P) (8 * k * A) := by
  apply le_min
  · have h := mul_le_of_le_one_left h₀ ((div_le_one hm).mpr hAm)
    linarith
  · have h₀' : P₀ ≤ k * m := by linarith
    have h : A / m * P₀ ≤ k * A := calc
      _ ≤ A / m * (k * m) := mul_le_mul_of_nonneg_left h₀' (by positivity)
      _ = _ := by field_simp
    linarith

/-- Take the geometric mean before applying the gap estimate. -/
lemma projected_geometric_mean {P k A : ℝ} (hP : 0 ≤ P) (hk : 0 ≤ k) (hA : 0 ≤ A) :
    min (4 * P) (8 * k * A) ≤ 4 * √2 * √(P * (k * A)) := by
  have h := mul_le_mul (min_le_left (4 * P) (8 * k * A)) (min_le_right (4 * P) (8 * k * A))
    (by positivity) (by positivity)
  rw [← sq] at h
  apply (Real.le_sqrt_of_sq_le h).trans_eq
  rw [show 4 * P * (8 * k * A) = 4 ^ 2 * (2 * (P * (k * A))) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
    Real.sqrt_mul (by norm_num), mul_assoc]

include t in
/-- The worst numerical ratio occurs at N = 2. -/
lemma Tests.error_constant :
    8 * (M N - 1) + 8 * M N + 12 * √2 ≤ 25 * M N := by
  have h : √(2 : ℝ) ≤ 17 / 12 := by
    rw [Real.sqrt_le_iff]
    norm_num
  linarith [t.one_le_M]

lemma Tests.errorScale_eq {P T : ℝ} (hP : 0 ≤ P) (hT : 0 ≤ T) :
    t.errorScale P T = √(M N) * t.ω * t.p ^ 2 * √(m / t.γ) * √(P * T) := by
  unfold Tests.errorScale Tests.K
  rw [Real.sqrt_mul hP, Real.sqrt_mul t.M_pos.le, Real.sqrt_div hT,
    Real.sqrt_div t.mass_pos.le, Real.sqrt_mul hP]
  ring

/-- Analytic data for the swap argument. L₀ denotes L₁⁰ in the manuscript.
The constructor `SwapEstimates.of_terms` supplies these estimates from the
gradient integrands, the small interaction terms and the two projections. -/
structure SwapEstimates (P T : ℝ) where
  L : ℝ
  R : ℝ
  L₁ : ℝ
  L₀ : ℝ
  A : ℝ
  P₀ : ℝ
  P₁ : ℝ
  stationarity : L = -(ħ ^ 2) * R
  kinetic : |R| ≤ 4 * t.p * m * √(M N) * (2 * t.g + t.p * t.b) * √(P * T)
  small : |L - L₁| ≤ (8 * (M N - 1) + 8 * M N) * t.errorScale P T
  A_nonneg : 0 ≤ A
  A_le : A ≤ m
  gap : A ≤ T / t.γ
  P₀_nonneg : 0 ≤ P₀
  P₁_nonneg : 0 ≤ P₁
  pair_split : P₀ + P₁ = P
  pair_le : P ≤ M N * m
  remainder : P₁ ≤ 2 * M N * A
  projection : |L₁ - L₀| ≤ 8 * t.K * √(P * P₁)
  projected : |L₀ - t.main * P₀| ≤ 4 * t.K * (A / m) * P₀
  interaction : |t.D| ≤ t.K * m

variable {t ħ} {P T : ℝ} (e : SwapEstimates t ħ P T)

include e

/-- Replacing F by F₀ costs at most 8√2 ε. -/
lemma SwapEstimates.replacement (hP : 0 ≤ P) :
    |e.L₁ - e.L₀| ≤ 8 * √2 * t.errorScale P T := by
  have hM := t.M_pos
  have hK := t.K_pos
  have h₁ : e.P₁ ≤ 2 * M N * (T / t.γ) :=
    e.remainder.trans (mul_le_mul_of_nonneg_left e.gap (by positivity))
  refine e.projection.trans ?_
  calc
    _ ≤ 8 * t.K * √(P * (2 * M N * (T / t.γ))) := by gcongr
    _ = _ := by
      rw [show P * (2 * M N * (T / t.γ)) = 2 * (P * (M N * (T / t.γ))) by ring,
        Real.sqrt_mul (by norm_num), Tests.errorScale]
      ring

/-- The discrepancy between the projected form and the full main term
costs at most 4√2 ε, without a smallness hypothesis on T. -/
lemma SwapEstimates.projected_error (hP : 0 ≤ P) :
    |e.L₀ - t.main * P| ≤ 4 * √2 * t.errorScale P T := by
  have hm := t.mass_pos
  have hK := t.K_pos
  have hM := t.M_pos
  have hmain : |t.main| ≤ 2 * t.K := by
    rw [t.main_abs, div_le_iff₀ (sq_pos_of_pos hm)]
    calc
      _ ≤ 2 * m * (t.K * m) := mul_le_mul
        (mul_le_mul_of_nonneg_left t.hcm (by norm_num)) e.interaction (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hmass := projected_mass_bound hm e.A_nonneg e.A_le e.P₀_nonneg
    e.P₁_nonneg e.pair_split e.pair_le e.remainder
  calc
    _ = |(e.L₀ - t.main * e.P₀) - t.main * e.P₁| := by
      congr 1
      linear_combination t.main * e.pair_split
    _ ≤ |e.L₀ - t.main * e.P₀| + |t.main * e.P₁| := abs_sub _ _
    _ ≤ 4 * t.K * (e.A / m) * e.P₀ + 2 * t.K * e.P₁ := by
      rw [abs_mul, abs_of_nonneg e.P₁_nonneg]
      exact add_le_add e.projected (mul_le_mul_of_nonneg_right hmain e.P₁_nonneg)
    _ = t.K * (2 * e.P₁ + 4 * (e.A / m) * e.P₀) := by ring
    _ ≤ t.K * (4 * √2 * √(P * (M N * e.A))) :=
      mul_le_mul_of_nonneg_left (hmass.trans (projected_geometric_mean hP hM.le e.A_nonneg)) hK.le
    _ ≤ t.K * (4 * √2 * √(P * (M N * (T / t.γ)))) := by gcongr; exact e.gap
    _ = _ := by unfold Tests.errorScale; ring

/-- Step 5, collecting the interaction estimates. -/
lemma SwapEstimates.interaction_bound (hP : 0 ≤ P) :
    |e.L - t.main * P| ≤ 25 * M N * t.errorScale P T := by
  have hε : 0 ≤ t.errorScale P T := mul_nonneg t.K_pos.le (Real.sqrt_nonneg _)
  calc
    _ ≤ |e.L - e.L₁| + |e.L₁ - e.L₀| + |e.L₀ - t.main * P| :=
      (abs_sub_le _ e.L₀ _).trans (add_le_add (abs_sub_le _ e.L₁ _) le_rfl)
    _ ≤ (8 * (M N - 1) + 8 * M N + 12 * √2) * t.errorScale P T := by
      linarith only [e.small, e.replacement hP, e.projected_error hP]
    _ ≤ _ := mul_le_mul_of_nonneg_right t.error_constant hε

/-- Stationarity converts the kinetic estimate and the interaction error
into a single bound proportional to the geometric mean of P and T. -/
lemma SwapEstimates.combine (hP : 0 ≤ P) (hT : 0 ≤ T) :
    |t.main| * P ≤ t.C ħ * √(P * T) := by
  have hL : |e.L| ≤ ħ ^ 2 * (4 * t.p * m * √(M N) * (2 * t.g + t.p * t.b) * √(P * T)) := by
    rw [e.stationarity, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ħ)]
    exact mul_le_mul_of_nonneg_left e.kinetic (sq_nonneg _)
  calc
    _ = |e.L - (e.L - t.main * P)| := by rw [sub_sub_cancel, abs_mul, abs_of_nonneg hP]
    _ ≤ |e.L| + |e.L - t.main * P| := abs_sub _ _
    _ ≤ ħ ^ 2 * (4 * t.p * m * √(M N) * (2 * t.g + t.p * t.b) * √(P * T)) +
        25 * M N * t.errorScale P T := add_le_add hL (e.interaction_bound hP)
    _ = _ := by rw [t.errorScale_eq hP hT, Tests.C]; ring

/-- The explicit coefficient in `rmk:exc_constant` for either statistic. -/
theorem SwapEstimates.linear (hP : 0 ≤ P) (hT : 0 ≤ T) : t.coeff ħ * P ≤ T :=
  absorb (abs_nonneg _) (t.C_pos ħ) hP hT (e.combine hP hT)

omit e in
/-- Return to the extended nonnegative observables of the quantum state. -/
theorem SwapEstimates.linear_ennreal {pairs excess : ℝ≥0∞}
    (est : SwapEstimates t ħ pairs.toReal excess.toReal) (hfin : pairs ≠ ∞) :
    ENNReal.ofReal (t.coeff ħ) * pairs ≤ excess := by
  have h := ENNReal.ofReal_le_ofReal (est.linear ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  rw [ENNReal.ofReal_mul (t.coeff_pos ħ).le, ENNReal.ofReal_toReal hfin] at h
  exact h.trans ENNReal.ofReal_toReal_le

end GCOT.Linear

namespace GCOT.GC

open Linear

/-- The general-statistics state bound given the analytic swap estimates. -/
theorem linear_excess_of_swap_estimates {d q N : ℕ} {s : Stat}
    (Γ : GC d q s) {B : Set (X d)} (ht : Γ.tot = 1) (hs : ∀ n ∈ Γ.supp, n ≤ N)
    {ħ : ℝ} {t : Tests (Γ.dens B).toReal N}
    (e : SwapEstimates t ħ (Γ.orderedPairs B).toReal (∫⁻ x in B, Γ.theta x).toReal) :
    ENNReal.ofReal (t.coeff ħ) * Γ.orderedPairs B ≤ ∫⁻ x in B, Γ.theta x :=
  e.linear_ennreal (Γ.orderedPairs_ne_top B ht hs)

end GCOT.GC

