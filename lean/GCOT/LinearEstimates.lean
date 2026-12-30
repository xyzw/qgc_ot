import GCOT.LinearEstimatesTests
import GCOT.LinearProjection
import GCOT.LinearVariance

/-!
# Bounds on the individual terms of the swap identity

We use the finite measure μ = ρ restricted to B. The outer measure ν in the
kernel bound describes the remaining coordinates, including the component
and the particle number. All estimates are independent of particle statistics.
-/

open MeasureTheory Filter Set

noncomputable section
namespace GCOT.Linear

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} {m P T : ℝ} {N : ℕ} {t : Tests m N}

/-- Row norm for a scalar kernel or the pointwise norm of a vector. -/
def rowNorm (μ : Measure X) (f : X → ℝ) : ℝ := √(∫ x, f x ^ 2 ∂μ)

lemma rowNorm_nonneg (μ : Measure X) (f : X → ℝ) : 0 ≤ rowNorm μ f :=
  Real.sqrt_nonneg _

private lemma cs {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x| * |g x| ∂μ) ≤ rowNorm μ f * rowNorm μ g := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x => |f x|) (g := fun x => |g x|)
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _)
    (by norm_num; exact hf.abs) (by norm_num; exact hg.abs)
  simpa only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, rowNorm] using h

section finite
variable [IsFiniteMeasure μ]

private lemma cs_one {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, |f x| ∂μ) ≤ √(μ.real univ) * rowNorm μ f := by
  simpa [rowNorm, integral_const] using cs (memLp_const (1 : ℝ)) hf

/-- The scalar slice of `eq:exc_lin_w`, with the two tagged positions
integrated against μ. In the application `w` is the sum of the interactions
with the other particles for fixed values of their coordinates. -/
lemma kernel_slice {a b w : X → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hw : MemLp w 2 μ) :
    (∫ p, |w p.1| * |b p.1| * |a p.2| ∂μ.prod μ) ≤
      rowNorm μ w * √(μ.real univ) * (rowNorm μ a * rowNorm μ b) := by
  rw [integral_prod_mul (fun x => |w x| * |b x|) (fun y => |a y|)]
  refine (mul_le_mul (cs hw hb) (cs_one ha) (integral_nonneg fun _ => abs_nonneg _)
    (mul_nonneg (rowNorm_nonneg _ _) (rowNorm_nonneg _ _))).trans_eq ?_
  ring

/-- `eq:exc_lin_w` after taking absolute values within each component.
The uniform bound on the row norm of `w` is `(N-1) ω_ρ`. -/
theorem kernel_bound {a b w : Z → X → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ᵐ z ∂ν, MemLp (a z) 2 μ) (hb : ∀ᵐ z ∂ν, MemLp (b z) 2 μ)
    (hw : ∀ᵐ z ∂ν, MemLp (w z) 2 μ ∧ rowNorm μ (w z) ≤ K)
    (ha' : MemLp (fun z => rowNorm μ (a z)) 2 ν)
    (hb' : MemLp (fun z => rowNorm μ (b z)) 2 ν) :
    (∫ z, ∫ p, |w z p.1| * |b z p.1| * |a z p.2| ∂μ.prod μ ∂ν) ≤
      K * √(μ.real univ) *
        (rowNorm ν (fun z => rowNorm μ (a z)) * rowNorm ν (fun z => rowNorm μ (b z))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cs ha' hb') (by positivity :
    0 ≤ K * √(μ.real univ)))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((ha'.abs.integrable_mul hb'.abs).const_mul _) ?_
  · exact ae_of_all _ fun z => integral_nonneg fun _ => by positivity
  filter_upwards [ha,hb,hw] with z h₁ h₂ h₃
  simp only [abs_of_nonneg (rowNorm_nonneg _ _)]
  exact (kernel_slice h₁ h₂ h₃.1).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₃.2 (Real.sqrt_nonneg _))
    (mul_nonneg (rowNorm_nonneg _ _) (rowNorm_nonneg _ _)))

/-- Integrate a separated majorant, as in Step 2. -/
lemma separated_bound {a b : X → ℝ} {F : X × X → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hF : ∀ᵐ z ∂μ.prod μ, |F z| ≤ K * (|a z.1| * |b z.2|)) :
    |∫ z, F z ∂μ.prod μ| ≤ K * μ.real univ * rowNorm μ a * rowNorm μ b := by
  have hi := (ha.abs.integrable (by norm_num : (1 : ENNReal) ≤ 2)).mul_prod
    (hb.abs.integrable (by norm_num : (1 : ENNReal) ≤ 2))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul K) ?_).trans ?_
  · simpa only [Real.norm_eq_abs, Pi.abs_apply] using hF
  rw [integral_const_mul, integral_prod_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (cs_one ha) (cs_one hb)
    (integral_nonneg fun _ => abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (rowNorm_nonneg _ _))) hK).trans_eq ?_
  have he := Real.sq_sqrt (measureReal_nonneg (μ := μ) (s := univ))
  linear_combination K * rowNorm μ a * rowNorm μ b * he

end finite

/-- `eq:exc_lin_R` from the two pointwise Cauchy–Schwarz bounds. Here
`a` and `b` are the norms of the gradients in the tagged and remaining
positions, and `u = √ν_B`. -/
theorem kinetic_bound [IsFiniteMeasure μ] (hm : μ.real univ = m)
    (hP : 0 ≤ P) {a b u : X → ℝ} {F G : X × X → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hu : MemLp u 2 μ)
    (ha' : ∫ x, a x ^ 2 ∂μ ≤ T) (hb' : ∫ x, b x ^ 2 ∂μ ≤ M N * T)
    (hu' : ∫ x, u x ^ 2 ∂μ ≤ P)
    (hF : ∀ᵐ z ∂μ.prod μ, |F z| ≤
      4 * t.p * √(M N) * (t.g + t.p * t.b) * (|a z.1| * |u z.2|))
    (hG : ∀ᵐ z ∂μ.prod μ, |G z| ≤ 4 * t.p * t.g * (|b z.1| * |u z.2|)) :
    |(∫ z, F z ∂μ.prod μ) + ∫ z, G z ∂μ.prod μ| ≤
      4 * t.p * m * √(M N) * (2 * t.g + t.p * t.b) * √(P * T) := by
  have hp := t.hp
  have hg := t.hg
  have hβ := t.hb
  have hm' := t.mass_pos
  have hM := t.M_pos
  refine (abs_add_le _ _).trans ((add_le_add
    (separated_bound (by positivity) ha hu hF)
    (separated_bound (by positivity) hb hu hG)).trans ?_)
  rw [hm]
  unfold rowNorm
  refine le_trans (b := 4 * t.p * √(M N) * (t.g + t.p * t.b) * m * √T * √P +
    4 * t.p * t.g * m * √(M N * T) * √P) ?_ ?_
  · gcongr
  rw [Real.sqrt_mul hM.le, Real.sqrt_mul hP]
  exact le_of_eq (by ring)

/-- The two terms resulting from centering ψ in Step 3. The functions q and
g contain the projected and unprojected slices. Each row of w sums at most
k potentials, with k = N−2 for L₂ and k = N−1 for L₃. -/
structure SmallTerm (μ : Measure X) (ν : Measure Z) (t : Tests m N) (k P A L : ℝ) where
  q : Z → X → ℝ
  g : Z → X → ℝ
  w : Z → X → ℝ
  q_mem : ∀ᵐ z ∂ν, MemLp (q z) 2 μ
  g_mem : ∀ᵐ z ∂ν, MemLp (g z) 2 μ
  rows : ∀ᵐ z ∂ν, MemLp (w z) 2 μ ∧ rowNorm μ (w z) ≤ k * t.ω
  q_outer : MemLp (fun z => rowNorm μ (q z)) 2 ν
  g_outer : MemLp (fun z => rowNorm μ (g z)) 2 ν
  q_sq : ∫ z, rowNorm μ (q z) ^ 2 ∂ν ≤ M N * A
  g_sq : ∫ z, rowNorm μ (g z) ^ 2 ∂ν ≤ P
  centered : |L| ≤ 4 * t.p ^ 2 *
    ((∫ z, ∫ p, |w z p.1| * |g z p.1| * |q z p.2| ∂μ.prod μ ∂ν) +
     (∫ z, ∫ p, |w z p.1| * |q z p.1| * |g z p.2| ∂μ.prod μ ∂ν))

/-- Step 3. Apply the kernel estimate in both orders and then use the gap. -/
theorem SmallTerm.bound [IsFiniteMeasure μ] {A k L : ℝ}
    (s : SmallTerm μ ν t k P A L) (hm : μ.real univ = m) (hk : 0 ≤ k)
    (hP : 0 ≤ P) (hgap : A ≤ T / t.γ) :
    |L| ≤ 8 * k * t.errorScale P T := by
  have hω := t.hω
  have hM := t.M_pos
  have hw := mul_nonneg hk hω.le
  have hq : rowNorm ν (fun z => rowNorm μ (s.q z)) ≤ √(M N * (T / t.γ)) :=
    Real.sqrt_le_sqrt (s.q_sq.trans (mul_le_mul_of_nonneg_left hgap hM.le))
  have hg : rowNorm ν (fun z => rowNorm μ (s.g z)) ≤ √P := Real.sqrt_le_sqrt s.g_sq
  refine s.centered.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (kernel_bound hw s.q_mem s.g_mem s.rows s.q_outer s.g_outer)
    (kernel_bound hw s.g_mem s.q_mem s.rows s.g_outer s.q_outer)) (by positivity)).trans ?_)
  rw [hm]
  have hq' := rowNorm_nonneg ν (fun z => rowNorm μ (s.q z))
  have hg' := rowNorm_nonneg ν (fun z => rowNorm μ (s.g z))
  calc
    _ ≤ 4 * t.p ^ 2 * (k * t.ω * √m * (√(M N * (T / t.γ)) * √P) +
        k * t.ω * √m * (√P * √(M N * (T / t.γ)))) := by gcongr
    _ = _ := by rw [Tests.errorScale, Tests.K, Real.sqrt_mul hP]; ring

/-- Combine the off-diagonal and cross terms with the sign in L = L₁ + L₂ − L₃. -/
lemma small_terms [IsFiniteMeasure μ] {Z' : Type*} [MeasurableSpace Z'] {ν' : Measure Z'}
    {A L L₁ L₂ L₃ : ℝ} (hm : μ.real univ = m) (hP : 0 ≤ P) (hgap : A ≤ T / t.γ)
    (hL : L = L₁ + L₂ - L₃) (s₂ : SmallTerm μ ν t (M N - 1) P A L₂)
    (s₃ : SmallTerm μ ν' t (M N) P A L₃) :
    |L - L₁| ≤ (8 * (M N - 1) + 8 * M N) * t.errorScale P T := by
  rw [show L - L₁ = L₂ - L₃ by rw [hL]; ring, add_mul]
  exact (abs_sub _ _).trans (add_le_add (s₂.bound hm (sub_nonneg.mpr t.one_le_M) hP hgap)
    (s₃.bound hm t.M_pos.le hP hgap))

/-! ### Auxiliary estimates for the earlier one-coordinate averaging argument

These estimates remain available independently of the two-coordinate proof
in `SwapEstimates.of_terms` below. -/

/-- The normalized variance scale for one-coordinate means. -/
def Tests.ε (t : Tests m N) (T : ℝ) : ℝ := √(T / (m * t.γ))

/-- Bound on the change of the interaction term when the conditional vectors are
replaced by their average, one after the other (eight replacements).
The input for each replacement is the kernel estimate with its own pair of
row norms `a i`, `b i` and their product bound.
This step belongs to an earlier version of the proof in the paper. -/
theorem averaging_bound {L L₀ : ℝ} {d a b : Fin 8 → ℝ}
    (he : L - L₀ = ∑ i, d i)
    (hterm : ∀ i, |d i| ≤ 4 * t.p * (M N * t.ω * √m * (a i * b i)))
    (hprod : ∀ i, a i * b i ≤ t.p * √(M N * P) * √m * t.ε T) :
    |L - L₀| ≤ 32 * t.p ^ 2 * M N * √(M N) * t.ω * m * √P * t.ε T := by
  have hp := t.hp
  have hm := t.mass_pos
  have hM := t.M_pos
  have hω := t.hω
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _i : Fin 8, 4 * t.p * (M N * t.ω * √m *
    (t.p * √(M N * P) * √m * t.ε T))) (Finset.sum_le_sum fun i _ => (hterm i).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hprod i) (by positivity))
      (by positivity)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul hM.le]
  push_cast
  apply le_of_eq
  linear_combination 32 * t.p ^ 2 * M N * √(M N) * t.ω * √P * t.ε T * Real.sq_sqrt hm.le

/-- The bound on the main term, for the averaged conditional vector. This step
belongs to an earlier version of the proof in the paper. `D₁` and `D₂` come from
the diagonal and off-diagonal parts of ψ̂ Û, and `S`, `U` are the expectations of ψ̂, Û.
The three product errors carry constants 3, 2 and 2 respectively. -/
theorem product_bound {L₀ A J D₁ D₂ S U : ℝ} (hP : 0 ≤ P)
    (hA : 0 ≤ A) (hA' : A ≤ 1)
    (he : L₀ = 2 * t.c * (A * (D₁ + D₂) - S * U))
    (h₁ : |D₁ - (t.D / m) * J| ≤
      3 * t.p * (t.p * t.ω * √m) * t.ε T * √(M N * P / m))
    (h₂ : |D₂| ≤
      2 * t.p * ((M N - 1) * (t.p * t.ω * √m)) * t.ε T * √(M N * P / m))
    (hS : |S| ≤ 2 * t.p * t.ε T * √(M N * P / m))
    (hU : |U| ≤ M N * (t.p * t.ω * √m)) :
    |L₀ - 2 * t.c * (t.D / m) * A * J| ≤
      10 * t.c * t.p ^ 2 * M N * √(M N) * t.ω * √P * t.ε T := by
  have hp := t.hp
  have hm := t.mass_pos
  have hc := t.hc
  have hM := t.M_pos
  have hω := t.hω
  have hε : 0 ≤ t.ε T := Real.sqrt_nonneg _
  have hA'' := mul_le_of_le_one_left (abs_nonneg (D₁ - t.D / m * J + D₂)) hA'
  have hexp : L₀ - 2 * t.c * (t.D / m) * A * J =
      2 * t.c * (A * (D₁ - t.D / m * J + D₂) - S * U) := by rw [he]; ring
  rw [hexp, abs_mul, abs_of_pos (by positivity : 0 < 2 * t.c)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ 2 * t.c)).trans ?_
  rw [abs_mul, abs_of_nonneg hA, abs_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (hA''.trans ((abs_add_le _ _).trans (add_le_add h₁ h₂)))
    (mul_le_mul hS hU (abs_nonneg _) (by positivity))) (by positivity : 0 ≤ 2 * t.c)).trans ?_
  have hM' : 1 ≤ M N := by
    unfold M
    have h : (2 : ℝ) ≤ N := by exact_mod_cast t.hN
    linarith
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul hM.le]
  have hm' := Real.sqrt_pos.mpr hm
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hM' (by positivity : 0 ≤ t.ε T * √P)]

section product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private lemma cs_norm {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (ha' : ∀ x, 0 ≤ a x) (hb' : ∀ x, 0 ≤ b x) :
    (∫ x, a x * b x ∂μ) ≤ rowNorm μ a * rowNorm μ b := by
  simpa only [abs_of_nonneg (ha' _), abs_of_nonneg (hb' _)] using cs ha hb

/-- An auxiliary one-slice estimate with the measure ρ dx, so `f` here is
the quotient by √ρ. The multiplier `2 p + |r|` is at most `3 p` for a test
bounded by p, and equals `2 p` for a mean-zero test. -/
theorem product_slice {f : X → E} {v : E} {φ : X → ℝ} {p r : ℝ}
    (hf : MemLp f 2 μ) (hv : ∫ x, f x ∂μ = μ.real univ • v)
    (hφ : AEStronglyMeasurable φ μ) (hp : 0 ≤ p) (hb : ∀ᵐ x ∂μ, |φ x| ≤ p)
    (hr : ∫ x, φ x ∂μ = μ.real univ * r) :
    |(∫ x, φ x * ‖f x‖ ^ 2 ∂μ) - r * ∫ x, ‖f x‖ ^ 2 ∂μ| ≤
      (2 * p + |r|) * rowNorm μ (fun x => ‖f x - v‖) * rowNorm μ (fun x => ‖f x‖) := by
  let D := fun x => ‖f x - v‖
  let F := fun x => ‖f x‖
  let V := fun _ : X => ‖v‖
  have hD : MemLp D 2 μ := (hf.sub (memLp_const v)).norm
  have hF : MemLp F 2 μ := hf.norm
  have hV : MemLp V 2 μ := memLp_const _
  have hvar : (∫ x, D x ^ 2 ∂μ) = (∫ x, F x ^ 2 ∂μ) - μ.real univ * ‖v‖ ^ 2 :=
    mean_variance hf hv
  have hd : 0 ≤ ∫ x, D x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hdf : rowNorm μ D ≤ rowNorm μ F :=
    Real.sqrt_le_sqrt (hvar.le.trans (sub_le_self _ (mul_nonneg measureReal_nonneg (sq_nonneg _))))
  have hvf : rowNorm μ V ≤ rowNorm μ F := by
    apply Real.sqrt_le_sqrt
    simp only [V, integral_const, smul_eq_mul]
    linarith
  let H := fun x => φ x * (F x ^ 2 - ‖v‖ ^ 2)
  have h₁ : |∫ x, H x ∂μ| ≤ 2 * p * rowNorm μ D * rowNorm μ F := by
    have ht := ((hD.integrable_mul hF).add (hD.integrable_mul hV)).const_mul p
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ht ?_).trans ?_
    · filter_upwards [hb] with x hx
      simp only [H, F, D, V, Real.norm_eq_abs, abs_mul, Pi.add_apply, Pi.mul_apply]
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
        mul_comm (‖f x‖ + ‖v‖), ← mul_add]
      exact mul_le_mul hx (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
        (by positivity)) (by positivity) hp
    rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (hD.integrable_mul hF) (hD.integrable_mul hV)]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (cs_norm hD hF (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      ((cs_norm hD hV (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hvf (rowNorm_nonneg _ _)))) hp).trans_eq ?_
    ring
  have hb' : ∀ᵐ x ∂μ, ‖φ x‖ ≤ p := by simpa only [Real.norm_eq_abs] using hb
  have he : (∫ x, φ x * ‖f x‖ ^ 2 ∂μ) - r * ∫ x, ‖f x‖ ^ 2 ∂μ =
      (∫ x, H x ∂μ) - r * ∫ x, D x ^ 2 ∂μ := by
    simp only [H, F, mul_sub]
    rw [integral_sub (hf.norm.integrable_sq.bdd_mul hφ hb')
      ((Integrable.of_bound hφ p hb').mul_const _), integral_mul_const, hr, hvar]
    unfold F
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add h₁ le_rfl).trans ?_)
  rw [abs_mul, abs_of_nonneg hd, show (∫ x, D x ^ 2 ∂μ) = rowNorm μ D * rowNorm μ D
    from by rw [← sq]; exact (Real.sq_sqrt hd).symm]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hdf (rowNorm_nonneg _ _)) (abs_nonneg r))).trans_eq
    (by change _ = (2 * p + |r|) * rowNorm μ D * rowNorm μ F; ring)

/-- Integrate the one-slice estimate over the other coordinates, labels and
components. The two squared-norm hypotheses are exactly the bounds obtained
from the gap and Jensen's inequality for one-coordinate means. -/
theorem product_estimate {f : Z → X → E} {v : Z → E} {φ : X → ℝ} {G : Z → ℝ} {p r k : ℝ}
    (hf : ∀ᵐ z ∂ν, MemLp (f z) 2 μ)
    (hv : ∀ᵐ z ∂ν, ∫ x, f z x ∂μ = μ.real univ • v z)
    (hφ : AEStronglyMeasurable φ μ) (hp : 0 ≤ p) (hb : ∀ᵐ x ∂μ, |φ x| ≤ p)
    (hr : ∫ x, φ x ∂μ = μ.real univ * r)
    (hk : 0 ≤ k) (hG : ∀ᵐ z ∂ν, |G z| ≤ k) (hP : 0 ≤ P)
    (hd : MemLp (fun z => rowNorm μ (fun x => ‖f z x - v z‖)) 2 ν)
    (hu : MemLp (fun z => rowNorm μ (fun x => ‖f z x‖)) 2 ν)
    (hd' : ∫ z, rowNorm μ (fun x => ‖f z x - v z‖) ^ 2 ∂ν ≤ M N * t.ε T ^ 2)
    (hu' : ∫ z, rowNorm μ (fun x => ‖f z x‖) ^ 2 ∂ν ≤ P / m) :
    |∫ z, G z * ((∫ x, φ x * ‖f z x‖ ^ 2 ∂μ) - r * ∫ x, ‖f z x‖ ^ 2 ∂μ) ∂ν| ≤
      (2 * p + |r|) * k * t.ε T * √(M N * P / m) := by
  have hm := t.mass_pos
  have hM := t.M_pos
  have he : 0 ≤ t.ε T := Real.sqrt_nonneg _
  have hc : 0 ≤ (2 * p + |r|) * k := by positivity
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hd.integrable_mul hu).const_mul
    ((2 * p + |r|) * k)) ?_).trans ?_
  · filter_upwards [hf,hv,hG] with z ha hv' hg
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul hg (product_slice ha hv' hφ hp hb hr) (abs_nonneg _) hk).trans_eq ?_
    simp only [Pi.mul_apply]
    ring
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (cs_norm hd hu (fun _ => rowNorm_nonneg _ _)
    (fun _ => rowNorm_nonneg _ _)) hc).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hd')
    (Real.sqrt_le_sqrt hu') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hc).trans_eq ?_
  rw [Real.sqrt_mul hM.le, Real.sqrt_sq he, Real.sqrt_div hP,
    Real.sqrt_div (by positivity), Real.sqrt_mul hM.le]
  ring

/-- Auxiliary bounds on the averaged vector, including the
Jensen estimate used for the product error. Here `K` is multiplication by
the square root of the local count of the remaining particles. -/
theorem mean_bounds {f : X → E} {v : E} (K : E →L[ℝ] E)
    (hm : μ.real univ = m) (hf : MemLp f 2 μ)
    (hv : ∫ x, f x ∂μ = μ.real univ • v)
    (hu : ∀ᵐ x ∂μ, ‖f x‖ = 1)
    (hK : ∀ u, ‖K u‖ ^ 2 ≤ M N * ‖u‖ ^ 2)
    (hP : ∫ x, ‖K (f x)‖ ^ 2 ∂μ = P)
    (hgap : ∫ x, ‖f x - v‖ ^ 2 ∂μ ≤ m * t.ε T ^ 2) :
    ‖v‖ ^ 2 ≤ 1 ∧ ‖K v‖ ^ 2 ≤ M N ∧ ‖K v‖ ^ 2 ≤ P / m ∧
    1 - ‖v‖ ^ 2 ≤ t.ε T ^ 2 ∧ P - m * ‖K v‖ ^ 2 ≤ M N * m * t.ε T ^ 2 := by
  have hm' := t.mass_pos
  have hM := t.M_pos
  have hu' : ∫ x, ‖f x‖ ^ 2 ∂μ = m := by
    refine (integral_congr_ae (g := fun _ => (1 : ℝ)) ?_).trans ?_
    · filter_upwards [hu] with x hx
      simp [hx]
    simp [hm]
  have hvar := mean_variance hf hv
  rw [hm, hu'] at hvar
  have hd : 0 ≤ ∫ x, ‖f x - v‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hv' : ‖v‖ ^ 2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ hm'
    linarith
  have hk : ∫ x, K (f x) ∂μ = μ.real univ • K v := by
    rw [K.integral_comp_comm (hf.integrable (by norm_num)), hv, map_smul]
  have hvar' := mean_variance (hf.continuousLinearMap_comp K) hk
  rw [hm, hP] at hvar'
  have hd' : 0 ≤ ∫ x, ‖K (f x) - K v‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine ⟨hv', (hK v).trans (mul_le_of_le_one_right hM.le hv'), ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hm').mpr
    linarith only [hvar', hd']
  · apply le_of_mul_le_mul_left _ hm'
    linarith only [hvar, hgap]
  · rw [← hvar', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hgap hM.le)
    rw [← integral_const_mul]
    have hi : Integrable (fun x => ‖f x - v‖ ^ 2) μ :=
      (hf.sub (memLp_const v)).norm.integrable_sq
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi.const_mul _) ?_
    exact ae_of_all _ fun x => by simpa only [map_sub] using hK (f x - v)

end product
end GCOT.Linear

open scoped ENNReal

namespace GCOT.Linear

variable {d N : ℕ} {μ : Measure (X d)} [IsFiniteMeasure μ] {t : Tests (μ.real univ) N}
    {B : Set (X d)} {w : X d → ℝ≥0∞} {γ : ℝ} {ψ χ : X d → ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : X d → E} {v : E} {A P T : ℝ}

/-- The projected integral for the conditional unit vectors. Its constant
part is evaluated with the actual tests ψ and χ. -/
theorem Realizes.projected_bound {P₀ L₀ : ℝ} (ht : Realizes t B w γ ψ χ)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hf : MemLp f 2 μ) (hv : ∫ x, f x ∂μ = μ.real univ • v)
    (hu : ∀ᵐ x ∂μ, ‖f x‖ = 1) (hA : ∫ x, ‖f x - v‖ ^ 2 ∂μ = A)
    (h₀ : 0 ≤ P₀)
    (hL : L₀ = 2 * (P₀ / μ.real univ ^ 2) *
      ∫ z, projectedWeight μ w ψ χ z * inner ℝ (f z.1) (f z.2) ∂μ.prod μ) :
    |L₀ - t.main * P₀| ≤ 4 * t.K * (A / μ.real univ) * P₀ := by
  obtain ⟨hW,hW',hD⟩ := ht.projected_weight hw hwe
  refine projected_integral_bound rfl t.mass_pos hf hv hA h₀ hW hW' hD ?_
  refine hL.trans (congrArg _ (integral_congr_ae ?_))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
    Measure.quasiMeasurePreserving_snd.ae hu] with z hx hy
  rw [norm_sub_sq_real, hx, hy]
  ring

/-- Assemble the estimates for `thm:exc_linear`. Here f is Υ, v its mean,
F the family of two-coordinate slices, and H the real part of the interaction
form. The hypotheses identify the state integrals, give the gap and the
individual kernel bounds, and supply the stationary swap identity. -/
def SwapEstimates.of_terms {ħ L L₂ L₃ : ℝ} (ht : Realizes t B w γ ψ χ)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hf : MemLp f 2 μ) (hv : ∫ x, f x ∂μ = μ.real univ • v)
    (hu : ∀ᵐ x ∂μ, ‖f x‖ = 1) (hA : ∫ x, ‖f x - v‖ ^ 2 ∂μ = A)
    (hgap : A ≤ T / t.γ)
    {a b u : X d → ℝ} {R₁ R₂ : X d × X d → ℝ}
    (hstationary : L = -(ħ ^ 2) * ((∫ z, R₁ z ∂μ.prod μ) + ∫ z, R₂ z ∂μ.prod μ))
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hu₂ : MemLp u 2 μ)
    (ha' : ∫ x, a x ^ 2 ∂μ ≤ T) (hb' : ∫ x, b x ^ 2 ∂μ ≤ M N * T)
    (hcount : ∀ᵐ x ∂μ, u x ^ 2 ≤ M N) (hP : ∫ x, u x ^ 2 ∂μ = P)
    (hR₁ : ∀ᵐ z ∂μ.prod μ, |R₁ z| ≤
      4 * t.p * √(M N) * (t.g + t.p * t.b) * (|a z.1| * |u z.2|))
    (hR₂ : ∀ᵐ z ∂μ.prod μ, |R₂ z| ≤ 4 * t.p * t.g * (|b z.1| * |u z.2|))
    {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] {ν : Measure Z} {η : Measure Y}
    (s₂ : SmallTerm μ ν t (M N - 1) P A L₂) (s₃ : SmallTerm μ η t (M N) P A L₃)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : V) (Px Pz : V →L[ℝ] V) (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hx : ∀ a b, inner ℝ (a - Px a) (Px b) = 0)
    (hz : ∀ a b, inner ℝ (a - Pz a) (Pz b) = 0)
    (hcomm : Function.Commute Px Pz)
    (hF : ‖F‖ ^ 2 = P) (hxF : ‖F - Px F‖ ^ 2 ≤ M N * A)
    (hzF : ‖F - Pz F‖ ^ 2 ≤ M N * A)
    (hH : ∀ a b, |H a b| ≤ 4 * t.K * ‖a‖ * ‖b‖)
    (hL : L = H F F + L₂ - L₃)
    (hL₀ : let F₀ := Px (Pz F)
      H F₀ F₀ = 2 * (‖F₀‖ ^ 2 / μ.real univ ^ 2) *
        ∫ z, projectedWeight μ w ψ χ z * inner ℝ (f z.1) (f z.2) ∂μ.prod μ) :
    SwapEstimates t ħ P T := by
  let F₀ := Px (Pz F)
  have hP' : 0 ≤ P := (sq_nonneg _).trans_eq hF
  have hmass : (∫ x, ‖f x‖ ^ 2 ∂μ) = μ.real univ := by
    refine (integral_congr_ae (g := fun _ => (1 : ℝ)) ?_).trans (by simp)
    filter_upwards [hu] with x hx
    simp [hx]
  have hle : A ≤ μ.real univ := by
    rw [← hA, mean_variance hf hv, hmass]
    exact sub_le_self _ (mul_nonneg measureReal_nonneg (sq_nonneg _))
  have hpair : P ≤ M N * μ.real univ := by
    rw [← hP]
    refine (integral_mono_ae hu₂.integrable_sq (integrable_const _) hcount).trans_eq ?_
    rw [integral_const, smul_eq_mul, mul_comm]
  obtain ⟨hsplit,hrem⟩ := projection_bounds Px Pz hx hz hcomm F
  have hK := t.K_pos
  have hreplace := bilinear_projection_bound H (by positivity : 0 ≤ 4 * t.K) hH hsplit
  rw [hF, show 2 * (4 * t.K) = 8 * t.K by ring] at hreplace
  exact {
    L := L
    R := (∫ z, R₁ z ∂μ.prod μ) + ∫ z, R₂ z ∂μ.prod μ
    L₁ := H F F
    L₀ := H F₀ F₀
    A := A
    P₀ := ‖F₀‖ ^ 2
    P₁ := ‖F - F₀‖ ^ 2
    stationarity := hstationary
    kinetic := kinetic_bound rfl hP' ha hb hu₂ ha' hb' hP.le hR₁ hR₂
    small := small_terms rfl hP' hgap hL s₂ s₃
    A_nonneg := (integral_nonneg fun _ => sq_nonneg _).trans_eq hA
    A_le := hle
    gap := hgap
    P₀_nonneg := sq_nonneg _
    P₁_nonneg := sq_nonneg _
    pair_split := hsplit.trans hF
    pair_le := hpair
    remainder := hrem.trans ((add_le_add hxF hzF).trans_eq (by ring))
    projection := hreplace
    projected := ht.projected_bound hw hwe hf hv hu hA (sq_nonneg _) hL₀
    interaction := ht.interaction_bound hw hwe
  }

end GCOT.Linear
end
