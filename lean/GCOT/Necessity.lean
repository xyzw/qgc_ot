import GCOT.NecTubes
import GCOT.Minimizers

/-!
# `thm:necessity`: the necessity of the quantum correction

For every `ħ > 0` and every `M` there are minimizers for the Coulomb cost with the support `{1,N}` where `N ≥ M`, for bosons and for fermions.
-/

open MeasureTheory Filter Topology Set Laplacian
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

/-- The choice of the constants. The constant `P` does not depend on the dimension. -/
theorem nec_choice : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (q : ℕ) (_ : Fin q) (s : Stat) (ħ : ℝ), 0 < ħ → ∀ M : ℕ, 2 ≤ M →
    ∃ N : ℕ, M ≤ N ∧ ∃ (C₁ : Comp d q s 1) (CN : Comp d q s N), C₁.trace = 1 ∧ CN.trace = 1 ∧ NecOpt ħ C₁ CN ∧
      coulD CN.dens C₁.dens ≠ ∞ ∧ ħ * √(((N : ℝ) + 1) * (coulD CN.dens C₁.dens).toReal) ≤ C₀ * ((N : ℝ) - 1) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_stp_bound
  set I₀ : ℝ := mutI.toReal with hI₀
  have hI : 0 ≤ I₀ := ENNReal.toReal_nonneg
  set CH : ℝ := 256 * (64 * I₀ + 2) with hCH
  have hCH0 : 512 ≤ CH := by rw [hCH]; linarith
  set P : ℝ := CH * (4 * K + 1) with hP
  have hP0 : 512 ≤ P := by rw [hP]; nlinarith
  refine ⟨√(96 * CH * P ^ 3), Real.sqrt_pos.2 (by positivity), fun d _ hd q σ₀ s ħ hħ M hM => ?_⟩
  set L : ℕ := M * ⌈P⌉₊ with hL
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hLP : P * M ≤ L := by
    rw [hL]; push_cast; rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil P) (by linarith)
  have hL1 : P ≤ L := by nlinarith
  have hL0 : (0 : ℝ) < L := by linarith
  set H : ℝ := CH * L with hH
  have hH16 : 16 ≤ H := by rw [hH]; nlinarith
  have hH0 : 0 < H := by linarith
  set ℓ : ℝ := ħ ^ 2 / H with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hH2 : ħ ^ 2 = H * ℓ := by rw [hℓ]; field_simp
  set a : ℝ := (8 / H) ^ 4 with ha
  have ha0 : 0 < a := by positivity
  have hh : 8 / H ≤ 1 / 2 := by rw [div_le_iff₀ hH0]; linarith
  have ha16 : a ≤ 1 / 16 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ 8 / H) hh 4
    rw [ha]; norm_num at this ⊢; exact this
  have ha4 : a ^ (1 / 4 : ℝ) = 8 / H := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hHa : H * a ^ (1 / 4 : ℝ) / 8 = 1 := by rw [ha4]; field_simp
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set w : ℝ := a / (8 * L) / d with hw
  have hw0 : 0 < w := by positivity
  obtain ⟨b, g, U⟩ := exists_utube d ha0 ha16 hw0 hK0 hK
  set i1 : Fin d := ⟨1, by omega⟩ with hi1
  have h01 : i1 ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp [hi1] at this
  choose R hR using fun i : Fin L => exists_rot i1 h01 ((i : ℝ) / L)
  have T : Tubes d a w K ℓ L b g i1 R := ⟨U, ha0, by linarith, hw0, hℓ0, by rw [hw]; field_simp; exact le_rfl, h01, hR⟩
  have D := T.necData hħ hH0 hH2 hHa hK0
  obtain ⟨C, c1, c2, c3, c4⟩ := T.trial s σ₀ (ħ := ħ) hHa
  have e1 : H * (4 * K + 1) / ℓ = P * L / ℓ := by rw [hH, hP]; ring
  have hΛ : H * (4 * K + 1) / ℓ ≤ L ^ 2 / ℓ := by
    rw [e1]; refine div_le_div_of_nonneg_right ?_ hℓ0.le; nlinarith
  have hE : C.eV ħ (potW ħ (sumB ℓ b R)) < -(L ^ 2 / ℓ) := by
    refine lt_of_le_of_lt c4 ?_
    have h1 : -((L : ℝ) * (H / (256 * ℓ))) + 64 * I₀ * L ^ 2 / ℓ = -(2 * (L ^ 2 / ℓ)) := by
      rw [hH, hCH]; field_simp; ring
    rw [h1]
    have : 0 < (L : ℝ) ^ 2 / ℓ := by positivity
    linarith
  obtain ⟨N, C₁, CN, n1, n2, n3, n4, n5⟩ := nec_abstract D (by positivity) σ₀ hΛ ⟨L, C, c1, c2, c3, hE⟩
  have hLN : (L : ℝ) < P * N := by
    rw [e1, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hℓ0] at n1
    have h1 : (L : ℝ) * L < L * (P * N) := by nlinarith
    exact lt_of_mul_lt_mul_left h1 hL0.le
  have hMN : (M : ℝ) < N := lt_of_mul_lt_mul_left (lt_of_le_of_lt hLP hLN) (by linarith)
  have hDf : coulD CN.dens C₁.dens ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top n4
  refine ⟨N, by exact_mod_cast hMN.le, C₁, CN, n2, n3, n5, hDf, ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by linarith
  set Q : ℝ := (coulD CN.dens C₁.dens).toReal with hQ
  have hQ0 : 0 ≤ Q := ENNReal.toReal_nonneg
  have hQ1 : Q ≤ 4 * (H * (4 * K + 1) / ℓ) * N := ENNReal.toReal_le_of_le_ofReal (by positivity) n4
  have hQ2 : ħ ^ 2 * Q ≤ 4 * CH * P ^ 3 * N ^ 3 := by
    calc ħ ^ 2 * Q ≤ ħ ^ 2 * (4 * (H * (4 * K + 1) / ℓ) * N) := mul_le_mul_of_nonneg_left hQ1 (sq_nonneg _)
      _ = 4 * CH * P * N * L ^ 2 := by rw [hH2, e1, hH]; field_simp
      _ ≤ 4 * CH * P * N * (P * N) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0.le hLN.le 2) (by positivity)
      _ = _ := by ring
  have h1 : ħ * √((N + 1) * Q) = √(ħ ^ 2 * ((N + 1) * Q)) := by rw [Real.sqrt_mul (sq_nonneg ħ), Real.sqrt_sq hħ.le]
  have h2 : √(96 * CH * P ^ 3) * ((N : ℝ) - 1) ^ 2 = √(96 * CH * P ^ 3 * (((N : ℝ) - 1) ^ 2) ^ 2) := by
    rw [Real.sqrt_mul (x := 96 * CH * P ^ 3) (by positivity), Real.sqrt_sq (sq_nonneg _)]
  rw [h1, h2]
  refine Real.sqrt_le_sqrt ?_
  have h3 : (N : ℝ) + 1 ≤ 3 * (N - 1) := by linarith
  have h4 : (N : ℝ) ^ 3 ≤ (2 * (N - 1)) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h5 : 0 ≤ (N : ℝ) - 1 := by linarith
  calc ħ ^ 2 * (((N : ℝ) + 1) * Q) = (N + 1) * (ħ ^ 2 * Q) := by ring
    _ ≤ (3 * (N - 1)) * (4 * CH * P ^ 3 * N ^ 3) := mul_le_mul h3 hQ2 (by positivity) (by positivity)
    _ ≤ (3 * (N - 1)) * (4 * CH * P ^ 3 * (2 * (N - 1)) ^ 3) := by gcongr
    _ = _ := by ring

/-! ### The statements of the paper -/

section statements

variable {d q N : ℕ} {s : Stat}

/-- The normalized densities of the mixture. -/
lemma GC.two_ndens {t : ℝ≥0} (h0 : 0 < t) (ht : t < 1) (hN2 : N ≠ 1) {C₁ : Comp d q s 1} {CN : Comp d q s N} (h1 : C₁.trace = 1) (hN : CN.trace = 1) :
    (GC.two t C₁ CN).ndens 1 = C₁.dens ∧ (GC.two t C₁ CN).ndens N = CN.dens := by
  have e : ∀ n, (GC.two t C₁ CN n).dens = t • (GC.single 1 C₁ n).dens + (1 - t) • (GC.single N CN n).dens := fun n => by
    show (((GC.single 1 C₁) n).smul t |>.add (((GC.single N CN) n).smul (1 - t))).dens = _
    rw [Comp.dens_add, Comp.dens_smul, Comp.dens_smul]
  have ht0 : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 h0.ne'
  have ht1 : ((1 - t : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (tsub_pos_of_lt ht).ne'
  constructor
  · unfold GC.ndens
    rw [GC.two_trace, e, GC.single_same, GC.single_ne hN2.symm, Comp.dens_zero, ite_eq_left rfl, ite_eq_right hN2.symm, h1, mul_one, mul_zero, add_zero,
      smul_zero, add_zero]
    show (t : ℝ≥0∞)⁻¹ • ((t : ℝ≥0∞) • C₁.dens) = _
    rw [smul_smul, ENNReal.inv_mul_cancel ht0 ENNReal.coe_ne_top, one_smul]
  · unfold GC.ndens
    rw [GC.two_trace, e, GC.single_same, GC.single_ne hN2, Comp.dens_zero, ite_eq_left rfl, ite_eq_right hN2, hN, mul_one, mul_zero, zero_add,
      smul_zero, zero_add]
    show ((1 - t : ℝ≥0) : ℝ≥0∞)⁻¹ • (((1 - t : ℝ≥0) : ℝ≥0∞) • CN.dens) = _
    rw [smul_smul, ENNReal.inv_mul_cancel ht1 ENNReal.coe_ne_top, one_smul]

/-- **`thm:necessity`**, for bosons and fermions with any number `q ≥ 1` of spin states. The constant `C₀` does not even depend on `d`. -/
theorem necessity : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ q : ℕ, 1 ≤ q → ∀ (s : Stat) (ħ : ℝ), 0 < ħ → ∀ M : ℕ, 2 ≤ M →
    ∃ N : ℕ, M ≤ N ∧ ∃ (C₁ : Comp d q s 1) (CN : Comp d q s N), C₁.trace = 1 ∧ CN.trace = 1 ∧
      (∀ t : ℝ≥0, 0 < t → t < 1 →
        -- (i)
        ((∃ f, SqrtDens f (GC.two t C₁ CN).dens) ∧ (GC.two t C₁ CN).IsMinimizer ħ coul ∧ (GC.two t C₁ CN).supp = {1, N}) ∧
        -- (ii)
        (∀ Γ : GC d q s, Γ.IsMinimizer ħ coul → Γ.dens = t • C₁.dens + (1 - t) • CN.dens →
          (Γ 1).trace = t ∧ (∃ n, N ≤ n ∧ n ∈ Γ.supp) ∧
          (t : ℝ) * (1 - t) * ((N : ℝ) - 1) ^ 2 ≤ ∑' n : ℕ, (Γ n).trace.toReal * ((n : ℝ) - (Γ.dens univ).toReal) ^ 2)) ∧
      -- (iii)
      coulD CN.dens C₁.dens ≠ ∞ ∧ ħ * √(((N : ℝ) + 1) * (coulD CN.dens C₁.dens).toReal) ≤ C₀ * ((N : ℝ) - 1) ^ 2 := by
  obtain ⟨C₀, h0, h⟩ := nec_choice
  refine ⟨C₀, h0, fun d _ hd q hq s ħ hħ M hM => ?_⟩
  obtain ⟨N, hN, C₁, CN, h1, h2, h3, h4, h5⟩ := h d hd q ⟨0, hq⟩ s ħ hħ M hM
  refine ⟨N, hN, C₁, CN, h1, h2, fun t ht0 ht1 => ?_, h4, h5⟩
  obtain ⟨-, a2, a3, a4, -, a6⟩ := h3 t ht0 ht1
  refine ⟨⟨a4, a2, a3⟩, fun Γ hΓ hd' => ?_⟩
  obtain ⟨b1, b2, b3⟩ := a6 Γ hΓ (hd'.trans GC.two_dens.symm)
  exact ⟨b1, b2, b3 (coulomb_variance hd hħ hΓ).1⟩

/-- The mass of the mixture. -/
lemma two_mass {t : ℝ≥0} (ht : t < 1) {C₁ : Comp d q s 1} {CN : Comp d q s N} (h1 : C₁.trace = 1) (hN : CN.trace = 1) :
    ((GC.two t C₁ CN).dens univ).toReal = t + (1 - t) * N := by
  have e : (GC.two t C₁ CN).dens univ = t * C₁.dens univ + (1 - t : ℝ≥0) * CN.dens univ := by
    rw [GC.two_dens]; rfl
  rw [e, C₁.dens_univ, CN.dens_univ, h1, hN]
  have h3 : ((1 - t : ℝ≥0) : ℝ≥0∞) * (N * 1) ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)
  have h4 : ((1 - t : ℝ≥0) : ℝ≥0∞).toReal = 1 - t := by rw [ENNReal.coe_toReal, NNReal.coe_sub ht.le, NNReal.coe_one]
  have h5 : (((1 - t : ℝ≥0) : ℝ≥0∞) * (N * 1)).toReal = (1 - t) * N := by rw [ENNReal.toReal_mul, h4]; simp
  rw [ENNReal.toReal_add (by simp) h3, h5]
  simp

/-- **`cor:necessity` (a)**: the order of the quantum correction in `thm:support_Coulomb_quantum` (i) is optimal. -/
theorem necessity_a : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ q : ℕ, 1 ≤ q → ∀ (s : Stat) (ħ : ℝ), 0 < ħ → ∀ ε a : ℝ, ε < 1 / C₀ → 0 < a →
    ∃ Γ : GC d q s, Γ.IsMinimizer ħ coul ∧ ∃ N ∈ Γ.supp, ∃ K ∈ Γ.supp,
      a * ((N : ℝ) + K) + ε * ħ * √(((N : ℝ) + K) * (coulD (Γ.ndens N) (Γ.ndens K)).toReal) < ((N : ℝ) - K) ^ 2 := by
  obtain ⟨C₀, h0, h⟩ := nec_choice
  refine ⟨C₀, h0, fun d _ hd q hq s ħ hħ ε a hε ha => ?_⟩
  -- a positive number `ε'` such that `ε ≤ ε' < 1/C₀`
  set ε' : ℝ := max ε 0 with hε'
  have e0 : 0 ≤ ε' := le_max_right _ _
  have e1 : ε' * C₀ < 1 := by
    rw [← lt_div_iff₀ h0]; exact max_lt hε (by positivity)
  set c : ℝ := 1 - ε' * C₀ with hc
  have hc0 : 0 < c := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (3 * a / c + 1)
  obtain ⟨N, hN, C₁, CN, h1, h2, h3, h4, h5⟩ := h d hd q ⟨0, hq⟩ s ħ hħ (max M 2) (le_max_right _ _)
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNM : (M : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have ht0 : (0 : ℝ≥0) < 1 / 2 := by positivity
  have ht1 : (1 / 2 : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  obtain ⟨-, a2, a3, -, -, -⟩ := h3 (1 / 2) ht0 ht1
  obtain ⟨d1, d2⟩ := GC.two_ndens ht0 ht1 (by omega : N ≠ 1) h1 h2
  refine ⟨_, a2, N, by rw [a3]; simp, 1, by rw [a3]; simp, ?_⟩
  rw [d1, d2, Nat.cast_one]
  set S := √(((N : ℝ) + 1) * (coulD CN.dens C₁.dens).toReal) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have k1 : ε * ħ * S ≤ ε' * (C₀ * ((N : ℝ) - 1) ^ 2) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left ε 0) (by positivity)).trans (mul_le_mul_of_nonneg_left h5 e0)
  have k2 : 3 * a < c * ((N : ℝ) - 1) := by
    have : 3 * a / c < (N : ℝ) - 1 := by linarith
    rw [div_lt_iff₀ hc0] at this
    linarith
  have k3 : a * ((N : ℝ) + 1) ≤ 3 * a * (N - 1) := by nlinarith
  have k4 : 3 * a * ((N : ℝ) - 1) < c * (N - 1) * (N - 1) := mul_lt_mul_of_pos_right k2 (by linarith)
  have k5 : c * ((N : ℝ) - 1) * (N - 1) = (N - 1) ^ 2 - ε' * (C₀ * (N - 1) ^ 2) := by rw [hc]; ring
  linarith

/-- **`cor:necessity` (a)**, the last assertion: the classical inequality is not valid, for any constant. -/
theorem necessity_a' {d : ℕ} [NeZero d] (hd : 2 ≤ d) {q : ℕ} (hq : 1 ≤ q) (s : Stat) {ħ : ℝ} (hħ : 0 < ħ) {a : ℝ} (ha : 0 < a) :
    ∃ Γ : GC d q s, Γ.IsMinimizer ħ coul ∧ ∃ N ∈ Γ.supp, ∃ K ∈ Γ.supp, a * ((N : ℝ) + K) < ((N : ℝ) - K) ^ 2 := by
  obtain ⟨C₀, h0, h⟩ := necessity_a
  obtain ⟨Γ, h1, N, hN, K, hK, h2⟩ := h d hd q hq s ħ hħ 0 a (by positivity) ha
  exact ⟨Γ, h1, N, hN, K, hK, by simpa using h2⟩

/-- **`cor:necessity` (b)**: densities of arbitrarily large mass `λ` for which the variance of the number of particles is at least `(λ-1)²`
in every minimizer. -/
theorem necessity_b {d : ℕ} [NeZero d] (hd : 2 ≤ d) {q : ℕ} (hq : 1 ≤ q) (s : Stat) {ħ : ℝ} (hħ : 0 < ħ) (Λ : ℝ) :
    ∃ ρ : Measure (X d), ρ univ ≠ ∞ ∧ Λ ≤ (ρ univ).toReal ∧ (∃ f, SqrtDens f ρ) ∧ (∃ Γ : GC d q s, Γ.IsMinimizer ħ coul ∧ Γ.dens = ρ) ∧
      ∀ Γ : GC d q s, Γ.IsMinimizer ħ coul → Γ.dens = ρ →
        ((ρ univ).toReal - 1) ^ 2 ≤ ∑' n : ℕ, (Γ n).trace.toReal * ((n : ℝ) - (ρ univ).toReal) ^ 2 := by
  obtain ⟨C₀, h0, h⟩ := nec_choice
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * Λ)
  obtain ⟨N, hN, C₁, CN, h1, h2, h3, -, -⟩ := h d hd q ⟨0, hq⟩ s ħ hħ (max M 2) (le_max_right _ _)
  have hNM : (M : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have ht0 : (0 : ℝ≥0) < 1 / 2 := by positivity
  have ht1 : (1 / 2 : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  obtain ⟨-, a2, -, a4, -, a6⟩ := h3 (1 / 2) ht0 ht1
  have hm := two_mass ht1 h1 h2
  push_cast at hm
  refine ⟨(GC.two (1 / 2) C₁ CN).dens, a2.dens_fin, ?_, a4, ⟨_, a2, rfl⟩, fun Γ hΓ hd' => ?_⟩
  · rw [hm]; linarith
  · have b := (a6 Γ hΓ hd').2.2 (coulomb_variance hd hħ hΓ).1
    rw [hd', hm] at b
    rw [hm]
    push_cast at b
    refine le_trans (le_of_eq ?_) b
    ring

/-- At any prescribed mean `μ > 1`, a Coulomb minimizer can have support `{1, N}`
for arbitrarily large `N`. Every minimizer at its density has variance at least
`(μ - 1) (N - μ)` and occupies both sector `1` and some sector `n ≥ N`. -/
theorem necessity_fixed_mean {d : ℕ} [NeZero d] (hd : 2 ≤ d) {q : ℕ} (hq : 1 ≤ q)
    (s : Stat) {ħ : ℝ} (hħ : 0 < ħ) {μ : ℝ} (hμ : 1 < μ) (n₀ : ℕ) :
    ∃ N : ℕ, n₀ ≤ N ∧ μ < N ∧ ∃ ρ : Measure (X d), ρ univ = ENNReal.ofReal μ ∧
      (∃ f, SqrtDens f ρ) ∧ (∃ Γ : GC d q s, Γ.IsMinimizer ħ coul ∧ Γ.dens = ρ ∧ Γ.supp = {1, N}) ∧
      ∀ Γ : GC d q s, Γ.IsMinimizer ħ coul → Γ.dens = ρ →
        1 ∈ Γ.supp ∧ (∃ n, N ≤ n ∧ n ∈ Γ.supp) ∧
        (μ - 1) * (N - μ) ≤ ∑' n : ℕ, (Γ n).trace.toReal * ((n : ℝ) - μ) ^ 2 := by
  obtain ⟨C₀, -, h⟩ := nec_choice
  obtain ⟨M, hM⟩ := exists_nat_gt μ
  have hM1 : 1 < M := by exact_mod_cast hμ.trans hM
  obtain ⟨N, hN, C₁, CN, h1, h2, h3, -, -⟩ := h d hd q ⟨0, hq⟩ s ħ hħ (max n₀ M) (by omega)
  have hμN : μ < N := hM.trans_le (by exact_mod_cast (le_max_right _ _).trans hN)
  have hden : 0 < (N : ℝ) - 1 := sub_pos.mpr (hμ.trans hμN)
  let t : ℝ≥0 := ⟨((N : ℝ) - μ) / (N - 1), div_nonneg (sub_nonneg.mpr hμN.le) hden.le⟩
  have htr : (t : ℝ) = ((N : ℝ) - μ) / (N - 1) := rfl
  have ht0 : 0 < t := by
    rw [← NNReal.coe_pos, htr]; exact div_pos (sub_pos.mpr hμN) hden
  have ht1 : t < 1 := by
    rw [← NNReal.coe_lt_coe, htr, NNReal.coe_one, div_lt_one hden]; linarith
  obtain ⟨-, a2, a3, a4, -, a6⟩ := h3 t ht0 ht1
  have hm : ((GC.two t C₁ CN).dens univ).toReal = μ := by
    rw [two_mass ht1 h1 h2, htr]; field_simp; ring
  refine ⟨N, (le_max_left _ _).trans hN, hμN, (GC.two t C₁ CN).dens, ?_, a4,
    ⟨_, a2, rfl, a3⟩, fun Γ hΓ hd' => ?_⟩
  · rw [← ENNReal.ofReal_toReal a2.dens_fin, hm]
  · obtain ⟨b1, b2, b3⟩ := a6 Γ hΓ hd'
    refine ⟨?_, b2, ?_⟩
    · show (Γ 1).trace ≠ 0
      rw [b1]; exact ENNReal.coe_ne_zero.2 ht0.ne'
    · have hv := b3 (coulomb_variance hd hħ hΓ).1
      rw [hd', hm, htr] at hv
      refine le_trans (le_of_eq ?_) hv
      field_simp
      ring

/-- **`cor:necessity` (c)**: densities of mass `2` such that every minimizer has `1` and some `n ≥ n₀` in its support. -/
theorem necessity_c {d : ℕ} [NeZero d] (hd : 2 ≤ d) {q : ℕ} (hq : 1 ≤ q) (s : Stat) {ħ : ℝ} (hħ : 0 < ħ) (n₀ : ℕ) :
    ∃ ρ : Measure (X d), ρ univ = 2 ∧ (∃ f, SqrtDens f ρ) ∧ (∃ Γ : GC d q s, Γ.IsMinimizer ħ coul ∧ Γ.dens = ρ) ∧
      ∀ Γ : GC d q s, Γ.IsMinimizer ħ coul → Γ.dens = ρ → 1 ∈ Γ.supp ∧ ∃ n, n₀ ≤ n ∧ n ∈ Γ.supp := by
  obtain ⟨N, hN, -, ρ, hm, hf, ⟨Γ, hΓ, hdens, -⟩, hall⟩ :=
    necessity_fixed_mean hd hq s hħ (by norm_num : (1 : ℝ) < 2) n₀
  refine ⟨ρ, by simpa using hm, hf, ⟨Γ, hΓ, hdens⟩, fun Λ hΛ hρ => ?_⟩
  obtain ⟨h1, ⟨n, hn, hs⟩, -⟩ := hall Λ hΛ hρ
  exact ⟨h1, n, hN.trans hn, hs⟩

end statements

end GCOT
