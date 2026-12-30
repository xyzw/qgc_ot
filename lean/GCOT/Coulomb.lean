import GCOT.Sphere
import GCOT.Hardy

/-!
# The support of minimizers for the Coulomb cost

`thm:support_Coulomb_quantum` and `eq:support_rho`. Everything is deduced from the exchange
inequality `GC.ExchangeBound ħ coul 1`, for both statistics; the versions for minimizers are stated
at the end.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### Elementary lemmas on real numbers -/

/-- Optimization over `s`. -/
lemma le_two_sqrt_of_forall {A D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h : ∀ s : ℝ, 0 < s → A ≤ s * D + E / s) : A ≤ 2 * √(D * E) := by
  have h1 : ∀ ε : ℝ, 0 < ε → A ≤ 2 * √((D + ε) * (E + ε)) := by
    intro ε hε
    have a1 : 0 < √(D + ε) := Real.sqrt_pos.2 (by linarith)
    have a2 : 0 < √(E + ε) := Real.sqrt_pos.2 (by linarith)
    have b1 : √(D + ε) ^ 2 = D + ε := Real.sq_sqrt (by linarith)
    have b2 : √(E + ε) ^ 2 = E + ε := Real.sq_sqrt (by linarith)
    have h2 := h (√(E + ε) / √(D + ε)) (by positivity)
    rw [Real.sqrt_mul (by linarith)]
    refine h2.trans ?_
    have e1 : √(E + ε) / √(D + ε) * D ≤ √(E + ε) / √(D + ε) * √(D + ε) ^ 2 := by
      rw [b1]; gcongr; linarith
    have e2 : E / (√(E + ε) / √(D + ε)) ≤ √(E + ε) ^ 2 / (√(E + ε) / √(D + ε)) := by
      rw [b2]; gcongr; linarith
    refine (add_le_add e1 e2).trans (le_of_eq ?_)
    field_simp
    ring
  have h3 : Tendsto (fun ε : ℝ => 2 * √((D + ε) * (E + ε))) (𝓝[>] 0) (𝓝 (2 * √(D * E))) := by
    have : Continuous fun ε : ℝ => 2 * √((D + ε) * (E + ε)) := by fun_prop
    have h4 := this.tendsto 0
    simp only [add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h3 (by filter_upwards [self_mem_nhdsWithin] with ε hε using h1 ε hε)

/-- The solution of the quadratic inequality `(N - K)² ≤ a (N + K)`. -/
lemma abs_le_of_sq_le {N K a : ℝ} (h : (N - K) ^ 2 ≤ a * (N + K)) :
    |N - (K + a / 2)| ≤ 1 / 2 * √(a ^ 2 + 8 * a * K) := by
  have h1 : (2 * (N - (K + a / 2))) ^ 2 ≤ a ^ 2 + 8 * a * K := by nlinarith
  have h2 := Real.abs_le_sqrt h1
  rw [abs_mul, abs_two] at h2
  linarith

lemma natCast_mul_pred (n : ℕ) :
    (n * (n - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) * (n - 1)) := by
  rcases n with _ | n
  · simp
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    congr 1
    rw [Nat.add_sub_cancel, ← ENNReal.ofReal_natCast]
    congr 1; push_cast; ring

lemma mul_pred_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * (n - 1) := by
  rcases n with _ | n
  · simp
  · push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

variable {d q : ℕ} {σ : Stat}

/-! ### The inequality for pairs -/

lemma ae_ne_zero [NeZero d] : ∀ᵐ x : X d, x ≠ 0 := by
  have : Nonempty (Fin d) := ⟨0⟩
  exact compl_mem_ae_iff.2 (measure_singleton (0 : X d))

lemma Comp.pair_ae_ne [NeZero d] {n : ℕ} (D : Comp d q σ n) : ∀ᵐ p ∂D.pair, p.1 - p.2 ≠ 0 :=
  D.pair_ac.ae_le ((quasiMeasurePreserving_sub (volume : Measure (X d)) volume).ae ae_ne_zero)

lemma GC.npair_ae_ne [NeZero d] (Γ : GC d q σ) (n : ℕ) : ∀ᵐ p ∂(Γ.npair n), p.1 - p.2 ≠ 0 :=
  Measure.ae_smul_measure (Γ n).pair_ae_ne _

lemma coul_mul_norm [NeZero d] {z : X d} (hz : z ≠ 0) :
    coul z * ENNReal.ofReal (cd d * ‖z‖) = ENNReal.ofReal (cd d) := by
  unfold coul
  rw [ENNReal.ofReal_mul cd_nonneg, ofReal_norm, mul_left_comm,
    ENNReal.inv_mul_cancel (by simpa using hz) (by simp), mul_one]

lemma coul_mul_norm_add_le [NeZero d] (z : X d) {s : ℝ} (hs : 0 ≤ s) :
    coul z * ENNReal.ofReal (cd d * ‖z‖ + s) ≤ ENNReal.ofReal (cd d) + ENNReal.ofReal s * coul z := by
  rw [ENNReal.ofReal_add (mul_nonneg cd_nonneg (norm_nonneg _)) hs, mul_add,
    mul_comm (coul z) (ENNReal.ofReal s)]
  gcongr
  by_cases hz : z = 0
  · simp [hz]
  · exact (coul_mul_norm hz).le

/-- The inequality `eq:before_optim_s`, before optimizing over `s`. -/
theorem GC.ExchangeBound.coulomb_pairs [NeZero d] {ħ : ℝ} {Γ : GC d q σ}
    (hex : Γ.ExchangeBound ħ coul 1) {N K : ℕ} (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp)
    {s : ℝ} (hs : 0 < s) :
    2⁻¹ * (ENNReal.ofReal (cd d) * (N * (N - 1 : ℕ) + K * (K - 1 : ℕ)))
      ≤ ENNReal.ofReal (cd d) * (N * K) + ENNReal.ofReal s * coulD (Γ.ndens N) (Γ.ndens K)
        + ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal (1 / (2 * s)) * (N + K)) := by
  have hfN : IsFiniteMeasure (Γ.ndens N) := ⟨by
    rw [GC.ndens_univ hN]; exact ENNReal.natCast_lt_top _⟩
  have hfK : IsFiniteMeasure (Γ.ndens K) := ⟨by
    rw [GC.ndens_univ hK]; exact ENNReal.natCast_lt_top _⟩
  have key := GC.ExchangeBound.averaged measurable_coul ENNReal.one_ne_top hex hN hK hs
  rw [one_mul] at key
  have e1 : ∫⁻ p, coul (p.1 - p.2) * ENNReal.ofReal (cd d * ‖p.1 - p.2‖)
      ∂(Γ.npair N + Γ.npair K)
      = ENNReal.ofReal (cd d) * (N * (N - 1 : ℕ) + K * (K - 1 : ℕ)) := by
    have h1 : ∀ᵐ p ∂(Γ.npair N + Γ.npair K),
        coul (p.1 - p.2) * ENNReal.ofReal (cd d * ‖p.1 - p.2‖) = ENNReal.ofReal (cd d) := by
      rw [ae_add_measure_iff]
      exact ⟨by filter_upwards [Γ.npair_ae_ne N] with p hp using coul_mul_norm hp,
        by filter_upwards [Γ.npair_ae_ne K] with p hp using coul_mul_norm hp⟩
    rw [lintegral_congr_ae h1, lintegral_const, add_apply, GC.npair_univ hN, GC.npair_univ hK]
  rw [e1] at key
  refine key.trans ?_
  gcongr
  have hmc : Measurable fun p : X d × X d => coul (p.1 - p.2) :=
    measurable_coul.comp (measurable_fst.sub measurable_snd)
  calc _ ≤ ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (cd d) + ENNReal.ofReal s * coul (x - y))
        ∂(Γ.ndens K) ∂(Γ.ndens N) := by
        gcongr with x y
        exact coul_mul_norm_add_le _ hs.le
    _ = ∫⁻ x, (ENNReal.ofReal (cd d) * K + ENNReal.ofReal s * ∫⁻ y, coul (x - y) ∂(Γ.ndens K))
        ∂(Γ.ndens N) := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_add_left measurable_const, lintegral_const, GC.ndens_univ hK,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, GC.ndens_univ hN,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        unfold coulD
        ring

/-- The same inequality for real numbers. -/
lemma GC.ExchangeBound.coulomb_pairs_real [NeZero d] {ħ : ℝ} {Γ : GC d q σ}
    (hex : Γ.ExchangeBound ħ coul 1) {N K : ℕ} (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp)
    (hD : coulD (Γ.ndens N) (Γ.ndens K) ≠ ∞) {s : ℝ} (hs : 0 < s) :
    cd d / 2 * ((N : ℝ) * (N - 1) + K * (K - 1))
      ≤ cd d * (N * K) + s * (coulD (Γ.ndens N) (Γ.ndens K)).toReal
        + ħ ^ 2 * (N + K) / (2 * s) := by
  have key := hex.coulomb_pairs hN hK hs
  set D := coulD (Γ.ndens N) (Γ.ndens K)
  have hc := cd_nonneg (d := d)
  have hn := mul_pred_nonneg N
  have hk := mul_pred_nonneg K
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [natCast_mul_pred, natCast_mul_pred, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_natCast K,
    ← ENNReal.ofReal_toReal hD, h2, ← ENNReal.ofReal_add hn hk, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hs.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  calc _ = 1 / 2 * (cd d * ((N : ℝ) * (N - 1) + K * (K - 1))) := by ring
    _ ≤ _ := key
    _ = _ := by field_simp

/-- **`thm:support_Coulomb_quantum` (i)**: the inequality for pairs, for any state which satisfies
the exchange inequality. -/
theorem GC.ExchangeBound.coulomb_i [NeZero d] {ħ : ℝ} (hħ : 0 ≤ ħ) {Γ : GC d q σ}
    (hex : Γ.ExchangeBound ħ coul 1) {N K : ℕ} (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp)
    (hD : coulD (Γ.ndens N) (Γ.ndens K) ≠ ∞) :
    ((N : ℝ) - K) ^ 2 ≤ N + K + 2 * √2 * ħ / cd d
      * √((N + K) * (coulD (Γ.ndens N) (Γ.ndens K)).toReal) := by
  have hc := cd_pos (d := d)
  set D := (coulD (Γ.ndens N) (Γ.ndens K)).toReal with hDr
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have h1 : cd d / 2 * (((N : ℝ) - K) ^ 2 - (N + K)) ≤ 2 * √(D * (ħ ^ 2 * (N + K) / 2)) := by
    refine le_two_sqrt_of_forall hD0 (by positivity) fun s hs => ?_
    have h := hex.coulomb_pairs_real hN hK hD hs
    have e : ħ ^ 2 * ((N : ℝ) + K) / 2 / s = ħ ^ 2 * (N + K) / (2 * s) := by field_simp
    rw [e]
    nlinarith
  have h2 : √(D * (ħ ^ 2 * ((N : ℝ) + K) / 2)) = ħ * √2 / 2 * √((N + K) * D) := by
    have e : D * (ħ ^ 2 * ((N : ℝ) + K) / 2) = (ħ * √2 / 2) ^ 2 * ((N + K) * D) := by
      have : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      rw [div_pow, mul_pow, this]; ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [h2] at h1
  have h3 : ((N : ℝ) - K) ^ 2 - (N + K)
      ≤ (2 * (ħ * √2 / 2 * √((N + K) * D))) / (cd d / 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h4 : (2 * (ħ * √2 / 2 * √(((N : ℝ) + K) * D))) / (cd d / 2)
      = 2 * √2 * ħ / cd d * √((N + K) * D) := by field_simp
  rw [h4] at h3
  linarith

/-- The number `a_K` of `eq:def_a_K`. -/
noncomputable def aK [NeZero d] (ħ : ℝ) (S : ℝ≥0∞) : ℝ := 1 + 2 * √2 * ħ / cd d * √S.toReal

/-- **`thm:support_Coulomb_quantum` (ii)**: the support, for any state which satisfies the exchange
inequality. -/
theorem GC.ExchangeBound.coulomb_ii [NeZero d] {ħ : ℝ} (hħ : 0 ≤ ħ) {Γ : GC d q σ}
    (hex : Γ.ExchangeBound ħ coul 1) {K : ℕ} (hK : K ∈ Γ.supp)
    {S : ℝ≥0∞} (hKS : coulSup (Γ.ndens K) ≤ S) (hS : S ≠ ∞) {N : ℕ} (hN : N ∈ Γ.supp) :
    |(N : ℝ) - (K + aK (d := d) ħ S / 2)|
      ≤ 1 / 2 * √(aK (d := d) ħ S ^ 2 + 8 * aK (d := d) ħ S * K) := by
  refine abs_le_of_sq_le ?_
  have hc := cd_pos (d := d)
  have h1 : coulD (Γ.ndens N) (Γ.ndens K) ≤ N * S := by
    refine (coulD_le _ _).trans ?_
    rw [GC.ndens_univ hN]; gcongr
  have h2 : (N * S : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hS
  have h3 := hex.coulomb_i hħ hN hK (ne_top_of_le_ne_top h2 h1)
  have h4 : (coulD (Γ.ndens N) (Γ.ndens K)).toReal ≤ (N + K) * S.toReal := by
    have := ENNReal.toReal_mono h2 h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
    have h5 : (0 : ℝ) ≤ K * S.toReal := by positivity
    linarith
  have h6 : √(((N : ℝ) + K) * (coulD (Γ.ndens N) (Γ.ndens K)).toReal)
      ≤ (N + K) * √S.toReal := by
    calc _ ≤ √(((N : ℝ) + K) ^ 2 * S.toReal) := by
          apply Real.sqrt_le_sqrt
          rw [pow_two, mul_assoc]; gcongr
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  unfold aK
  calc _ ≤ _ := h3
    _ ≤ (N : ℝ) + K + 2 * √2 * ħ / cd d * ((N + K) * √S.toReal) := by gcongr
    _ = _ := by ring

end GCOT
