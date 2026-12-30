import GCOT.UEG

/-!
# Spinless Coulomb minimizers in three dimensions

We compute the spherical constant and average the sector estimate with its exact
remainder before optimizing the scale. This yields the interval depending only
on the prescribed density in `eq:support_rho`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GCOT

theorem cd_three : cd 3 = 1 / 2 := by
  have h := lintegral_sph_three ENNReal.measurable_ofReal (coord (0 : Fin 3))
  simp only [inner_coord, norm_coord, mul_one, lintegral_Ioc_id] at h
  unfold cd
  rw [h, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

theorem aK_three (ħ : ℝ) (S : ℝ≥0∞) :
    aK (d := 3) ħ S = 1 + 4 * √2 * ħ * √S.toReal := by
  rw [aK, cd_three]
  ring

variable {σ : Stat} {ħ : ℝ}

namespace GC

variable {Γ : GC 3 1 σ}

/-- The second factorial moment gives the variance after centering. -/
lemma variance_eq_factorial_moment (h1 : Γ.tot = 1) (h2 : Γ.dens univ ≠ ∞)
    (hQ : (∑' n : ℕ, (n * (n - 1 : ℕ) : ℝ≥0∞) * (Γ n).trace) ≠ ∞) :
    HasSum (fun n : ℕ => (Γ n).trace.toReal * ((n : ℝ) - (Γ.dens univ).toReal) ^ 2)
      ((∑' n : ℕ, (n * (n - 1 : ℕ) : ℝ≥0∞) * (Γ n).trace).toReal
        + (Γ.dens univ).toReal - (Γ.dens univ).toReal ^ 2) := by
  set P := (Γ.dens univ).toReal
  have hsQ : HasSum (fun n : ℕ => (n : ℝ) * (n - 1) * (Γ n).trace.toReal)
      (∑' n : ℕ, (n * (n - 1 : ℕ) : ℝ≥0∞) * (Γ n).trace).toReal := by
    have h := ENNReal.hasSum_toReal
      (f := fun n : ℕ => (n * (n - 1 : ℕ) : ℝ≥0∞) * (Γ n).trace) hQ
    rw [← ENNReal.tsum_toReal_eq fun n => ENNReal.mul_ne_top (by finiteness)
      (Γ n).trace_ne_top] at h
    refine h.congr_fun fun n => ?_
    rw [ENNReal.toReal_mul, natCast_mul_pred, ENNReal.toReal_ofReal (mul_pred_nonneg n)]
  rw [show ∀ Q : ℝ, Q + P - P ^ 2 = Q + (1 - 2 * P) * P + P ^ 2 * 1 by intro Q; ring]
  refine ((hsQ.add ((hasSum_number h2).mul_left (1 - 2 * P))).add
    ((hasSum_trace h1).mul_left (P ^ 2))).congr_fun fun n => ?_
  ring

/-- Average in the second particle number and drop the two nonnegative internal
remainders. The mixed remainder is bounded by `B`. -/
lemma ExchangeBound.coulomb_sector_remainder (hex : Γ.ExchangeBound ħ coul 1)
    (h1 : Γ.tot = 1) (h2 : Γ.dens univ ≠ ∞) {n : ℕ} (hn : n ∈ Γ.supp)
    {s : ℝ} (hs : 0 < s) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hb : ∫⁻ x, ∫⁻ y, uegH s (x - y) ∂Γ.dens ∂(Γ.ndens n) ≤ B) :
    ((n : ℝ) - (Γ.dens univ).toReal) ^ 2
        + ∑' k : ℕ, (Γ k).trace.toReal * ((k : ℝ) - (Γ.dens univ).toReal) ^ 2
      ≤ (n + (Γ.dens univ).toReal) + 4 * B.toReal
        + 2 * ħ ^ 2 * (n + (Γ.dens univ).toReal) / s := by
  have h := hex.ueg_averaged h1 hn hs
  have h' : 2⁻¹ * ((2⁻¹ * (n * (n - 1 : ℕ)) + 0)
      + (2⁻¹ * ∑' k : ℕ, (k * (k - 1 : ℕ) : ℝ≥0∞) * (Γ k).trace + 0))
      ≤ (2⁻¹ * (n * Γ.dens univ) + B)
        + ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal (1 / (2 * s)) * (n + Γ.dens univ)) := by
    refine le_trans ?_ (h.trans ?_) <;> gcongr <;> exact bot_le
  obtain ⟨hQ, h3⟩ := ueg_aux (E2 := 2 * B) (by finiteness) (by simp) (by simp)
    (by finiteness) (by finiteness) (by finiteness) h' (by simp)
  rw [natCast_mul_pred, ENNReal.toReal_ofReal (mul_pred_nonneg n), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) h2, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofNat] at h3
  rw [(variance_eq_factorial_moment h1 h2 hQ).tsum_eq]
  rw [show 2 * ħ ^ 2 * (n + (Γ.dens univ).toReal) / s =
    4 * (ħ ^ 2 * (1 / (2 * s) * (n + (Γ.dens univ).toReal))) by ring]
  linarith

/-- The averaged support estimate retains the variance on the left. -/
lemma ExchangeBound.coulomb_density (hex : Γ.ExchangeBound ħ coul 1)
    (hħ : 0 ≤ ħ) (h1 : Γ.tot = 1) (h2 : Γ.dens univ ≠ ∞)
    (hS : coulSup Γ.dens ≠ ∞) {n : ℕ} (hn : n ∈ Γ.supp) :
    ((n : ℝ) - (Γ.dens univ).toReal) ^ 2
        + ∑' k : ℕ, (Γ k).trace.toReal * ((k : ℝ) - (Γ.dens univ).toReal) ^ 2
      ≤ (1 + 4 * √2 * ħ * √(coulSup Γ.dens).toReal) * (n + (Γ.dens univ).toReal) := by
  set P := (Γ.dens univ).toReal
  set S := (coulSup Γ.dens).toReal
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have h3 : ((n : ℝ) - P) ^ 2 + (∑' k : ℕ, (Γ k).trace.toReal * ((k : ℝ) - P) ^ 2) - (n + P)
      ≤ 2 * √((4 * (n + P) * S) * (2 * ħ ^ 2 * (n + P))) := by
    refine le_two_sqrt_of_forall (by positivity) (by positivity) fun s hs => ?_
    have hb : ∫⁻ x, ∫⁻ y, uegH s (x - y) ∂Γ.dens ∂(Γ.ndens n)
        ≤ ENNReal.ofReal s * (n * coulSup Γ.dens) := by
      have hD := coulD_le (Γ.ndens n) Γ.dens
      rw [ndens_univ hn] at hD
      refine le_trans ?_ (mul_le_mul_right hD _)
      unfold coulD
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      by_cases hxy : x - y = 0
      · rw [hxy, coul, eNorm_zero, ENNReal.inv_zero, ENNReal.mul_top (ENNReal.ofReal_pos.2 hs).ne']
        exact le_top
      exact uegH_le hs hxy
    have h := hex.coulomb_sector_remainder h1 h2 hn hs (by finiteness) hb
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hs.le] at h
    linarith [show 0 ≤ s * P * S by positivity]
  have he : √((4 * (n + P) * S) * (2 * ħ ^ 2 * (n + P))) =
      2 * ħ * (n + P) * (√2 * √S) := by
    rw [show (4 * (n + P) * S) * (2 * ħ ^ 2 * (n + P)) =
      (2 * ħ * (n + P)) ^ 2 * (2 * S) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num)]
  rw [he] at h3
  linarith

end GC

variable {Γ : GC 3 1 σ}

/-- `eq:quantum_NK`, with the numerical constant for three dimensions. -/
theorem coulomb_pairs_three (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul)
    {N K : ℕ} (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) :
    ((N : ℝ) - K) ^ 2 ≤ N + K + 4 * √2 * ħ
      * √((N + K) * (coulD (Γ.ndens N) (Γ.ndens K)).toReal) := by
  have hp := coulomb_support_i (by decide) hħ h hN hK
  rwa [cd_three, show 2 * √2 * ħ / (1 / 2) = 4 * √2 * ħ by ring] at hp

/-- The sector-centered interval in `eq:support_Coulomb_quantum`. -/
theorem coulomb_support_three (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul)
    {N K : ℕ} (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) :
    let a := 1 + 4 * √2 * ħ * √(coulSup (Γ.ndens K)).toReal
    |(N : ℝ) - (K + a / 2)| ≤ 1 / 2 * √(a ^ 2 + 8 * a * K) := by
  simpa only [aK_three] using coulomb_support_ii (by decide) hħ h hN hK

/-- `eq:support_rho`, depending only on the prescribed density. -/
theorem coulomb_support_rho_three (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul)
    {N : ℕ} (hN : N ∈ Γ.supp) :
    ((N : ℝ) - (Γ.dens univ).toReal) ^ 2 ≤
      (1 + 4 * √2 * ħ * √(coulSup Γ.dens).toReal) * (N + (Γ.dens univ).toReal) := by
  refine le_trans ?_ ((exchangeBound_coulomb h).coulomb_density hħ.le h.tot_eq
    h.dens_fin (h.coulSup_ne_top hħ (by decide)) hN)
  exact le_add_of_nonneg_right (tsum_nonneg fun _ => by positivity)

/-- The corresponding interval about the mean particle number. -/
theorem coulomb_support_rho_interval (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul)
    {N : ℕ} (hN : N ∈ Γ.supp) :
    let a := 1 + 4 * √2 * ħ * √(coulSup Γ.dens).toReal
    let P := (Γ.dens univ).toReal
    |(N : ℝ) - (P + a / 2)| ≤ 1 / 2 * √(a ^ 2 + 8 * a * P) :=
  abs_le_of_sq_le (coulomb_support_rho_three hħ h hN)

/-- The first variance bound `eq:variance`. -/
theorem coulomb_variance_three (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul) :
    Summable (fun n : ℕ => (Γ n).trace.toReal * ((n : ℝ) - (Γ.dens univ).toReal) ^ 2) ∧
    ∑' n : ℕ, (Γ n).trace.toReal * ((n : ℝ) - (Γ.dens univ).toReal) ^ 2
      ≤ (Γ.dens univ).toReal + 4 * ħ
        * √((Γ.dens univ).toReal * (coulD Γ.dens Γ.dens).toReal) := by
  have hv := coulomb_variance (by decide) hħ h
  rwa [cd_three, show 2 * ħ / (1 / 2) = 4 * ħ by ring] at hv

end GCOT
