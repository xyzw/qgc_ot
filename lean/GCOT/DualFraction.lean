import GCOT.DualGradient
import GCOT.DualDensity

/-!
# Sector fractions as bounded density multipliers

For a sector with unnormalized density dₙ, take the ratio of the amplitudes
on the set where the density decomposition holds. The resulting fractions
have partial sums bounded by one everywhere. Multiplying the amplitude
ratio by √ρ recovers √dₙ almost everywhere, giving regularity even at zeros.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section
namespace GCOT.GC

variable {d q : ℕ} {s : Stat} (Γ : GC d q s) {f : X d → ℝ}

private def fractionSet : Set (X d) :=
  {x | (∑' n, ENNReal.ofReal ((Γ.sec n).sqrtD x ^ 2)) = ENNReal.ofReal (Γ.sqrtD x ^ 2)}

private def sectorRatio (n : ℕ) : X d → ℝ :=
  Γ.fractionSet.indicator fun x => (Γ.sec n).sqrtD x / Γ.sqrtD x

/-- The fraction dₙ/ρ, set to zero on the exceptional set of the density
decomposition and on the zero set of the total density. -/
def sectorFraction (n : ℕ) (x : X d) : ℝ := Γ.sectorRatio n x ^ 2

private lemma measurable_sectorRatio (n : ℕ) : Measurable (Γ.sectorRatio n) := by
  have hS : MeasurableSet Γ.fractionSet := measurableSet_eq_fun
    (Measurable.tsum fun n => ((Γ.sec n).measurable_sqrtD.pow_const 2).ennreal_ofReal)
    (Γ.measurable_sqrtD.pow_const 2).ennreal_ofReal
  exact ((Γ.sec n).measurable_sqrtD.div Γ.measurable_sqrtD).indicator hS

lemma measurable_sectorFraction (n : ℕ) : Measurable (Γ.sectorFraction n) :=
  (Γ.measurable_sectorRatio n).pow_const 2

lemma sectorFraction_nonneg (n : ℕ) (x : X d) : 0 ≤ Γ.sectorFraction n x := sq_nonneg _

private lemma sectorRatio_sq_sum {x : X d} (hx : x ∈ Γ.fractionSet) :
    HasSum (fun n => (Γ.sec n).sqrtD x ^ 2) (Γ.sqrtD x ^ 2) := by
  change (∑' n, ENNReal.ofReal ((Γ.sec n).sqrtD x ^ 2)) = ENNReal.ofReal (Γ.sqrtD x ^ 2) at hx
  have h := (ENNReal.summable_toReal (hx.trans_ne ENNReal.ofReal_ne_top)).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), hx] at h
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h

private lemma sectorFraction_hasSum_at {x : X d} (hx : x ∈ Γ.fractionSet) :
    HasSum (fun n => Γ.sectorFraction n x) (Γ.sqrtD x ^ 2 / Γ.sqrtD x ^ 2) := by
  simpa only [sectorFraction, sectorRatio, indicator_of_mem hx, div_pow] using
    (Γ.sectorRatio_sq_sum hx).div_const (Γ.sqrtD x ^ 2)

lemma sectorFraction_sum_le (T : Finset ℕ) (x : X d) :
    ∑ n ∈ T, Γ.sectorFraction n x ≤ 1 := by
  by_cases hx : x ∈ Γ.fractionSet
  · have hs := Γ.sectorFraction_hasSum_at hx
    refine (hs.summable.sum_le_tsum T (fun n _ => Γ.sectorFraction_nonneg n x)).trans ?_
    rw [hs.tsum_eq]
    by_cases hz : Γ.sqrtD x = 0
    · simp [hz]
    exact (div_self (pow_ne_zero 2 hz)).le
  · simp [sectorFraction, sectorRatio, hx]

lemma sectorFraction_le_one (n : ℕ) (x : X d) : Γ.sectorFraction n x ≤ 1 := by
  simpa using Γ.sectorFraction_sum_le {n} x

section finite

variable (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞)
include hk hd

/-- The chosen representative agrees with the square of the amplitude
ratio Lebesgue almost everywhere, simultaneously in all sectors. -/
lemma sectorFraction_eq : ∀ᵐ x, ∀ n, Γ.sectorFraction n x =
    ((Γ.sec n).sqrtD x / Γ.sqrtD x) ^ 2 := by
  filter_upwards [Γ.secV_sq hk hd] with x hx n
  have hx' : x ∈ Γ.fractionSet := hx
  rw [sectorFraction, sectorRatio, indicator_of_mem hx']

lemma sectorFraction_hasSum : ∀ᵐ x ∂Γ.dens, HasSum (fun n => Γ.sectorFraction n x) 1 := by
  rw [Γ.dens_eq hd, ae_withDensity_iff (Γ.measurable_sqrtD.pow_const 2).ennreal_ofReal]
  filter_upwards [Γ.secV_sq hk hd] with x hx hn
  have hz : Γ.sqrtD x ≠ 0 := fun he => hn (by simp [he])
  simpa only [div_self (pow_ne_zero 2 hz)] using Γ.sectorFraction_hasSum_at (x := x) hx

lemma sectorFraction_sum : ∀ᵐ x ∂Γ.dens, ∑' n, Γ.sectorFraction n x = 1 :=
  (Γ.sectorFraction_hasSum hk hd).mono fun _ hx => hx.tsum_eq

private lemma sectorRatio_mul (hf : SqrtDens f Γ.dens) (n : ℕ) :
    (fun x => Γ.sectorRatio n x * f x) =ᵐ[volume] (Γ.sec n).sqrtD := by
  filter_upwards [Γ.secV_sq hk hd, hf.ae_eq_of_dens (Γ.sqrtDens hk hd)] with x hx he
  have hx' : x ∈ Γ.fractionSet := hx
  rw [he, sectorRatio, indicator_of_mem hx']
  by_cases hz : Γ.sqrtD x = 0
  · have hs := Γ.sectorRatio_sq_sum hx'
    have hle := hs.summable.le_tsum n (fun _ _ => sq_nonneg _)
    rw [hs.tsum_eq, hz, zero_pow (by decide : 2 ≠ 0)] at hle
    rw [hz, mul_zero]
    nlinarith
  exact div_mul_cancel₀ _ hz

private lemma sectorRatio_mem (hf : SqrtDens f Γ.dens) (n : ℕ) :
    Γ.sectorRatio n ∈ hf.multipliers := by
  refine ⟨Γ.measurable_sectorRatio n, ⟨1, fun x => ?_⟩, fun i => ?_⟩
  · have h : Γ.sectorRatio n x ^ 2 ≤ 1 := Γ.sectorFraction_le_one n x
    nlinarith [sq_abs (Γ.sectorRatio n x)]
  · exact ((Γ.sec n).reg_sqrtD (Γ.sec_kinetic_ne_top hk hd n)
      (Γ.sec_dens_ne_top hk hd n) i).congr
        ((Γ.measurable_sectorRatio n).fun_mul hf.meas) (Γ.sectorRatio_mul hk hd hf n).symm

/-- The bounded representative belongs to the full weighted multiplier space. -/
theorem sectorFraction_mem (hf : SqrtDens f Γ.dens) (n : ℕ) :
    Γ.sectorFraction n ∈ hf.multipliers :=
  hf.square_mem (Γ.sectorRatio_mem hk hd hf n)

/-- The sector density is exactly the fraction times the total density. -/
theorem sectorFraction_dens (n : ℕ) :
    (Γ n).dens = Γ.dens.withDensity (fun x => ENNReal.ofReal (Γ.sectorFraction n x)) := by
  rw [← Γ.sec_dens, (Γ.sec n).dens_eq (Γ.sec_dens_ne_top hk hd n), Γ.dens_eq hd,
    ← withDensity_mul _ (Γ.measurable_sqrtD.pow_const 2).ennreal_ofReal
      (Γ.measurable_sectorFraction n).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [Γ.sectorRatio_mul hk hd (Γ.sqrtDens hk hd) n] with x hx
  simp only [Pi.mul_apply, ← hx, mul_pow, sectorFraction, ENNReal.ofReal_mul (sq_nonneg _),
    mul_comm]

/-- The first variation in one sector contains the derivative of the
sector fraction. Its part beyond the background gradient is twice the
cross term whose sum vanishes in `DualDensity.halfDR_sum`. -/
theorem sectorFraction_deriv (hf : SqrtDens f Γ.dens) (n : ℕ) (c : Fin d) :
    ∀ᵐ x, (trFlow d (coord c)).deriv (fun y => Γ.sectorFraction n y * f y) x =
      Γ.sectorFraction n x * (trFlow d (coord c)).deriv f x +
        2 * DualDensity.halfDR Γ c n x := by
  have hr := (Γ.sectorRatio_mem hk hd hf n).2.2 c
  have hR := (Γ.sectorFraction_mem hk hd hf n).2.2 c
  have hu := hr.deriv_congr (Γ.sec n).measurable_sqrtD (Γ.sectorRatio_mul hk hd hf n)
  have he := (hf.reg c).deriv_congr Γ.measurable_sqrtD (hf.ae_eq_of_dens (Γ.sqrtDens hk hd))
  filter_upwards [Γ.secV_sq hk hd, SqrtDens.derivative_square (g := Γ.sectorRatio n)
    (hf.reg c) hr hR, hu, he] with x hx h hx' he'
  have hxS : x ∈ Γ.fractionSet := hx
  simp only [sectorFraction, h, hx', he']
  simp only [sectorRatio, indicator_of_mem hxS,
    DualDensity.halfDR, DualDensity.sectorDeriv, logD]
  ring

theorem sectorFraction_weighted (hf : SqrtDens f Γ.dens) (n : ℕ) (c : Fin d) :
    ∀ᵐ x, hf.weightedDeriv ⟨_, Γ.sectorFraction_mem hk hd hf n⟩ c x =
      2 * DualDensity.halfDR Γ c n x := by
  filter_upwards [Γ.sectorFraction_deriv hk hd hf n c] with x hx
  simp only [SqrtDens.weightedDeriv, hx, add_sub_cancel_left]

end finite
end GCOT.GC
