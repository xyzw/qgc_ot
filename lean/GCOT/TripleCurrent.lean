import GCOT.TripleTest
import GCOT.TripleGapBase
import GCOT.Slice

/-!
# The integrated current of a three-particle test

The logarithmic derivative removed from the two wave functions cancels
in the antisymmetric expression. Cauchy–Schwarz therefore uses the centered
kinetic energy, restricted to the ball, and the mass of the triple event.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace GCOT.Swap

open Triple

variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    {r : X 3 → ℝ} {B : Set (X 3)} {T : ℝ≥0∞}

section relabel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u : P × (ι → Pt 3 1) → ℂ}

lemma G_perm (hu : Regular μ u) (hr : Measurable r) (hB : MeasurableSet B)
    (π : Equiv.Perm ι) (j : ι) :
    G μ r B (fun z => u (z.1, z.2 ∘ π)) j = G μ r B u (π.symm j) := by
  let e := fun z : P × (ι → Pt 3 1) => (z.1, z.2 ∘ π)
  let ν := μ.prod (confMeas 3 1 ι)
  have he : MeasurePreserving e ν ν :=
    (MeasurePreserving.id μ).prod (measurePreserving_relabel π)
  refine Finset.sum_congr rfl fun c _ => ?_
  have ha (t : ℝ) (z : P × (ι → Pt 3 1)) :
      e ((shift μ 1 j c).act t z) = (shift μ 1 (π.symm j) c).act t (e z) := by
    refine Prod.ext rfl ?_
    change moveOne j (t • coord c) z.2 ∘ π = moveOne (π.symm j) (t • coord c) (z.2 ∘ π)
    rw [moveOne_comp, Equiv.apply_symm_apply]
  have hm : Measurable fun z : P × (ι → Pt 3 1) =>
      B.indicator (1 : X 3 → ℝ≥0∞) (z.2 (π.symm j)).1 *
        ‖centered μ r u (π.symm j) c z‖ₑ ^ 2 :=
    ((measurable_one.indicator hB).comp (measurable_fst.comp
      ((measurable_pi_apply _).comp measurable_snd))).mul
        ((measurable_centered μ hr hu.meas _ c).eNorm.pow_const 2)
  rw [← he.lintegral_comp hm]
  apply lintegral_congr_ae
  filter_upwards [(Flow.Reg.comp_mp he ha (hu.reg (π.symm j) c)).2] with z hz
  change (shift μ 1 j c).deriv (fun z => u (z.1, z.2 ∘ π)) z =
    (shift μ 1 (π.symm j) c).deriv u (e z) at hz
  simp only [centered, hz, e, Function.comp_apply, Equiv.apply_symm_apply]

end relabel

variable {n m : ℕ} {u v : P × (Fin n ⊕ Fin m → Pt 3 1) → ℂ}
    {ψ χ : X 3 → ℝ} {L : ℝ≥0}

local notation "I" => (Fin n ⊕ Fin m)
local notation "Z" => (P × (I → Pt 3 1))
local notation "ν₀" => (μ.prod (confMeas 3 1 I))

private lemma half_current_le (i : Fin n × Fin m) (k : Fin n) (hB : MeasurableSet B)
    (hψ : tsupport ψ ⊆ B) (hχ : tsupport χ ⊆ B) (hl : LipschitzWith L (triple i k ψ χ))
    (hr : Measurable r) (hu : Measurable u) (hv : Measurable v)
    (hG : ∀ j, G μ r B u j ≤ T) (j : I) (c : Fin 3) :
    (∫⁻ z : Z, ‖lineDeriv ℝ (triple i k ψ χ) (pos z.2) (dirP j c) *
      inner ℝ (v z) (centered μ r u j c z)‖ₑ ∂ν₀) ≤
      L * (T ^ (1/2 : ℝ) *
        (expect μ v ((tripleSet B i k).indicator 1)) ^ (1/2 : ℝ)) := by
  let D := fun z : Z => B.indicator (1 : X 3 → ℝ≥0∞) (z.2 j).1
  let E := fun z : Z => (tripleSet B i k).indicator (1 : (I → Pt 3 1) → ℝ≥0∞) z.2
  let F := fun z => D z * ‖centered μ r u j c z‖ₑ
  let A := fun z => E z * ‖v z‖ₑ
  have hD : Measurable D := (measurable_one.indicator hB).comp
    (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))
  have hE : Measurable E :=
    (measurable_one.indicator (measurableSet_tripleSet i k hB)).comp measurable_snd
  have hF : Measurable F := hD.mul (measurable_centered μ hr hu j c).eNorm
  have hA : Measurable A := hE.mul hv.eNorm
  have hf : (∫⁻ z, F z ^ 2 ∂ν₀) ≤ T := by
    have hsq (z : Z) : D z ^ 2 = D z := by
      by_cases hz : (z.2 j).1 ∈ B <;> simp [D, hz]
    simp only [F, mul_pow, hsq]
    exact (Finset.single_le_sum (f := fun c => ∫⁻ z, D z * ‖centered μ r u j c z‖ₑ ^ 2 ∂ν₀)
      (fun _ _ => bot_le) (Finset.mem_univ c)).trans (hG j)
  have ha : (∫⁻ z, A z ^ 2 ∂ν₀) = expect μ v ((tripleSet B i k).indicator 1) := by
    have hsq (z : Z) : E z ^ 2 = E z := by
      by_cases hz : z.2 ∈ tripleSet B i k <;> simp [E, hz]
    simp only [A, mul_pow, hsq]
    rfl
  refine le_trans (b := ∫⁻ z, (L : ℝ≥0∞) * (F z * A z) ∂ν₀) ?_ ?_
  · refine lintegral_mono fun z => ?_
    by_cases hz : lineDeriv ℝ (triple i k ψ χ) (pos z.2) (dirP j c) = 0
    · simp [hz]
    obtain ⟨he,hd⟩ := triple_deriv_support i k hψ hχ z.2 j c hz
    have hl' : ‖lineDeriv ℝ (triple i k ψ χ) (pos z.2) (dirP j c)‖ₑ ≤ L := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((norm_lineDeriv_le_of_lipschitz ℝ hl).trans
        (mul_le_of_le_one_right L.2 (norm_dirP j c)))
    simp only [F, A, D, E, indicator_of_mem he, indicator_of_mem hd, Pi.one_apply, one_mul,
      eNorm_mul]
    rw [mul_comm ‖centered μ r u j c z‖ₑ]
    exact mul_le_mul' hl' (eNorm_inner_le_eNorm _ _)
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine mul_le_mul_right ?_ _
  have hs := ENNReal.lintegral_mul_le_Lp_mul_Lq ν₀ Real.HolderConjugate.two_two
    hF.aemeasurable hA.aemeasurable
  simp only [ENNReal.rpow_two, ha] at hs
  exact hs.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hf (by norm_num)) _)

/-- The current for one labelled triple, estimated in terms of the local
centered kinetic bound T and the mass of the triple event. -/
theorem triple_current_le (hu : Regular μ u) (i : Fin n × Fin m) (k : Fin n)
    (hk : k ≠ i.1) (hB : MeasurableSet B) (hψ : tsupport ψ ⊆ B) (hχ : tsupport χ ⊆ B)
    (hl : LipschitzWith L (triple i k ψ χ)) (hr : Measurable r)
    (hT : T ≠ ∞) (hG : ∀ j, G μ r B u j ≤ T) :
    |∫ z, current μ (triple i k ψ χ) u (fun z => u (z.1, z.2 ∘ exchange i)) z ∂ν₀| ≤
      2 * ((n + m : ℕ) : ℝ) * 3 * L * √T.toReal *
        √(expect μ u ((tripleSet B i k).indicator 1)).toReal := by
  let v := fun z : Z => u (z.1, z.2 ∘ exchange i)
  let O := (tripleSet (q := 1) B i k).indicator (1 : (I → Pt 3 1) → ℝ≥0∞)
  let H := expect μ u O
  have hH : H ≠ ∞ := by
    refine ne_top_of_le_ne_top hu.sq (lintegral_mono fun z => ?_)
    change O z.2 * ‖u z‖ₑ ^ 2 ≤ _
    by_cases hz : z.2 ∈ tripleSet B i k <;> simp [O, hz]
  have hH' : expect μ v O = H := by
    have hp := (MeasurePreserving.id μ).prod (measurePreserving_relabel (d := 3) (q := 1) (exchange i))
    have hm : Measurable fun z : Z => O z.2 * ‖u z‖ₑ ^ 2 :=
      ((measurable_one.indicator (measurableSet_tripleSet i k hB)).comp measurable_snd).mul
        (hu.meas.eNorm.pow_const 2)
    unfold H expect
    rw [← hp.lintegral_comp hm]
    refine lintegral_congr fun z => ?_
    change O z.2 * ‖v z‖ₑ ^ 2 = O (z.2 ∘ exchange i) * ‖v z‖ₑ ^ 2
    by_cases hz : z.2 ∈ tripleSet B i k
    · simp only [O, indicator_of_mem hz, indicator_of_mem ((tripleSet_exchange i k hk _).mpr hz),
        Pi.one_apply]
    · simp only [O, indicator_of_notMem hz, indicator_of_notMem
        (mt (tripleSet_exchange i k hk _).mp hz)]
  have hv := hu.perm (exchange i)
  have hG' (j : I) : G μ r B v j ≤ T :=
    (G_perm μ hu hr hB (exchange i) j).trans_le (hG _)
  let b := (L : ℝ≥0∞) * (T ^ (1/2 : ℝ) * H ^ (1/2 : ℝ))
  let a := fun (j : I) (c : Fin 3) (z : Z) => lineDeriv ℝ (triple i k ψ χ) (pos z.2) (dirP j c)
  let F := fun (j : I) (c : Fin 3) (z : Z) => a j c z * inner ℝ (v z) (centered μ r u j c z)
  let D := fun (j : I) (c : Fin 3) (z : Z) => a j c z * inner ℝ (u z) (centered μ r v j c z)
  have hm (j c) : Measurable (F j c) ∧ Measurable (D j c) := by
    have ha : Measurable (a j c) :=
      (measurable_lineDeriv hl.continuous).comp (measurable_pos.comp measurable_snd)
    exact ⟨ha.mul (hv.meas.inner (measurable_centered μ hr hu.meas j c)),
      ha.mul (hu.meas.inner (measurable_centered μ hr hv.meas j c))⟩
  have he (z : Z) : current μ (triple i k ψ χ) u v z = ∑ j, ∑ c, (F j c z - D j c z) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
    unfold F D a centered
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (v z) (u z)]
    ring
  have hi (j : I) (c : Fin 3) : (∫⁻ z, ‖F j c z - D j c z‖ₑ ∂ν₀) ≤ 2 * b := by
    have h₁ : (∫⁻ z, ‖F j c z‖ₑ ∂ν₀) ≤ b := by
      unfold b
      rw [← hH']
      exact half_current_le μ i k hB hψ hχ hl hr hu.meas hv.meas hG j c
    have h₂ : (∫⁻ z, ‖D j c z‖ₑ ∂ν₀) ≤ b :=
      half_current_le μ i k hB hψ hχ hl hr hv.meas hu.meas hG' j c
    refine (lintegral_mono (fun z => show ‖F j c z - D j c z‖ₑ ≤
      ‖F j c z‖ₑ + ‖D j c z‖ₑ from eNorm_sub_le)).trans ?_
    rw [lintegral_add_left (hm j c).1.eNorm, two_mul]
    exact add_le_add h₁ h₂
  have hmeas (j : I) (c : Fin 3) : Measurable (fun z => ‖F j c z - D j c z‖ₑ) :=
    ((hm j c).1.sub (hm j c).2).eNorm
  have hs : ‖∫ z, current μ (triple i k ψ χ) u v z ∂ν₀‖ₑ ≤ (↑(n+m : ℕ) : ℝ≥0∞) * (3 * (2 * b)) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans
      (b := ∫⁻ z, ∑ j, ∑ c, ‖F j c z - D j c z‖ₑ ∂ν₀) ?_ ?_)
    · refine lintegral_mono fun z => ?_
      rw [he]
      exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => eNorm_sum_le _ _)
    rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_fun_sum _ (fun c _ => hmeas j c))]
    refine (Finset.sum_le_sum (g := fun _ => (3 : ℝ≥0∞) * (2 * b)) ?_).trans_eq ?_
    · intro j _
      rw [lintegral_finsetSum _ (fun c _ => hmeas j c)]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun c _ => hi j c)
    · simp [nsmul_eq_mul]
  have hbr : b ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hT)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hH))
  have hreal := ENNReal.toReal_mono (by finiteness) hs
  rw [toReal_eNorm, Real.norm_eq_abs] at hreal
  refine hreal.trans_eq ?_
  simp only [b, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.coe_toReal, ENNReal.toReal_rpow, Real.sqrt_eq_rpow, H, O]
  ring

end GCOT.Swap
end
