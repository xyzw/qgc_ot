import GCOT.CanUnscaled
import GCOT.Multipliers

/-!
# Returning the remainders to the canonical sector

The two pieces have equal trace. For positive trace their independent product
is exchanged with a fresh copy. After rescaling, the common multiple of that
copy can be cancelled in the comparison with an optimizer.
-/

open MeasureTheory
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

namespace GCOT

private lemma choose_rate (n : ℕ) (M : ℝ) {K ε : ℝ≥0∞} (hK : K ≠ ∞) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t * (n * M^2) ≤ 1/2 ∧ ENNReal.ofReal t * K ≤ ε := by
  let D := 2 * ((n:ℝ) * M^2) + 1
  have hd : 0 < D := by dsimp [D]; positivity
  by_contra hn
  apply hε.not_ge
  refine le_of_small hK (t₀ := 1 / D) (by positivity) ?_
  intro t ht ht'
  rw [zero_add]
  have ht'' : t * (n * M^2) ≤ 1/2 := by
    have h : (n:ℝ) * M^2 ≤ D / 2 := by unfold D; linarith
    calc
      _ ≤ 1/D * (D/2) := by gcongr
      _ = _ := by field_simp
  exact le_of_not_ge fun h => hn ⟨t,ht,ht'',h⟩

private lemma kin_of_energy {d q n : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞}
    {C : Comp d q s n} (h : C.energy ħ w ≠ ∞) (hħ : ħ ≠ 0) : C.kinetic ≠ ∞ := by
  have he := (ENNReal.add_ne_top.mp h).1
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hħ)).ne'] at he
  exact he rfl

open CanRepair in
/-- Close the exchange cycle with an arbitrarily small error in the energy. -/
theorem can_repair {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞}
    {C : Comp d q s N} {r R p : ℝ}
    (hN : 2 ≤ N) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hs : CanScale C r R p) (D : Comp d q s (N-1)) (E : Comp d q s 1)
    (he : E.trace = D.trace) (hD : D.energy ħ w ≠ ∞) (hE : E.energy ħ w ≠ ∞) (hħ : ħ ≠ 0)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ F : Comp d q s N, ∃ m : ℝ≥0∞, m ≠ ∞ ∧ F.trace = D.trace + m ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → (∫⁻ x, φ x ∂F.dens) =
        (∫⁻ x, φ x ∂D.dens) + (∫⁻ x, φ x ∂E.dens) + m * (∫⁻ x, φ x ∂C.dens)) ∧
      F.energy ħ w ≤ D.energy ħ w + E.energy ħ w + m * C.energy ħ w +
        D.trace * canB N s ħ w r R p + δ := by
  by_cases hz : D.trace = 0
  · have d0 : D.dens = 0 := by rw [← Measure.measure_univ_eq_zero, D.dens_univ, hz, mul_zero]
    have e0 : E.dens = 0 := by rw [← Measure.measure_univ_eq_zero, E.dens_univ, he, hz, mul_zero]
    refine ⟨Comp.zero d q s N, 0, ENNReal.zero_ne_top, by simp [hz], ?_, ?_⟩
    · intro φ _; simp [d0, e0]
    · simp [Comp.energy]
  obtain ⟨i,V,hV,ha,hm,hk,hd,hc⟩ := packet hN hw hwe D E he
  obtain ⟨L,M,hL,hM⟩ := BL.uniform (fun j => hs.bl (i,j))
  let μ := E.μ.prod D.μ
  let K := ENNReal.ofReal (ħ^2) * (CanRepair.error d N M L (mass μ V) (kin μ V) + N)
  have hf : mass μ V ≠ ∞ := hm.trans_ne (ENNReal.mul_ne_top D.trace_ne_top D.trace_ne_top)
  have hk' : kin μ V ≠ ∞ := hk.trans_ne (ENNReal.mul_ne_top D.trace_ne_top
    (ENNReal.add_ne_top.mpr ⟨kin_of_energy hE hħ, kin_of_energy hD hħ⟩))
  have hK : K ≠ ∞ := by unfold K CanRepair.error; finiteness
  have hn : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hε : 0 < N * D.trace * δ := ENNReal.mul_pos (mul_ne_zero hn hz) hδ.ne'
  obtain ⟨t,ht,htM,htK⟩ := choose_rate N M hK hε
  obtain ⟨A,at',ad,ae⟩ := unscaled μ hw hwe hs hV ha hf hk' ħ hL hM ht htM
  let T := ENNReal.ofReal t
  let a := T * N * D.trace
  have ha0 : a ≠ 0 := mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr ht).ne' hn) hz
  have hat : a ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.natCast_ne_top N)) D.trace_ne_top
  let c := (a⁻¹).toNNReal
  have hcc : (c : ℝ≥0∞) = a⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr ha0)
  let m := a⁻¹ * (D.trace * D.trace)
  have hmt : m ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha0)
    (ENNReal.mul_ne_top D.trace_ne_top D.trace_ne_top)
  have ham : a*m = D.trace * D.trace := ENNReal.mul_inv_cancel_left ha0 hat
  refine ⟨A.smul c, m, hmt, ?_, ?_, ?_⟩
  · rw [Comp.trace_smul, hcc, at', hm]
    have e : ENNReal.ofReal t * N * (D.trace * D.trace) = a * D.trace := by
      unfold a T; ring
    rw [e, mul_add, ENNReal.inv_mul_cancel_left ha0 hat, add_comm]
  · intro φ hφ
    rw [Comp.dens_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, hcc,
      ad φ hφ, hm, hd φ hφ, mul_add,
      ← mul_assoc (ENNReal.ofReal t * N) D.trace, ENNReal.inv_mul_cancel_left ha0 hat,
      ← mul_assoc, add_comm]
  · rw [Comp.energy_smul, hcc]
    apply (ENNReal.mul_le_mul_iff_right ha0 hat).mp
    rw [ENNReal.mul_inv_cancel_left ha0 hat]
    apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp
    have eq : T^2 * K ≤ a * δ := by
      rw [sq, mul_assoc]
      exact (mul_le_mul_right htK T).trans_eq (by unfold a; ring)
    have h1 : 2 * A.energy ħ w ≤ 2 * (mass μ V * C.energy ħ w) + T*N *
        (2 * (ENNReal.ofReal (ħ^2) * kin μ V) + expect μ V (pairSum w (Finset.univ.erase i)) +
          2 * (mass μ V * canB N s ħ w r R p)) + 2 * (a * δ) :=
      ae.trans (add_le_add le_rfl (mul_le_mul_right eq 2))
    refine h1.trans ?_
    rw [hm, hk, hc]
    have hh : a * (m * C.energy ħ w) = D.trace * D.trace * C.energy ħ w := by
      rw [← mul_assoc, ham]
    rw [mul_add a, mul_add a, mul_add a, hh]
    unfold Comp.energy a
    refine le_trans (show _ ≤ _ + 2 * (T * N * D.trace * E.cost w) from le_self_add) ?_
    exact le_of_eq (by ring)

end GCOT

