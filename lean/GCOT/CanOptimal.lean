import GCOT.CanCharge
import GCOT.CanConst

/-! # A variational inequality after returning to the N-particle sector -/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
set_option maxHeartbeats 1200000

namespace GCOT.CanEx
variable {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {C : Comp d q s N}

def Repair (C : Comp d q s N) (ħ : ℝ) (w : X d → ℝ≥0∞) (B : ℝ≥0∞) : Prop :=
  ∀ (D : Comp d q s (N-1)) (E : Comp d q s 1), E.trace = D.trace → D.energy ħ w ≠ ∞ → E.energy ħ w ≠ ∞ →
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ F : Comp d q s N, ∃ m : ℝ≥0∞, m ≠ ∞ ∧ F.trace = D.trace + m ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → (∫⁻ x, φ x ∂F.dens) =
        (∫⁻ x, φ x ∂D.dens) + (∫⁻ x, φ x ∂E.dens) + m*(∫⁻ x, φ x ∂C.dens)) ∧
      F.energy ħ w ≤ D.energy ħ w + E.energy ħ w + m*C.energy ħ w + D.trace * B + δ

lemma compare (h : C.IsCanonical ħ w) (F : Comp d q s N) {m : ℝ≥0∞} (hm : m ≠ 0)
    (ht : F.trace = m) (hd : ∀ φ : X d → ℝ≥0∞, Measurable φ →
      (∫⁻ x, φ x ∂F.dens) = m * (∫⁻ x, φ x ∂C.dens)) : m * C.energy ħ w ≤ F.energy ħ w := by
  have hmt : m ≠ ∞ := ht.symm.trans_ne F.trace_ne_top
  let c := (m⁻¹).toNNReal
  have hc : (c : ℝ≥0∞) = m⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hm)
  have h1 : (F.smul c).trace = 1 := by
    rw [Comp.trace_smul, hc, ht, ENNReal.inv_mul_cancel hm hmt]
  have h2 : (F.smul c).dens = C.dens := by
    refine Comp.measure_ext_lintegral fun φ hφ => ?_
    rw [Comp.dens_smul, lintegral_smul_measure, hd φ hφ, ENNReal.smul_def, smul_eq_mul, hc,
      ENNReal.inv_mul_cancel_left hm hmt]
  have he := mul_le_mul_right (h.optimal _ h1 h2) m
  rwa [Comp.energy_smul, hc, ENNReal.mul_inv_cancel_left hm hmt] at he

lemma optimal (h : C.IsCanonical ħ w) (hw : Measurable w) {B : ℝ≥0∞} (hr : Repair C ħ w B)
    (U V : Comp d q s N) (D : Comp d q s (N-1)) (E : Comp d q s 1)
    (ht : U.trace + D.trace = 1) (hv : V.trace = N) (he : E.trace = D.trace)
    (hd : ∀ φ : X d → ℝ≥0∞, Measurable φ →
      (∫⁻ x, φ x ∂U.dens) + (∫⁻ x, φ x ∂D.dens) + ((∫⁻ x, φ x ∂V.dens) + (∫⁻ x, φ x ∂E.dens)) =
        (1 + (N : ℝ≥0∞)) * (∫⁻ x, φ x ∂C.dens)) :
    (1 + (N : ℝ≥0∞)) * C.energy ħ w ≤
      U.energy ħ w + D.energy ħ w + (V.energy ħ w + E.energy ħ w) + D.trace * B := by
  by_cases hD : D.energy ħ w = ∞
  · simp [hD]
  by_cases hE : E.energy ħ w = ∞
  · simp [hE]
  refine le_of_small (c := 1) (by simp) (t₀ := 1) zero_lt_one fun t ht0 _ => ?_
  rw [mul_one]
  obtain ⟨F,m,hm,h1,h2,h3⟩ := hr D E he hD hE _ (ENNReal.ofReal_pos.mpr ht0)
  let G := (U.add V).add F
  have gt : G.trace = 1 + (N : ℝ≥0∞) + m := by
    unfold G
    rw [Comp.trace_add, Comp.trace_add, hv, h1, ← ht]
    ring
  have gd : ∀ φ : X d → ℝ≥0∞, Measurable φ →
      (∫⁻ x, φ x ∂G.dens) = (1 + (N : ℝ≥0∞) + m) * (∫⁻ x, φ x ∂C.dens) := by
    intro φ hφ
    unfold G
    rw [Comp.dens_add, Comp.dens_add, lintegral_add_measure, lintegral_add_measure, h2 φ hφ, add_mul, ← hd φ hφ]
    ring
  have ge := (compare h G (by positivity) gt gd).trans
    ((add_energy ħ hw _ _).trans (add_le_add (add_energy ħ hw _ _) h3))
  apply (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top hm h.finite)).mp
  exact le_trans (le_of_eq (by ring)) (ge.trans (le_of_eq (by ring)))

end GCOT.CanEx
