import GCOT.CanTrial
import GCOT.CanCut

/-! # Normalizing the one-sided cutoff in the three-copy trial -/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
set_option maxHeartbeats 1200000

namespace GCOT.CanEx
variable {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {C : Comp d q s N}

variable {r R p : ℝ} {χ : X d → ℝ}

noncomputable def rate (C : Comp d q s N) (r R : ℝ) (χ : X d → ℝ) (j : Fin N) (z : I N → X d) :=
  χ (z (.inl 0)) * canA C r R ((0 : Fin 1), j) z

lemma normal_rate (hs : CanScale C r R p) (χ : X d → ℝ) (j : Fin N) :
    Normal C (fun x => |χ x|) (rate C r R χ j) := by
  intro x
  have e (Y : Fin N → X d) :
      ENNReal.ofReal (rate C r R χ j (atP x Y) ^ 2) =
        ENNReal.ofReal (χ x ^ 2) *
        ENNReal.ofReal (canA C r R ((0 : Fin 1), j) (joinP ((fun _ => x),Y)) ^ 2) := by
    rw [rate, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    rfl
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hs.normA, mul_one, wt, sq_abs]

lemma grad_rate (hs : CanScale C r R p) (hχ : BL χ) (j : Fin N) :
    Grad C ((∫⁻ x, gradSq χ x ∂C.dens) +
      ENNReal.ofReal (2*p/((1-p)*(R-r)^2)) * ∫⁻ x, wt χ x ∂C.dens) (rate C r R χ j) := by
  have hG : BL fun x : Fin 1 → X d => χ (x 0) := hχ.comp (LipschitzWith.eval _)
  have h2 := hs.gradA hG (0 : Fin 1) j
  have h3 := ((measurePreserving_funUnique (volume : Measure (X d)) (Fin 1)).symm
      (MeasurableEquiv.funUnique (Fin 1) (X d))).quasiMeasurePreserving.ae h2
  unfold Grad
  rw [← lintegral_const_mul _ (meas_wt hχ), ← lintegral_add_left (measurable_gradSq hχ.continuous)]
  refine lintegral_mono_ae ?_
  filter_upwards [C.dens_ac.ae_le h3] with x hx
  have e : (MeasurableEquiv.funUnique (Fin 1) (X d)).symm x = fun _ => x := rfl
  rw [e, gradSqP_one] at hx
  rw [mul_comm]
  exact hx

noncomputable def base (N : ℕ) (ħ : ℝ) (w : X d → ℝ≥0∞) (r R p : ℝ) (B : ℝ≥0∞) :=
  B + ((N-1 : ℕ) : ℝ≥0∞) * supW w r + ENNReal.ofReal (ħ ^ 2) * ENNReal.ofReal (2*p/((1-p)*(R-r)^2))

def Bound (C : Comp d q s N) (ħ : ℝ) (w : X d → ℝ≥0∞) (B : ℝ≥0∞) (χ : X d → ℝ) : Prop :=
  loss C ħ w χ ≤ B * (∫⁻ x, wt χ x ∂C.dens) + ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, gradSq χ x ∂C.dens)

lemma bl_abs (hχ : BL χ) : BL (fun x => |χ x|) := by
  obtain ⟨⟨L,hL⟩,M,hM⟩ := hχ
  refine ⟨⟨L,LipschitzWith.of_dist_le_mul fun x y => ?_⟩, M, fun x => by simpa using hM x⟩
  have h := hL.dist_le_mul x y
  rw [Real.dist_eq] at h ⊢
  exact (abs_abs_sub_abs_le _ _).trans h

lemma local_bound [NeZero q] (hN : 1 ≤ N) (h : C.IsCanonical ħ w) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {B : ℝ≥0∞} (hrp : Repair C ħ w B)
    (hs : CanScale C r R p) (hχ : BL χ)
    (hsmall : s = .fermion → ∀ x y, χ x ≠ 0 → χ y ≠ 0 → dist x y < r) :
    Bound C ħ w (base N ħ w r R p B) χ := by
  have hu : EquivRate (rate C r R χ) := by
    intro π j z
    unfold rate
    rw [canA_perm]
    rfl
  have hr : Far r (rate C r R χ) := fun j z hz k hk =>
    hs.leftA (ij := ((0 : Fin 1), j)) (z := z) (right_ne_zero_of_mul (hz : χ (z (.inl 0)) * canA C r R ((0 : Fin 1),j) z ≠ 0)) hk
  have hm : BL fun z : I N → X d => χ (z (.inl 0)) := hχ.comp (LipschitzWith.eval _)
  have hb : ∀ j, BL (rate C r R χ j) := fun j => hm.mul (hs.blA ((0 : Fin 1),j))
  have he : Clear s (rate C r R χ) := by
    intro he
    refine ⟨fun x => χ x ≠ 0, fun j z hz => ?_⟩
    have hz0 : χ (z (.inl 0)) ≠ 0 := by unfold rate at hz; exact left_ne_zero_of_mul hz
    refine ⟨hz0, fun k hk hχk => ?_⟩
    have h1 := hsmall he (z (.inl 0)) (z (.inr k)) hz0 hχk
    rw [dist_eq_norm] at h1
    exact h1.not_ge (hr j z hz k hk)
  have hh := trial hN h hħ hw hwe hrp (bl_abs hχ) (fun x => abs_nonneg _) hu he hr hb
    (normal_rate hs χ) (grad_rate hs hχ)
  unfold Bound base
  simp only [loss, wt, sq_abs] at hh ⊢
  exact hh.trans (le_of_eq (by ring))

end GCOT.CanEx
