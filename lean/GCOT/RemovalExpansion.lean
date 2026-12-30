import GCOT.PaperRemoval
import GCOT.RemovalCost
import GCOT.RemovalKinetic
import GCOT.RemovalLimit
import GCOT.RemovalGradient

/-!
# Expansion for removal of a fraction of the density

The kinetic term is written using τ = Θ + |∇√ρ|² and ∇ρ = 2√ρ ∇√ρ.
The error bound is uniform for t ‖η‖∞ ≤ 1/2.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT
noncomputable section

namespace Removal

private lemma combine_expansion {E E' k T W J T' W' J' X Y U V K D : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t)
    (hE : E = k * (W + T) + J)
    (hE' : E' ≤ k * (T' + W') + J')
    (hT : T' + ENNReal.ofReal t * X = T)
    (hK : W' + ENNReal.ofReal (t/2) * U ≤ W + ENNReal.ofReal (t/2) * (W+V) +
      ENNReal.ofReal (t^2) * K)
    (hJ : J' + ENNReal.ofReal t * Y ≤ J + ENNReal.ofReal (t^2) * D) :
    E' + ENNReal.ofReal t * (k * (X + ENNReal.ofReal (1/2) * U) + Y) ≤
      E + ENNReal.ofReal t * (k * (ENNReal.ofReal (1/2) * (W+V))) +
        ENNReal.ofReal (t^2) * (k*K + D) := by
  rw [show t/2 = t*(1/2) by ring, ENNReal.ofReal_mul ht] at hK
  rw [hE, ← hT]
  calc
    _ ≤ k * (T' + W') + J' + ENNReal.ofReal t * (k * (X + ENNReal.ofReal (1/2) * U) + Y) :=
      add_le_add hE' le_rfl
    _ = k * (T' + ENNReal.ofReal t * X +
        (W' + ENNReal.ofReal t * ENNReal.ofReal (1/2) * U)) +
        (J' + ENNReal.ofReal t * Y) := by ring
    _ ≤ k * (T' + ENNReal.ofReal t * X + (W + ENNReal.ofReal t * ENNReal.ofReal (1/2) *
        (W+V) + ENNReal.ofReal (t^2) * K)) + (J + ENNReal.ofReal (t^2) * D) :=
      add_le_add (mul_le_mul_right (add_le_add le_rfl hK) k) hJ
    _ = _ := by ring

private lemma toReal_bound {E E' P Q C : ℝ≥0∞} {t : ℝ} (ht : 0 < t)
    (hf : E ≠ ∞) (hq : Q ≠ ∞) (hc : C ≠ ∞)
    (h : E' + ENNReal.ofReal t * P ≤ E + ENNReal.ofReal t * Q + ENNReal.ofReal (t^2)*C) :
    E' ≠ ∞ ∧ E'.toReal ≤ E.toReal - t*(P.toReal-Q.toReal) + t^2*C.toReal := by
  have hq' := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := t)) hq
  have hc' := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := t^2)) hc
  have ht' := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf,hq'⟩, hc'⟩
  obtain ⟨he,hp⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top ht' h)
  have h1 := ENNReal.toReal_mono ht' h
  rw [ENNReal.toReal_add he hp, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf,hq'⟩) hc',
    ENNReal.toReal_add hf hq', ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal (sq_nonneg _)] at h1
  exact ⟨he, by linarith⟩

variable {d q : ℕ} {s : Stat} {η : X d → ℝ} {M t : ℝ}

lemma theta_split (Γ : GC d q s) (hm : Measurable η) (hp : ∀ x, 0 ≤ η x)
    (hM : ∀ x, η x ≤ M) (ht : 0 ≤ t) (htM : t*M ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (1-t*η x) * Γ.theta x) +
      ENNReal.ofReal t * (∫⁻ x, ENNReal.ofReal (η x) * Γ.theta x) = ∫⁻ x, Γ.theta x := by
  have h1 : Measurable fun x => ENNReal.ofReal (1-t*η x) * Γ.theta x :=
    (measurable_const.sub (hm.const_mul t)).ennreal_ofReal.mul Γ.measurable_theta
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left h1]
  refine lintegral_congr fun x => ?_
  rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_add
    (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hM x) ht).trans htM)) (mul_nonneg ht (hp x)),
    sub_add_cancel, ENNReal.ofReal_one, one_mul]

end Removal

namespace GC

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {Γ : GC d q s}
    {η : X d → ℝ} {M t : ℝ} {L : ℝ≥0}

/-- Left side of `eq:exc_removal`, using the almost-everywhere formula `GC.tau_eq`. -/
def removalFirst (Γ : GC d q s) (ħ : ℝ) (w : X d → ℝ≥0∞) (η : X d → ℝ) : ℝ :=
  ħ^2 * ((∫⁻ x, ENNReal.ofReal (η x) * Γ.theta x).toReal +
    ∑ i, ∫ x, (trFlow d (coord i)).deriv Γ.sqrtD x *
      (η x * (trFlow d (coord i)).deriv Γ.sqrtD x +
        (fderiv ℝ η x (coord i)) * Γ.sqrtD x)) +
  (∫⁻ p, ENNReal.ofReal (η p.1) * w (p.1 - p.2) ∂Γ.pairS).toReal

def removalError (Γ : GC d q s) (ħ : ℝ) (w : X d → ℝ≥0∞) (M : ℝ) (L : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (ħ^2) * (d * (ENNReal.ofReal ((L : ℝ)^2) * ∫⁻ x, ‖Γ.sqrtD x‖ₑ ^ 2)) +
    ENNReal.ofReal (M^2) * Γ.cost w

open Removal

set_option maxHeartbeats 800000 in
lemma removal_expansion (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hL : LipschitzWith L η) (hp : ∀ x, 0 ≤ η x)
    (hM : ∀ x, η x ≤ M) (ht : 0 < t) (htM : t*M ≤ 1/2) :
    universalF d q s ħ w (removedDens Γ.dens η t) ≠ ∞ ∧
    (universalF d q s ħ w (removedDens Γ.dens η t)).toReal ≤
      (universalF d q s ħ w Γ.dens).toReal - t * Γ.removalFirst ħ w η +
        t^2 * (Γ.removalError ħ w M L).toReal := by
  have hm := hL.continuous.measurable
  have hma : ∀ x, |η x| ≤ M := fun x => (abs_of_nonneg (hp x)).trans_le (hM x)
  have hη : BL η := ⟨⟨L,hL⟩,M,hma⟩
  have ht1 : t*M ≤ 1 := by linarith
  have hk := h.kinetic_ne_top hħ
  have hr := Γ.reg_sqrtD hk h.dens_fin
  have hl : universalF d q s ħ w (removedDens Γ.dens η t) ≤
      ENNReal.ofReal (ħ^2) * ((∫⁻ x, ENNReal.ofReal (1-t*η x) * Γ.theta x) +
        weiz (fun x => cut η t x * Γ.sqrtD x)) +
      2⁻¹ * (∫⁻ p, ENNReal.ofReal (1-t*η p.1) * ENNReal.ofReal (1-t*η p.2) * w (p.1-p.2) ∂Γ.pairS) := by
    have hloc := Γ.localize_removal h.tot_eq hk h.dens_fin ħ hw hwe
      (cut_lip hL hM ht.le htM) (cut_le hp ht.le)
    simpa only [removedDens, cut_sq hM ht.le htM] using hloc
  have hg (i : Fin d) : (trFlow d (coord i)).Reg (fun x => η x * Γ.sqrtD x) :=
    (hr i).smul_bl hm hma (bl_shift hL i)
  have hf := h.energy_fin
  have hc : Γ.cost w ≠ ∞ := (ENNReal.add_ne_top.mp hf).2
  have hb : Γ.energy ħ w = ENNReal.ofReal (ħ^2) *
      (weiz Γ.sqrtD + ∫⁻ x, Γ.theta x) + Γ.cost w := by
    rw [energy, Γ.kinetic_eq_weiz_add hk h.dens_fin]
  have hs := combine_expansion ht.le hb hl (theta_split Γ hm hp hM ht.le ht1)
    (Removal.kinetic hr hL hp hM ht.le htM) (Γ.removal_cost hw hwe hm hp hM ht.le ht1)
  have hw0 : weiz Γ.sqrtD ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ => (hr i).en
  have hw1 : weiz (fun x => η x * Γ.sqrtD x) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ => (hg i).en
  have hw2 : weiz (fun x => Γ.sqrtD x + η x * Γ.sqrtD x) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ => ((hr i).add (hg i)).en
  have herr : Γ.removalError ħ w M L ≠ ∞ := by
    have hsq := (Γ.sqrtDens hk h.dens_fin).sq
    unfold removalError
    finiteness
  have hT : (∫⁻ x, Γ.theta x) ≠ ∞ := by
    rw [Γ.kinetic_eq_weiz_add hk h.dens_fin] at hk
    exact (ENNReal.add_ne_top.mp hk).2
  have hX : (∫⁻ x, ENNReal.ofReal (η x) * Γ.theta x) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M)) hT) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM x)) _
  have hY : (∫⁻ p, ENNReal.ofReal (η p.1) * w (p.1 - p.2) ∂Γ.pairS) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M))
      (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hc)) ?_
    rw [Γ.two_mul_cost_eq_pairS hw hwe, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun p => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM p.1)) _
  have hq := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ħ^2))
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1/2)) (ENNReal.add_ne_top.mpr ⟨hw0,hw1⟩))
  have hx := ENNReal.add_ne_top.mpr ⟨hX, ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1/2)) hw2⟩
  have hh := toReal_bound ht hf hq herr hs
  rw [h.energy_eq, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx) hY] at hh
  simp only [ENNReal.toReal_mul] at hh
  rw [ENNReal.toReal_add hX (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw2),
    ENNReal.toReal_add hw0 hw1] at hh
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg ħ),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/2), weiz_polarization hr hη] at hh
  refine ⟨hh.1, hh.2.trans_eq ?_⟩
  unfold removalFirst
  ring


/-- Equation `eq:exc_removal` for every nonnegative bounded Lipschitz η.
The right limit may be +∞. The argument works for both statistics and
requires no cutoff in particle number. -/
theorem IsMinimizer.exc_removal (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hη : BL η) (hp : ∀ x, 0 ≤ η x) :
    (Γ.removalFirst ħ w η : EReal) ≤ removalRate q s ħ w Γ.dens η ∧
      Tendsto (fun t => (removalQuot q s ħ w Γ.dens η t : EReal)) (𝓝[>] 0)
        (𝓝 (removalRate q s ħ w Γ.dens η)) := by
  obtain ⟨⟨L,hL⟩,M,hM⟩ := hη
  have hm : ∀ x, η x ≤ M := fun x => (le_abs_self _).trans (hM x)
  have hf : universalF d q s ħ w Γ.dens ≠ ∞ := by rw [← h.energy_eq]; exact h.energy_fin
  refine removal_of_expansion (C := (Γ.removalError ħ w M L).toReal) hw
    hL.continuous.measurable hf ?_
  have htend : Tendsto (fun t : ℝ => t*M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (a := (0 : ℝ)) tendsto_id |>.mul_const M)
  filter_upwards [self_mem_nhdsWithin,
    htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with t ht htM
  have ht' : 0 < t := ht
  exact ⟨fun x => (mul_le_mul_of_nonneg_left (hm x) ht'.le).trans (by linarith),
    removal_expansion h hħ hw hwe hL hp hm ht' htM.le⟩

end GC
end
end GCOT
