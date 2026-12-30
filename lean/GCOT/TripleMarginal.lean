import GCOT.TripleGapBase
import GCOT.Excess

/-!
# A single sector and a single labelled particle

The one-body representation is a direct sum over the labels of all sectors.
Restricting its squared norm and its centered derivative to one summand
gives bounds by the full density and the local excess.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GCOT.Triple

variable {s : Stat} {Γ : GC 3 1 s} {n : ℕ} {B : Set (X 3)}

/-- The density of a specified label is dominated by the total density. -/
lemma slice_mass_le (hd : Γ.dens univ ≠ ∞) (i : Fin (n+1)) :
    ∀ᵐ x, (∫⁻ p, ‖(Γ (n+1)).ψ (ins i (p,x))‖ₑ ^ 2 ∂restM 3 1 n (Γ (n+1)).μ) ≤
      ENNReal.ofReal (Γ.sqrtD x ^ 2) := by
  filter_upwards [(Flow.lintegral_marg_sq Γ.obM Γ.measurable_obV (Γ.obV_sq hd)).1] with x hx
  have he : ENNReal.ofReal (Γ.sqrtD x ^ 2) =
      ∫⁻ p, ‖Γ.obV (p,x)‖ₑ ^ 2 ∂Γ.obM := by
    rw [← Flow.enorm_real_sq]
    exact Flow.enorm_marg_sq _ _ _ hx
  rw [he]
  have hm : Measurable (fun p => ‖Γ.obV (p,x)‖ₑ ^ 2) :=
    (Γ.measurable_obV.comp measurable_prodMk_right).eNorm.pow_const 2
  unfold GC.obM sigmaMeas
  rw [lintegral_sum_measure]
  refine le_trans ?_ (le_tsum _ (⟨n,i⟩ : PIdx))
  rw [lintegral_map hm (measurable_sigma_mk _)]
  exact le_rfl

/-- An individual centered gradient contributes at most the total local excess. -/
lemma G_le (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B) (i : Fin n) :
    G (Γ n).μ Γ.sqrtD B (Γ n).ψ i ≤ ∫⁻ x in B, Γ.theta x := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let a : PIdx := ⟨n,i⟩
    let b := B.indicator (1 : X 3 → ℝ≥0∞)
    have hb : Measurable b := measurable_one.indicator hB
    unfold G GC.theta
    rw [lintegral_finsetSum _ fun c _ => Γ.measurable_thetaC c]
    refine Finset.sum_le_sum fun c _ => ?_
    let F := fun z : Γ.Ob × X 3 => ‖(Γ.obF c).deriv Γ.obV z - Γ.logD c z.2 • Γ.obV z‖ₑ ^ 2
    have hl : Measurable (Γ.logD c) :=
      ((trFlow 3 (coord c)).measurable_deriv Γ.sqrtD).div Γ.measurable_sqrtD
    have hF : Measurable F := ((Flow.measurable_deriv (τ := Γ.obF c) Γ.obV).sub
      ((hl.comp measurable_snd).smul Γ.measurable_obV)).eNorm.pow_const 2
    have hφ : Measurable (fun z : Γ.Ob × X 3 => b z.2 * F z) :=
      (hb.comp measurable_snd).mul hF
    have he : (∫⁻ x in B, Γ.thetaC c x) =
        ∫⁻ z, b z.2 * F z ∂Γ.obM.prod volume := by
      rw [lintegral_prod_symm' _ hφ, ← lintegral_indicator hB]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ B
      · simp only [b, indicator_of_mem hx, Pi.one_apply, one_mul]; rfl
      · simp [b,hx]
    rw [he]
    refine le_trans ?_
      (lintegral_sigma_prod (fun a : PIdx => restM 3 1 a.1 (Γ (a.1+1)).μ) volume hφ).symm.le
    refine le_trans ?_ (le_tsum _ a)
    have hm : Measurable fun z : (Γ (n+1)).Ω × (Fin (n+1) → Pt 3 1) =>
        B.indicator (1 : X 3 → ℝ≥0∞) (z.2 i).1 *
          ‖centered (Γ (n+1)).μ Γ.sqrtD (Γ (n+1)).ψ i c z‖ₑ ^ 2 :=
      (hb.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))).mul
        ((measurable_centered _ Γ.measurable_sqrtD (Γ (n+1)).meas i c).eNorm.pow_const 2)
    rw [← (measurePreserving_ins i (Γ (n+1)).μ).lintegral_comp hm]
    refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [Γ.ob_deriv hk hd c a] with z hz
    have hi : ((ins i z).2 i).1 = z.2 := by simp [ins]
    dsimp only [F, centered]
    rw [hz, hi]
    rfl

end GCOT.Triple
