import GCOT.DualPositive

/-!
# The weighted derivative Dg

Use the relation f (g² f) = (g f)², with f = √ρ, at both ends of a
difference quotient. All three factors are regular. Locality gives the
derivative identity on the zero set without dividing by f there.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section
namespace GCOT

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)}
  {f g : X d → ℝ}

namespace SqrtDens

def weightedDeriv (hf : SqrtDens f ρ) (g : hf.multipliers) (i : Fin d) (x : X d) : ℝ :=
  (trFlow d (coord i)).deriv (fun y => g.val y * f y) x -
    g.val x * (trFlow d (coord i)).deriv f x

private lemma deriv_mem {τ : Flow (X d) volume} (hf : τ.Reg f) : MemLp (τ.deriv f) 2 volume :=
  Flow.memLp_two (Flow.measurable_deriv _) (hf.lintegral_deriv.trans_ne hf.en)

lemma weightedDeriv_mem (hf : SqrtDens f ρ) (g : hf.multipliers) (i : Fin d) :
    MemLp (hf.weightedDeriv g i) 2 volume := by
  obtain ⟨M,hM⟩ := g.property.2.1
  refine (deriv_mem (g.property.2.2 i)).sub
    ((deriv_mem (hf.reg i)).of_le_mul (c := M)
      (g.property.1.mul (Flow.measurable_deriv _)).aestronglyMeasurable ?_)
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

lemma derivative_square {τ : Flow (X d) volume} (hf : τ.Reg f)
    (h₁ : τ.Reg fun x => g x * f x) (h₂ : τ.Reg fun x => g x ^ 2 * f x) :
    ∀ᵐ x, τ.deriv (fun y => g y ^ 2 * f y) x =
      2 * g x * τ.deriv (fun y => g y * f y) x - g x ^ 2 * τ.deriv f x := by
  obtain ⟨φ,hm,ha⟩ := Flow.exists_subseq₂ hf h₁
  obtain ⟨ψ,hn,hb⟩ := h₂.exists_subseq hm
  filter_upwards [ha,hb,hf.deriv_eq_zero,h₁.deriv_eq_zero,h₂.deriv_eq_zero] with x hx hv hf0 hu0 hv0
  by_cases hz : f x = 0
  · rw [hf0 hz, hu0 (by simp [hz]), hv0 (by simp [hz])]
    ring
  let u := fun y => g y * f y
  let v := fun y => g y ^ 2 * f y
  have hf' := hx.1.comp hn.tendsto_atTop
  have hu' := hx.2.comp hn.tendsto_atTop
  have hs := (Flow.tendsto_act_of_dq hm hx.1).comp hn.tendsto_atTop
  have ht := (Flow.tendsto_act_of_dq hm hx.2).comp hn.tendsto_atTop
  have hl : f x * τ.deriv v x + τ.deriv f x * v x =
      τ.deriv u x * (u x + u x) := by
    refine tendsto_nhds_unique ((hs.mul hv).add (hf'.mul_const (v x)))
      ((hu'.mul (ht.add_const (u x))).congr ?_)
    intro n
    simp only [Function.comp_apply, Flow.dq, smul_eq_mul, u, v]
    ring
  apply mul_left_cancel₀ hz
  dsimp only [u, v] at hl
  linear_combination hl

lemma weiz_square (hf : SqrtDens f ρ) (g : hf.multipliers) (ħ : ℝ) :
    ħ^2 * (weiz (fun x => g.val x * f x)).toReal =
      hf.weizLinear ħ ⟨_,hf.square_mem g.property⟩ +
        ħ^2 * ∑ i, ∫ x, hf.weightedDeriv g i x ^ 2 := by
  have hg := g.property.2.2
  have hk := (hf.square_mem g.property).2.2
  rw [weizLinear_apply, ← mul_add, weiz, ENNReal.toReal_sum (fun i _ => (hg i).en),
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have hi : Integrable (fun x => hf.weightedDeriv g i x ^ 2) := by
    simp_rw [pow_two]
    exact (hf.weightedDeriv_mem g i).integrable_mul (hf.weightedDeriv_mem g i)
  have hj : Integrable (fun x => (trFlow d (coord i)).deriv f x *
      (trFlow d (coord i)).deriv (fun y => g.val y ^ 2 * f y) x) :=
    (deriv_mem (hf.reg i)).integrable_mul (deriv_mem (hk i))
  rw [← integral_add hj hi]
  have he : ((trFlow d (coord i)).energy (fun x => g.val x * f x)).toReal =
      ∫ x, ((trFlow d (coord i)).deriv (fun y => g.val y * f y) x)^2 := by
    rw [← (hg i).lintegral_deriv, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      ((Flow.measurable_deriv _).pow_const 2).aestronglyMeasurable]
    simp only [Flow.enorm_real_sq]
  rw [he]
  refine integral_congr_ae ?_
  filter_upwards [derivative_square (hf.reg i) (hg i) (hk i)] with x hx
  simp only [weightedDeriv, hx]
  ring

end SqrtDens

/-- The upper estimate in the full multiplier space, including nonsmooth g. -/
theorem GC.Supports.weighted_upper [NeZero q] {hf : SqrtDens f ρ}
    {ℓ : hf.multipliers →ₗ[ℝ] ℝ} (hs : GC.Supports q s ħ w ρ ℓ)
    (hF : GC.universalF d q s ħ w ρ ≠ ∞) (g : hf.multipliers) :
    (ℓ - hf.weizLinear ħ) ⟨_,hf.square_mem g.property⟩ ≤
      ħ^2 * (∑ i, ∫ x, hf.weightedDeriv g i x ^ 2) -
      ((GC.universalF d q s ħ w ρ).toReal - ℓ ⟨1,hf.one_mem⟩) *
        (∫⁻ x, ENNReal.ofReal (g.val x ^ 2) ∂ρ).toReal := by
  have h := hs.one_kinetic hf.one_mem hF hf g.property.1 g.property.2.1
    g.property.2.2 (hf.square_mem g.property)
  rw [hf.weiz_square g] at h
  rw [LinearMap.sub_apply]
  linarith

end GCOT
