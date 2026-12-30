import GCOT.DualExcess
import GCOT.DualInterior

/-!
# The linear von Weizsäcker term on the weighted multiplier space

Both arguments of the Dirichlet pairing have finite energy. The quadratic
expansion therefore holds even if a density or a multiplier has zeros.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section
namespace GCOT.SqrtDens

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ μ : Measure (X d)}
  {f g k : X d → ℝ} {Γ : GC d q s} {τ : Flow (X d) volume}

private lemma integrable_pair (hf : τ.Reg f) (hg : τ.Reg g) :
    Integrable (fun x => τ.deriv f x * τ.deriv g x) := by
  have h (u : X d → ℝ) (hu : τ.Reg u) : MemLp (τ.deriv u) 2 volume :=
    Flow.memLp_two (Flow.measurable_deriv _) (hu.lintegral_deriv.trans_ne hu.en)
  exact (h f hf).integrable_mul (h g hg)

/-- The linear form Wρ(g) = ħ² ∫ ∇√ρ · ∇(g√ρ). -/
def weizLinear (hf : SqrtDens f ρ) (ħ : ℝ) : hf.multipliers →ₗ[ℝ] ℝ where
  toFun g := ħ^2 * ∑ i, ∫ x, (trFlow d (coord i)).deriv f x *
    (trFlow d (coord i)).deriv (fun y => g.val y * f y) x
  map_add' := by
    intro g k
    rw [← mul_add, ← Finset.sum_add_distrib]
    apply congrArg (fun a : ℝ => ħ^2 * a)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_add (integrable_pair (hf.reg i) (g.property.2.2 i))
      (integrable_pair (hf.reg i) (k.property.2.2 i))]
    refine integral_congr_ae ?_
    filter_upwards [(g.property.2.2 i).deriv_add (k.property.2.2 i)] with x hx
    simp only [Submodule.coe_add, Pi.add_apply, add_mul, hx, mul_add]
  map_smul' := by
    intro a g
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [mul_left_comm a]
    apply congrArg (fun b : ℝ => ħ^2 * b)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [((g.property.2.2 i).deriv_const_mul a).2] with x hx
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, hx]
    ring

lemma weizLinear_apply (hf : SqrtDens f ρ) (ħ : ℝ) (g : hf.multipliers) :
    hf.weizLinear ħ g = ħ^2 * ∑ i, ∫ x, (trFlow d (coord i)).deriv f x *
      (trFlow d (coord i)).deriv (fun y => g.val y * f y) x := rfl

lemma weizLinear_scale (hf : SqrtDens f ρ) (ħ : ℝ) (g : hf.multipliers) :
    hf.weizLinear ħ g = ħ^2 * hf.weizLinear 1 g := by
  simp only [weizLinear_apply, one_pow, one_mul]

/-- The form has the same value for every representative of the square root
of a fixed density. -/
theorem weizLinear_congr (hf : SqrtDens f ρ) (hk : SqrtDens k μ) (hρ : μ = ρ)
    (hg : g ∈ hf.multipliers) (hg' : g ∈ hk.multipliers) (ħ : ℝ) :
    hf.weizLinear ħ ⟨g,hg⟩ = hk.weizLinear ħ ⟨g,hg'⟩ := by
  subst μ
  have hfk := hf.ae_eq_of_dens hk
  have hmul : (fun x => g x * f x) =ᵐ[volume] (fun x => g x * k x) := by
    filter_upwards [hfk] with x hx using by simp only [hx]
  rw [weizLinear_apply, weizLinear_apply]
  apply congrArg (fun a : ℝ => ħ^2 * a)
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [(hf.reg i).deriv_congr hk.meas hfk,
    (hg.2.2 i).deriv_congr (hg'.2.2 i).meas hmul] with x hx he
  exact congrArg₂ (· * ·) hx he

/-- On a bounded Lipschitz multiplier this agrees with the expression
obtained by differentiating the product. -/
theorem weizLinear_bl_of_kinetic (hf : SqrtDens f ρ) (hk : Γ.kinetic ≠ ∞)
    (hd : Γ.dens = ρ) (hg : BL g) (ħ : ℝ) :
    hf.weizLinear ħ ⟨g,hf.bl_mem hg⟩ = Γ.weizDerivative ħ g := by
  have hΓ := Γ.sqrtDens hk (by rw [hd]; exact hf.fin)
  rw [hf.weizLinear_congr hΓ hd _ (hΓ.bl_mem hg), weizLinear_apply]
  unfold GC.weizDerivative
  apply congrArg (fun a : ℝ => ħ^2 * a)
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  have hL := hg.1.choose_spec
  filter_upwards [(hΓ.reg i).deriv_smul (G := g) ((hΓ.bl_mem hg).2.2 i),
    ae_hasDerivAt_shift hL i, hL.ae_differentiableAt (μ := volume)] with x hx he hdiff
  have h := hx _ he
  simp only [smul_eq_mul, hdiff.lineDeriv_eq_fderiv] at h
  simp only [h, add_comm]

theorem weizLinear_bl (hf : SqrtDens f ρ) (hΓ : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hd : Γ.dens = ρ) (hg : BL g) :
    hf.weizLinear ħ ⟨g,hf.bl_mem hg⟩ = Γ.weizDerivative ħ g :=
  hf.weizLinear_bl_of_kinetic (hΓ.kinetic_ne_top hħ) hd hg ħ

private lemma energy_real (hf : τ.Reg f) :
    (τ.energy f).toReal = ∫ x, τ.deriv f x * τ.deriv f x := by
  simp_rw [← _root_.sq]
  rw [← hf.lintegral_deriv, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _)
    ((Flow.measurable_deriv _).pow_const 2).aestronglyMeasurable]
  simp only [Flow.enorm_real_sq]

/-- The constant test returns the original von Weizsäcker term. -/
theorem weizLinear_one (hf : SqrtDens f ρ) (ħ : ℝ) :
    hf.weizLinear ħ ⟨1,hf.one_mem⟩ = ħ^2 * (weiz f).toReal := by
  rw [weizLinear_apply, weiz, ENNReal.toReal_sum (fun i _ => (hf.reg i).en)]
  apply congrArg (fun a : ℝ => ħ^2 * a)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [energy_real (hf.reg i)]
  simp only [Pi.one_apply,one_mul]

private lemma expand_energy (hf : τ.Reg f) (hg : τ.Reg g) (t : ℝ) :
    (τ.energy (fun x => f x + -t * g x)).toReal =
      (τ.energy f).toReal - 2 * t * (∫ x, τ.deriv f x * τ.deriv g x) +
        t^2 * (τ.energy g).toReal := by
  obtain ⟨hr,hd⟩ := hg.deriv_const_mul (-t)
  have h₁ := integrable_pair hf hf
  have h₂ := (integrable_pair hf hg).const_mul (2*t)
  have h₃ := (integrable_pair hg hg).const_mul (t^2)
  have h₁₂ : Integrable (fun x => τ.deriv f x * τ.deriv f x - 2*t *
      (τ.deriv f x * τ.deriv g x)) := h₁.sub h₂
  rw [energy_real (hf.add hr), energy_real hf, energy_real hg, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub h₁ h₂, ← integral_add h₁₂ h₃]
  refine integral_congr_ae ?_
  filter_upwards [hf.deriv_add hr,hd] with x he hx
  rw [he,hx]
  ring

/-- Exact expansion along a linear variation of the square root of ρ. -/
theorem weiz_expansion (hf : SqrtDens f ρ) (hg : g ∈ hf.multipliers) (t : ℝ) :
    (weiz (fun x => (1 - t * g x) * f x)).toReal =
      (weiz f).toReal - 2 * t * hf.weizLinear 1 ⟨g,hg⟩ +
        t^2 * (weiz (fun x => g x * f x)).toReal := by
  have he : (fun x => (1 - t * g x) * f x) = fun x => f x + -t * (g x * f x) := by
    funext x
    ring
  rw [he, weizLinear_apply, one_pow, one_mul]
  unfold weiz
  rw [ENNReal.toReal_sum (fun i _ => ((hf.reg i).add ((hg.2.2 i).deriv_const_mul (-t)).1).en),
    ENNReal.toReal_sum (fun i _ => (hf.reg i).en),
    ENNReal.toReal_sum (fun i _ => (hg.2.2 i).en),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => expand_energy (hf.reg i) (hg.2.2 i) t

end GCOT.SqrtDens
