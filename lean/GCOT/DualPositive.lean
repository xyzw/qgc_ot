import GCOT.DualWeiz
import GCOT.Tent

/-!
# Positivity of the correction on the whole multiplier space

Use the retention amplitude 1 − t g. Its squared amplitude is again a
multiplier. The loss of excess energy under fiberwise contraction is
nonnegative, so the scalar quadratic expansion alone gives positivity.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section
namespace GCOT
variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)}
    {f g : X d → ℝ}

namespace SqrtDens

lemma positivePart_mem (hf : SqrtDens f ρ) (hg : g ∈ hf.multipliers) :
    (fun x => max (g x) 0) ∈ hf.multipliers := by
  obtain ⟨M,hM⟩ := hg.2.1
  refine ⟨hg.1.max measurable_const, ⟨M,fun x => ?_⟩, fun i => ?_⟩
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hM x)) ((abs_nonneg _).trans (hM x))
  · have hz := ((hf.reg i).deriv_const_mul 0).1
    simp_rw [fun x => max_mul_of_nonneg (g x) 0 (hf.nonneg x)]
    exact (hg.2.2 i).rmax hz

private def perspective (z : ℂ) : ℝ := z.im ^ 2 / z.re

private lemma perspective_eq {z : ℂ} {a : ℝ} (h : z.im = a * z.re) :
    perspective z = a^2 * z.re := by
  rw [perspective,h]
  by_cases hz : z.re = 0
  · simp [hz]
  field_simp

private lemma perspective_lip (M : ℝ) (hM : 0 ≤ M) :
    LipschitzOnWith (2*M + M^2).toNNReal perspective {z | ∃ a : ℝ, |a| ≤ M ∧ z.im = a*z.re} := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  rintro x ⟨a,ha,hx⟩ y ⟨b,hb,hy⟩
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity), perspective_eq hx,
    perspective_eq hy, show a^2*x.re-b^2*y.re = (a+b)*(x.im-y.im) - a*b*(x.re-y.re) by
      rw [hx,hy]; ring, add_mul (2*M)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have h₁ : |a+b| ≤ 2*M := (abs_add_le _ _).trans (by linarith)
  have h₂ : |a| * |b| ≤ M^2 := by
    rw [pow_two]
    exact mul_le_mul ha hb (abs_nonneg _) hM
  exact add_le_add (mul_le_mul h₁ (Complex.abs_im_le_norm (x-y)) (abs_nonneg _) (by positivity))
    (mul_le_mul h₂ (Complex.abs_re_le_norm (x-y)) (abs_nonneg _) (sq_nonneg _))

lemma square_mem (hf : SqrtDens f ρ) (hg : g ∈ hf.multipliers) :
    (fun x => g x ^ 2) ∈ hf.multipliers := by
  obtain ⟨M,hM⟩ := hg.2.1
  have hm := (abs_nonneg _).trans (hM 0)
  refine ⟨hg.1.pow_const 2, ⟨M^2,fun x => ?_⟩, fun i => ?_⟩
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  · let u := Flow.cpl f (fun x => g x * f x)
    have he : (fun x => g x^2 * f x) = perspective ∘ u :=
      funext fun x => (perspective_eq (z := u x) (a := g x) rfl).symm
    rw [he]
    exact ((hf.reg i).cpl (hg.2.2 i)).comp
      (S := {z : ℂ | ∃ a : ℝ, |a| ≤ M ∧ z.im = a*z.re})
      (F := perspective) (by unfold perspective; fun_prop)
      (fun x => ⟨g x,hM x,rfl⟩) ⟨0, by simpa using hm, by simp⟩ (by simp [perspective])
      (perspective_lip M hm)

lemma mul_mem (hf : SqrtDens f ρ) {k : X d → ℝ} (hg : g ∈ hf.multipliers)
    (hk : k ∈ hf.multipliers) : (fun x => g x * k x) ∈ hf.multipliers := by
  have hs := hf.multipliers.smul_mem (1/4 : ℝ) (hf.multipliers.sub_mem
    (hf.square_mem (hf.multipliers.add_mem hg hk)) (hf.square_mem (hf.multipliers.sub_mem hg hk)))
  convert hs using 1
  ext x
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  ring

end SqrtDens

namespace GC
variable {Γ : GC d q s}

private lemma scalar_drop (h : Γ.IsMinimizer ħ w) (hf : SqrtDens f Γ.dens) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {a : X d → ℝ} (ham : Measurable a) (ha : ∀ x, a x ∈ Icc (0:ℝ) 1)
    (hr : a ∈ hf.multipliers) :
    let F := universalF d q s ħ w (Γ.dens.withDensity fun x => ENNReal.ofReal (a x ^ 2))
    F ≠ ∞ ∧ F.toReal + ħ^2 * (weiz f).toReal ≤
      (universalF d q s ħ w Γ.dens).toReal + ħ^2 * (weiz (fun x => a x * f x)).toReal := by
  intro F
  have hk := h.kinetic_ne_top hħ
  have he := (Γ.sqrtDens hk h.dens_fin).ae_eq_of_dens hf
  have he' : (fun x => a x * Γ.sqrtD x) =ᵐ[volume] (fun x => a x * f x) :=
    he.mono fun _ hx => congrArg (_ * ·) hx
  have heq {u v : X d → ℝ} (hu : u =ᵐ[volume] v) : weiz u = weiz v :=
    Finset.sum_congr rfl fun _ _ => Flow.energy_congr_ae _ hu
  have hm := Γ.localization_drop h.tot_eq hk h.dens_fin ħ hw hwe ham ha
  rw [heq he, heq he'] at hm
  have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ħ^2))
    (show weiz (fun x => a x * f x) ≠ ∞ from ENNReal.sum_ne_top.mpr fun i _ => (hr.2.2 i).en)
  have hb := ENNReal.add_ne_top.mpr ⟨h.energy_fin,hfin⟩
  have hF : F ≠ ∞ := ne_top_of_le_ne_top hb (le_self_add.trans hm)
  have hreal := ENNReal.toReal_mono hb hm
  rw [ENNReal.toReal_add hF (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.weiz_ne_top),
    ENNReal.toReal_add h.energy_fin hfin, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), h.energy_eq] at hreal
  exact ⟨hF,hreal⟩

/-- On every nonnegative multiplier, ℓ dominates the von Weizsäcker
derivative. No boundedness assumption on the logarithmic derivative is used. -/
theorem Supports.positive {hf : SqrtDens f Γ.dens} {ℓ : hf.multipliers →ₗ[ℝ] ℝ}
    (hs : Supports q s ħ w Γ.dens ℓ) (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (g : hf.multipliers) (hp : ∀ x, 0 ≤ g.val x) :
    0 ≤ (ℓ - hf.weizLinear ħ) g := by
  let g₂ : hf.multipliers := ⟨_,hf.square_mem g.property⟩
  let C := ħ^2 * (weiz (fun x => g.val x * f x)).toReal - ℓ g₂
  let u : hf.multipliers := ⟨1,hf.one_mem⟩
  obtain ⟨M,hM⟩ := g.property.2.1
  have htend : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun t : ℝ => 2 * (ℓ - hf.weizLinear ħ) g + t * C) (𝓝[>] 0)
      (𝓝 (2 * (ℓ - hf.weizLinear ħ) g)) := by
    simpa using (htend.mul_const C).const_add (2 * (ℓ - hf.weizLinear ħ) g)
  suffices 0 ≤ 2 * (ℓ - hf.weizLinear ħ) g by linarith
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,
    (htend.mul_const M).eventually (gt_mem_nhds (show 0 * M < 1 by simp))] with t ht htM
  have ht' : 0 < t := ht
  let a : hf.multipliers := u - t • g
  have ha (x) : a.val x ∈ Icc (0:ℝ) 1 := by
    change 1 - t*g.val x ∈ Icc (0:ℝ) 1
    have hb := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x)) ht'.le
    exact ⟨sub_nonneg.mpr (hb.trans (le_of_lt htM)), sub_le_self _ (mul_nonneg ht'.le (hp x))⟩
  obtain ⟨hfin,hdrop⟩ := scalar_drop h hf hħ hw hwe a.property.1 ha a.property
  let a₂ : hf.multipliers := ⟨_,hf.square_mem a.property⟩
  have he : a₂ = u - (2*t) • g + (t^2) • g₂ := by
    apply Subtype.ext
    funext x
    simp only [a₂, a, u, g₂, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
    ring
  have haff := hs.affine hf.one_mem a₂ (fun x => sq_nonneg (a.val x)) hfin
  have hv := (add_le_add haff le_rfl).trans hdrop
  rw [he, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    show (fun x => a.val x * f x) = (fun x => (1-t*g.val x)*f x) from rfl,
    hf.weiz_expansion g.property] at hv
  rw [LinearMap.sub_apply, hf.weizLinear_scale]
  unfold C
  apply nonneg_of_mul_nonneg_right _ ht'
  change 0 ≤ t * _
  dsimp only [u] at hv
  linarith only [hv]

end GC
end GCOT
