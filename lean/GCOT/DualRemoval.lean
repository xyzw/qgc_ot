import GCOT.DualWeiz
import GCOT.DualUniqueness
import GCOT.FuncEq

/-!
# The common minimizing correction and directional derivatives (`cor:dual_removal`)

The quotient limits and differentiability criterion use only the interior
condition and the actual constrained search. The formulas with a single
correction use the integral representation of the supports and the common
sector minima from relative duality.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section
namespace GCOT.GC

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)}
    {S : Submodule ℝ (X d → ℝ)} {f : X d → ℝ}

namespace DualInterior

variable (h : DualInterior q s ħ w ρ S)
include h

/-- Left derivative of the constrained search at ρ in the direction gρ.
The energy on this line is finite on a neighborhood of the origin. -/
theorem left_derivative (g : S) :
    HasDerivWithinAt
      (fun t => (universalF d q s ħ w (ρ.withDensity fun x => ENNReal.ofReal (1 + t * g.val x))).toReal)
      (removalRate q s ħ w ρ g.val).toReal (Iio 0) 0 := by
  have hn : Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] 0) := by
    simpa using (tendsto_neg_nhdsLT (a := (0 : ℝ)))
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio]
  refine ((h.limit g).comp hn).congr (fun t => ?_)
  simp [slope_def_field, removalQuot, removedDens, withDensity_const, div_neg]
  rw [← neg_div, neg_sub]

/-- For the mass ray this is the left derivative of mρ at one. -/
theorem mass_derivative (h1 : (1 : X d → ℝ) ∈ S) :
    HasDerivWithinAt (fun t => (universalF d q s ħ w (ENNReal.ofReal t • ρ)).toReal)
      (removalRate q s ħ w ρ 1).toReal (Iio 1) 1 := by
  have hn : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (a := (1:ℝ)) tendsto_id
      (s := Iio (1 : ℝ)) |>.const_sub (1 : ℝ)),
      eventually_mem_nhdsWithin.mono fun t ht => show (0 : ℝ) < 1 - t from sub_pos.mpr ht⟩
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio]
  refine ((h.limit ⟨1,h1⟩).comp hn).congr fun t => ?_
  simp only [Function.comp_apply, slope_def_field, removalQuot, removedDens, Pi.one_apply,
    mul_one, sub_sub_cancel, withDensity_const, ENNReal.ofReal_one, one_smul]
  rw [← neg_sub t 1, div_neg, ← neg_div, neg_sub]

/-- If all supports have the same value in direction g, the two one-sided
derivatives agree. This applies to signed directions as well. -/
theorem derivative_of_supports (g : S) {A : ℝ}
    (hA : ∀ ℓ : S →ₗ[ℝ] ℝ, Supports q s ħ w ρ ℓ → ℓ g = A) :
    HasDerivAt
      (fun t => (universalF d q s ħ w (ρ.withDensity fun x => ENNReal.ofReal (1 + t * g.val x))).toReal)
      A 0 := by
  obtain ⟨ℓ,hs,he⟩ := h.exists_support g
  obtain ⟨k,hk,he'⟩ := h.exists_support (-g)
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · rw [← hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio]
    simpa only [he, EReal.toReal_coe, hA ℓ hs] using h.left_derivative g
  · have ht := (h.limit (-g)).neg
    rw [he', EReal.toReal_coe, map_neg, hA k hk, neg_neg] at ht
    refine ht.congr fun t => ?_
    simp [slope_def_field, removalQuot, removedDens, withDensity_const]
    rw [← neg_div, neg_sub]

end DualInterior

/-- The correction representing the part of a support beyond the linear
von Weizsäcker term. -/
structure HasCorrection (hf : SqrtDens f ρ) (ħ : ℝ)
    (ℓ : hf.multipliers →ₗ[ℝ] ℝ) (𝔲 : X d → ℝ) : Prop where
  meas : Measurable 𝔲
  nonneg : ∀ x, 0 ≤ 𝔲 x
  integrable : Integrable 𝔲 ρ
  rep : ∀ g : hf.multipliers, (ℓ - hf.weizLinear ħ) g = ∫ x, 𝔲 x * g.val x ∂ρ

/-- The representation step of relative duality. -/
def CorrectionExists (q : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞) (hf : SqrtDens f ρ) : Prop :=
  ∀ ℓ : hf.multipliers →ₗ[ℝ] ℝ, Supports q s ħ w ρ ℓ → ∃ 𝔲, HasCorrection hf ħ ℓ 𝔲

variable {hf : SqrtDens f ρ} {ℓ k : hf.multipliers →ₗ[ℝ] ℝ} {𝔲 𝔳 : X d → ℝ}
    {Γ Γ' : GC d q s}

/-- The intercept e is fixed by equality at f = 1. -/
def dualIntercept (q : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞)
    (hf : SqrtDens f ρ) (ℓ : hf.multipliers →ₗ[ℝ] ℝ) : ℝ :=
  (universalF d q s ħ w ρ).toReal - ℓ ⟨1,hf.one_mem⟩

/-- Common local minima of the sector deficits for the two dual pairs
at each symmetric multiplier. -/
def CorrectionMinima (Γ : GC d q s) (ħ : ℝ) (w : X d → ℝ≥0∞) (hf : SqrtDens f ρ) : Prop :=
  ∀ (ℓ k : hf.multipliers →ₗ[ℝ] ℝ) (𝔲 𝔳 : X d → ℝ),
    Supports q s ħ w ρ ℓ → Supports q s ħ w ρ k →
    HasCorrection hf ħ ℓ 𝔲 → HasCorrection hf ħ k 𝔳 →
    Γ.CommonSectorMinimum (dualIntercept q s ħ w hf ℓ) 𝔲 (dualIntercept q s ħ w hf k) 𝔳

namespace HasCorrection

theorem value (h : HasCorrection hf ħ ℓ 𝔲) (g : hf.multipliers) :
    ℓ g = hf.weizLinear ħ g + ∫ x, 𝔲 x * g.val x ∂ρ := by
  rw [← h.rep, LinearMap.sub_apply]
  ring

private lemma mul_integrable (h : HasCorrection hf ħ ℓ 𝔲) (g : hf.multipliers) :
    Integrable (fun x => 𝔲 x * g.val x) ρ := by
  obtain ⟨C,hC⟩ := g.property.2.1
  exact h.integrable.mul_bdd g.property.1.aestronglyMeasurable
    (c := C) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

/-- The contribution of a locally constant difference on a test supported in Ω. -/
theorem difference (h : HasCorrection hf ħ ℓ 𝔲) (h' : HasCorrection hf ħ k 𝔳)
    {a : ℝ} {Ω : Set (X d)} (he : ∀ᵐ x ∂ρ, x ∈ Ω → 𝔲 x - 𝔳 x = a)
    (g : hf.multipliers) (hg : ∀ᵐ x ∂ρ, x ∉ Ω → g.val x = 0) :
    ℓ g - k g = a * ∫ x, g.val x ∂ρ := by
  rw [h.value, h'.value, add_sub_add_left_eq_sub, ← integral_const_mul,
    ← integral_sub (h.mul_integrable g) (h'.mul_integrable g)]
  apply integral_congr_ae
  filter_upwards [he,hg] with x hx hy
  rw [← sub_mul]
  by_cases hΩ : x ∈ Ω
  · rw [hx hΩ]
  · rw [hy hΩ, mul_zero, mul_zero]

end HasCorrection

namespace CorrectionExists

variable (hr : CorrectionExists q s ħ w hf) (hi : DualInterior q s ħ w ρ hf.multipliers)
include hr hi

/-- For every direction the minimum over the representing corrections is attained. -/
theorem minimum (g : hf.multipliers) :
    IsLeast {r : ℝ | ∃ (ℓ : hf.multipliers →ₗ[ℝ] ℝ) (𝔲 : X d → ℝ),
      Supports q s ħ w ρ ℓ ∧ HasCorrection hf ħ ℓ 𝔲 ∧ (∫ x, 𝔲 x * g.val x ∂ρ) = r}
      ((removalRate q s ħ w ρ g.val).toReal - hf.weizLinear ħ g) := by
  obtain ⟨⟨ℓ,hs,he⟩,hb⟩ := hi.minimum g
  obtain ⟨𝔲,hu⟩ := hr ℓ hs
  refine ⟨⟨ℓ,𝔲,hs,hu,?_⟩,?_⟩
  · rw [← hu.rep, LinearMap.sub_apply, he]
  · rintro _ ⟨k,𝔳,hk,hv,rfl⟩
    rw [← hv.rep, LinearMap.sub_apply]
    exact sub_le_sub (hb (a := k g) ⟨k,hk,rfl⟩) le_rfl

omit hr in
/-- Every support that minimizes at g realizes the removal formula there. -/
theorem rate_formula (h : HasCorrection hf ħ ℓ 𝔲) (hs : Supports q s ħ w ρ ℓ)
    (g : hf.multipliers) (hmin : ∀ k : hf.multipliers →ₗ[ℝ] ℝ, Supports q s ħ w ρ k → ℓ g ≤ k g) :
    removalRate q s ħ w ρ g.val = ((hf.weizLinear ħ g + ∫ x, 𝔲 x * g.val x ∂ρ : ℝ) : EReal) ∧
    Tendsto (removalQuot q s ħ w ρ g.val) (𝓝[>] 0)
      (𝓝 (hf.weizLinear ħ g + ∫ x, 𝔲 x * g.val x ∂ρ)) := by
  have hm := hi.minimum g
  obtain ⟨k,hk,he⟩ := hm.1
  have heq := le_antisymm (hm.2 ⟨ℓ,hs,rfl⟩) ((hmin k hk).trans_eq he)
  rw [← h.value, ← heq]
  exact ⟨(hi.rate_eq g).symm,hi.limit g⟩

/-- A function chosen by minimizing against one test of positive mass
minimizes against every nonnegative test on the same region, provided all
corrections differ by constants there. -/
theorem local_minimum (Ω : Set (X d)) (g₀ : hf.multipliers)
    (hs₀ : ∀ᵐ x ∂ρ, x ∉ Ω → g₀.val x = 0) (hp₀ : 0 < ∫ x, g₀.val x ∂ρ)
    (hconst : ∀ (ℓ k : hf.multipliers →ₗ[ℝ] ℝ) (𝔲 𝔳 : X d → ℝ),
      Supports q s ħ w ρ ℓ → Supports q s ħ w ρ k →
      HasCorrection hf ħ ℓ 𝔲 → HasCorrection hf ħ k 𝔳 →
      ∃ a : ℝ, ∀ᵐ x ∂ρ, x ∈ Ω → 𝔲 x - 𝔳 x = a) :
    ∃ (ℓ : hf.multipliers →ₗ[ℝ] ℝ) (𝔲 : X d → ℝ),
      Supports q s ħ w ρ ℓ ∧ HasCorrection hf ħ ℓ 𝔲 ∧
      ℓ g₀ = (removalRate q s ħ w ρ g₀.val).toReal ∧
      ∀ g : hf.multipliers, (∀ᵐ x ∂ρ, x ∉ Ω → g.val x = 0) → (∀ᵐ x ∂ρ, 0 ≤ g.val x) →
        removalRate q s ħ w ρ g.val = ((hf.weizLinear ħ g + ∫ x, 𝔲 x * g.val x ∂ρ : ℝ) : EReal) ∧
        Tendsto (removalQuot q s ħ w ρ g.val) (𝓝[>] 0)
          (𝓝 (hf.weizLinear ħ g + ∫ x, 𝔲 x * g.val x ∂ρ)) := by
  obtain ⟨⟨ℓ,hs,he⟩,hb⟩ := hi.minimum g₀
  obtain ⟨𝔲,hu⟩ := hr ℓ hs
  refine ⟨ℓ,𝔲,hs,hu,he,fun g hsg hpg => rate_formula hi hu hs g ?_⟩
  intro k hk
  obtain ⟨𝔳,hv⟩ := hr k hk
  obtain ⟨a,ha⟩ := hconst k ℓ 𝔳 𝔲 hk hs hv hu
  have ha₀ : 0 ≤ a := by
    apply nonneg_of_mul_nonneg_left _ hp₀
    rw [← hv.difference hu ha g₀ hs₀]
    exact sub_nonneg.mpr (he.trans_le (hb ⟨k,hk,rfl⟩))
  rw [← sub_nonneg, hv.difference hu ha g hsg]
  exact mul_nonneg ha₀ (integral_nonneg_of_ae hpg)

omit hr in
/-- Normalization using the actual derivative of s ↦ F(sρ) on the left at 1. -/
theorem normalization (h : HasCorrection hf ħ ℓ 𝔲)
    (he : ℓ ⟨1,hf.one_mem⟩ = (removalRate q s ħ w ρ 1).toReal) :
    let m := fun t => (universalF d q s ħ w (ENNReal.ofReal t • ρ)).toReal
    dualIntercept q s ħ w hf ℓ =
      (universalF d q s ħ w ρ).toReal - derivWithin m (Iio 1) 1 ∧
    (∫ x, 𝔲 x ∂ρ) = derivWithin m (Iio 1) 1 - ħ^2 * (weiz f).toReal := by
  dsimp only
  rw [(hi.mass_derivative hf.one_mem).derivWithin (uniqueDiffWithinAt_Iio _), ← he]
  refine ⟨rfl, ?_⟩
  simpa only [LinearMap.sub_apply, hf.weizLinear_one, Pi.one_apply, mul_one] using
    (h.rep ⟨1,hf.one_mem⟩).symm

variable (hmin : CorrectionMinima Γ ħ w hf) (hΓ : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hρ : Γ.dens = ρ) (hI : IndecomposableSqrt f)
include hmin hΓ hħ hρ hI

omit hr hi in
private lemma shift (hs : Supports q s ħ w ρ ℓ) (hk : Supports q s ħ w ρ k)
    (hu : HasCorrection hf ħ ℓ 𝔲) (hv : HasCorrection hf ħ k 𝔳) :
    ∃ a : ℝ, (∀ᵐ x ∂ρ, 𝔲 x - 𝔳 x = a) ∧
      ∀ n, (Γ n).trace ≠ 0 → (n : ℝ) * a = ℓ ⟨1,hf.one_mem⟩ - k ⟨1,hf.one_mem⟩ := by
  have hiΓ : IndecomposableSqrt Γ.sqrtD := by
    have hfd := Γ.sqrtDens (hΓ.kinetic_ne_top hħ) hΓ.dens_fin
    rw [hρ] at hfd
    intro g l hg hl hg₀ hl₀ he hd
    exact hI g l hg hl hg₀ hl₀ ((hf.ae_eq_of_dens hfd).trans he) hd
  have h := (hmin ℓ k 𝔲 𝔳 hs hk hu hv).uniqueness hu.meas hv.meas
    (by rw [hρ]; exact hu.integrable) (by rw [hρ]; exact hv.integrable)
    (hΓ.kinetic_ne_top hħ) hΓ.dens_fin hiΓ
  simp only [hρ, dualIntercept, sub_sub_sub_cancel_left] at h
  exact h

/-- A single correction realizes all the removal rates in nonnegative
directions. It is normalized by the left mass derivative. -/
theorem simultaneous (hne : ρ ≠ 0) :
    ∃ (ℓ : hf.multipliers →ₗ[ℝ] ℝ) (𝔲 : X d → ℝ),
      Supports q s ħ w ρ ℓ ∧ HasCorrection hf ħ ℓ 𝔲 ∧
      ℓ ⟨1,hf.one_mem⟩ = (removalRate q s ħ w ρ 1).toReal ∧
      ∀ g : hf.multipliers, (∀ᵐ x ∂ρ, 0 ≤ g.val x) →
        removalRate q s ħ w ρ g.val = ((hf.weizLinear ħ g + ∫ x, 𝔲 x * g.val x ∂ρ : ℝ) : EReal) ∧
        Tendsto (removalQuot q s ħ w ρ g.val) (𝓝[>] 0)
          (𝓝 (hf.weizLinear ħ g + ∫ x, 𝔲 x * g.val x ∂ρ)) := by
  have hp : 0 < ∫ _ : X d, (1:ℝ) ∂ρ := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hne) hf.dens_ne_top
  obtain ⟨ℓ,𝔲,hs,hu,he,hall⟩ := hr.local_minimum hi univ ⟨1,hf.one_mem⟩ (by simp) hp
    (fun ℓ k 𝔲 𝔳 hs hk hu hv => by
      obtain ⟨a,ha,_⟩ := shift hmin hΓ hħ hρ hI hs hk hu hv
      exact ⟨a, by simpa using ha⟩)
  exact ⟨ℓ,𝔲,hs,hu,he,fun g => hall g (by simp)⟩

/-- Two-sided differentiability for every mass-preserving multiplier. -/
theorem derivative_zero_mass (g : hf.multipliers) (hg : (∫ x, g.val x ∂ρ) = 0) :
    HasDerivAt
      (fun t => (universalF d q s ħ w (ρ.withDensity fun x => ENNReal.ofReal (1 + t * g.val x))).toReal)
      (removalRate q s ħ w ρ g.val).toReal 0 := by
  obtain ⟨ℓ,hs,he⟩ := (hi.minimum g).1
  obtain ⟨𝔲,hu⟩ := hr ℓ hs
  apply hi.derivative_of_supports g
  intro k hk
  obtain ⟨𝔳,hv⟩ := hr k hk
  obtain ⟨a,ha,_⟩ := shift hmin hΓ hħ hρ hI hs hk hu hv
  have e := hu.difference hv (Ω := univ) (a := a) (by simpa using ha) g (by simp)
  rw [hg, mul_zero] at e
  exact (sub_eq_zero.mp e).symm.trans he

/-- If two distinct particle numbers occur, the derivative exists in
every multiplier direction, even for two different optimizing states. -/
theorem derivative_of_two (hmin' : CorrectionMinima Γ' ħ w hf) (hρ' : Γ'.dens = ρ)
    {n m : ℕ} (hn : (Γ n).trace ≠ 0) (hm : (Γ' m).trace ≠ 0) (hne : n ≠ m)
    (g : hf.multipliers) :
    HasDerivAt
      (fun t => (universalF d q s ħ w (ρ.withDensity fun x => ENNReal.ofReal (1 + t * g.val x))).toReal)
      (removalRate q s ħ w ρ g.val).toReal 0 := by
  obtain ⟨ℓ,hs,he⟩ := (hi.minimum g).1
  obtain ⟨𝔲,hu⟩ := hr ℓ hs
  apply hi.derivative_of_supports g
  intro k hk
  obtain ⟨𝔳,hv⟩ := hr k hk
  obtain ⟨a,ha,hn'⟩ := shift hmin hΓ hħ hρ hI hs hk hu hv
  have hs' := (hmin' ℓ k 𝔲 𝔳 hs hk hu hv).dualSum hu.meas hv.meas
    (by rw [hρ']; exact hu.integrable) (by rw [hρ']; exact hv.integrable)
  have hm' := hs'.sector (a := a) (by rw [hρ']; exact ha) hm
  simp only [dualIntercept,sub_sub_sub_cancel_left] at hm'
  have hmul : ((n : ℝ) - m) * a = 0 := by rw [sub_mul, hn' n hn, hm', sub_self]
  have hnm : (n : ℝ) ≠ m := by exact_mod_cast hne
  have ha₀ := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hnm)
  have e := hu.difference hv (Ω := univ) (a := a) (by simpa using ha) g (by simp)
  rw [ha₀, zero_mul] at e
  exact (sub_eq_zero.mp e).symm.trans he

omit hr hi in
/-- The left derivative normalization fixes the correction and the intercept. -/
theorem unique_normalized (hs : Supports q s ħ w ρ ℓ) (hk : Supports q s ħ w ρ k)
    (hu : HasCorrection hf ħ ℓ 𝔲) (hv : HasCorrection hf ħ k 𝔳)
    (he : ℓ ⟨1,hf.one_mem⟩ = k ⟨1,hf.one_mem⟩) :
    𝔲 =ᵐ[ρ] 𝔳 ∧ dualIntercept q s ħ w hf ℓ = dualIntercept q s ħ w hf k ∧ ℓ = k := by
  obtain ⟨a,ha,_⟩ := shift hmin hΓ hħ hρ hI hs hk hu hv
  have heq : 𝔲 =ᵐ[ρ] 𝔳 := by
    by_cases hne : ρ = 0
    · simp [hne, EventuallyEq]
    have h := hu.difference hv (Ω := univ) (a := a) (by simpa using ha)
      ⟨1,hf.one_mem⟩ (by simp)
    rw [he, sub_self] at h
    simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one] at h
    have ha₀ := (mul_eq_zero.mp h.symm).resolve_right
      ((measureReal_ne_zero_iff hf.dens_ne_top).mpr (Measure.measure_univ_ne_zero.mpr hne))
    rw [ha₀] at ha
    exact ha.mono fun _ hx => sub_eq_zero.mp hx
  refine ⟨heq, by rw [dualIntercept,dualIntercept,he],?_⟩
  ext g
  rw [hu.value, hv.value]
  exact congrArg _ (integral_congr_ae (heq.mono fun _ hx => congrArg (· * _) hx))


omit hr hi hΓ hmin hI hρ hħ in
private lemma local_test (hf : SqrtDens f ρ) {Ω : Set (X d)}
    (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hp : ∀ x ∈ Ω, ∃ r > 0, ∃ δ > 0, ∀ᵐ y, y ∈ Metric.ball x r → δ < f y) :
    ∃ g : hf.multipliers, (∀ᵐ x ∂ρ, x ∉ Ω → g.val x = 0) ∧ 0 < ∫ x, g.val x ∂ρ := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,δ,hδ,hb⟩ := hp x hx
  obtain ⟨u,hu,hs,hu₀,ht⟩ := exists_bl_approx ho
  obtain ⟨n,hn⟩ := ((ht x hx).eventually (lt_mem_nhds zero_lt_one)).exists
  let _ : IsFiniteMeasure ρ := ⟨lt_top_iff_ne_top.mpr hf.dens_ne_top⟩
  have hi : Integrable (u n) ρ :=
    Integrable.of_bound (hu n).continuous.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hu₀ n y).1]; exact (hu₀ n y).2)
  refine ⟨⟨u n,hf.bl_mem (hu n)⟩,ae_of_all _ (hs n),
    (integral_pos_iff_support_of_nonneg (fun _ => (hu₀ n _).1) hi).mpr ?_⟩
  have ho' := (hu n).continuous.isOpen_support.inter (Metric.isOpen_ball (x := x) (ε := r))
  have hpos := ho'.measure_pos volume ⟨x, ne_of_gt hn, Metric.mem_ball_self hr⟩
  by_contra! hz
  have he := measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp hz)
  rw [hf.dens,ae_withDensity_iff (hf.meas.pow_const 2).ennreal_ofReal] at he
  apply hpos.ne'
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [he,hb] with y he' hy hm
  exact he' (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hδ.trans (hy hm.2)))).ne' hm.1

omit hI in
/-- Local form of the removal formula for all nonnegative weighted multipliers
supported in a connected open set where √ρ is locally bounded away from zero.
The density need not be indecomposable globally. -/
theorem local_simultaneous {Ω : Set (X d)} (ho : IsOpen Ω) (hc : IsConnected Ω)
    (hp : ∀ x ∈ Ω, ∃ r > 0, ∃ δ > 0, ∀ᵐ y, y ∈ Metric.ball x r → δ < f y) :
    ∃ (ℓ : hf.multipliers →ₗ[ℝ] ℝ) (𝔲 : X d → ℝ),
      Supports q s ħ w ρ ℓ ∧ HasCorrection hf ħ ℓ 𝔲 ∧
      ∀ g : hf.multipliers, (∀ᵐ x ∂ρ, x ∉ Ω → g.val x = 0) → (∀ᵐ x ∂ρ, 0 ≤ g.val x) →
        removalRate q s ħ w ρ g.val = ((hf.weizLinear ħ g + ∫ x, 𝔲 x * g.val x ∂ρ : ℝ) : EReal) ∧
        Tendsto (removalQuot q s ħ w ρ g.val) (𝓝[>] 0)
          (𝓝 (hf.weizLinear ħ g + ∫ x, 𝔲 x * g.val x ∂ρ)) := by
  obtain ⟨g₀,hs₀,hp₀⟩ := local_test hf ho hc.nonempty hp
  have hfd := Γ.sqrtDens (hΓ.kinetic_ne_top hħ) hΓ.dens_fin
  rw [hρ] at hfd
  have hp' : ∀ x ∈ Ω, ∃ r > 0, ∃ δ > 0, ∀ᵐ y, y ∈ Metric.ball x r → δ < Γ.sqrtD y := by
    intro x hx
    obtain ⟨r,hr,δ,hδ,hx'⟩ := hp x hx
    refine ⟨r,hr,δ,hδ,?_⟩
    filter_upwards [hf.ae_eq_of_dens hfd,hx'] with y he hy hm
    rw [← he]
    exact hy hm
  have hconst : ∀ (ℓ k : hf.multipliers →ₗ[ℝ] ℝ) (𝔲 𝔳 : X d → ℝ),
      Supports q s ħ w ρ ℓ → Supports q s ħ w ρ k →
      HasCorrection hf ħ ℓ 𝔲 → HasCorrection hf ħ k 𝔳 →
      ∃ a : ℝ, ∀ᵐ x ∂ρ, x ∈ Ω → 𝔲 x - 𝔳 x = a := by
    intro ℓ k 𝔲 𝔳 hs hk hu hv
    have h := (hmin ℓ k 𝔲 𝔳 hs hk hu hv).dualSum hu.meas hv.meas
      (by rw [hρ]; exact hu.integrable) (by rw [hρ]; exact hv.integrable)
    rw [← hρ]
    exact h.local_constant (hu.meas.sub hv.meas) (hΓ.kinetic_ne_top hħ) hΓ.dens_fin
      ho hc.isPreconnected hp'
  obtain ⟨ℓ,𝔲,hs,hu,_,hall⟩ := hr.local_minimum hi Ω g₀ hs₀ hp₀ hconst
  exact ⟨ℓ,𝔲,hs,hu,hall⟩

end CorrectionExists
end GCOT.GC
