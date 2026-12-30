import GCOT.DualRemoval
import GCOT.ExcPointwise

/-!
# The pointwise lower bound for a representing correction

Apply the support to compactly supported Lipschitz squares. Their tested
inequality identifies the order of the excess and interaction densities
without requiring a positive lower bound on the reference density.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section
namespace GCOT.GC.HasCorrection

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)}
    {f 𝔲 : X d → ℝ} {hf : SqrtDens f ρ} {ℓ : hf.multipliers →ₗ[ℝ] ℝ} {Γ : GC d q s}

private lemma pair_test {φ : X d → ℝ≥0∞} (hφ : Measurable φ) (hw : Measurable w) :
    ∫⁻ x, φ x * (ENNReal.ofReal (ħ ^ 2) * Γ.theta x + Γ.pairPot w x) =
      ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, φ x * Γ.theta x) +
      ∫⁻ p, φ p.1 * w (p.1 - p.2) ∂Γ.pairS := by
  rw [Γ.lintegral_pairS hw hφ, ← lintegral_const_mul _ (hφ.fun_mul Γ.measurable_theta),
    ← lintegral_add_right _ (hφ.fun_mul (Γ.measurable_pairPot hw))]
  exact lintegral_congr fun x => by ring

private lemma density_test (hu : HasCorrection hf ħ ℓ 𝔲)
    {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x * (ENNReal.ofReal (𝔲 x) * ENNReal.ofReal (f x ^ 2)) =
      ∫⁻ x, ENNReal.ofReal (𝔲 x) * φ x ∂ρ := by
  rw [hf.dens, lintegral_withDensity_eq_lintegral_mul _ (hf.meas.pow_const 2).ennreal_ofReal
    (hu.meas.ennreal_ofReal.fun_mul hφ)]
  exact lintegral_congr fun x => by simp only [Pi.mul_apply]; ring

private lemma weighted_iff (hu : HasCorrection hf ħ ℓ 𝔲)
    (hΓ : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {g : X d → ℝ} (hg : Measurable g) (hp : ∀ x, 0 ≤ g x) {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    (∫⁻ x, ENNReal.ofReal (g x) * (ENNReal.ofReal (ħ ^ 2) * Γ.theta x + Γ.pairPot w x) ≤
      ∫⁻ x, ENNReal.ofReal (g x) * (ENNReal.ofReal (𝔲 x) * ENNReal.ofReal (f x ^ 2))) ↔
    ħ^2 * (∫⁻ x, ENNReal.ofReal (g x) * Γ.theta x).toReal +
      (∫⁻ p, ENNReal.ofReal (g p.1) * w (p.1 - p.2) ∂Γ.pairS).toReal ≤
        ∫ x, 𝔲 x * g x ∂ρ := by
  have hm := hg.ennreal_ofReal
  have hk := hΓ.kinetic_ne_top hħ
  have hθ : (∫⁻ x, Γ.theta x) ≠ ∞ := by
    rw [Γ.kinetic_eq_weiz_add hk hΓ.dens_fin] at hk
    exact (ENNReal.add_ne_top.mp hk).2
  have hc : Γ.cost w ≠ ∞ := (ENNReal.add_ne_top.mp hΓ.energy_fin).2
  have hle (x) : ENNReal.ofReal (g x) ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hb x))
  have ht : (∫⁻ x, ENNReal.ofReal (g x) * Γ.theta x) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hθ) ?_
    rw [← lintegral_const_mul _ Γ.measurable_theta]
    exact lintegral_mono fun x => mul_le_mul_left (hle x) _
  have hc' : (∫⁻ p, ENNReal.ofReal (g p.1) * w (p.1 - p.2) ∂Γ.pairS) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
      (ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞) hc)) ?_
    rw [Γ.two_mul_cost_eq_pairS hw hwe, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun p => mul_le_mul_left (hle p.1) _
  have hi : Integrable (fun x => 𝔲 x * g x) ρ :=
    hu.integrable.mul_bdd hg.aestronglyMeasurable (c := C)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hn (x) := mul_nonneg (hu.nonneg x) (hp x)
  have hi' : ENNReal.ofReal (∫ x, 𝔲 x * g x ∂ρ) =
      ∫⁻ x, ENNReal.ofReal (𝔲 x) * ENNReal.ofReal (g x) ∂ρ := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    exact lintegral_congr fun x => ENNReal.ofReal_mul (hu.nonneg x)
  rw [pair_test hm hw, hu.density_test hm, ← hi',
    ← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht, hc'⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hc',
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

/-- Pointwise lower bound `eq:dual_excess` for every minimizer with
the given density, including where that density vanishes. -/
theorem dual_excess (hu : HasCorrection hf ħ ℓ 𝔲) (hs : Supports q s ħ w ρ ℓ)
    (hΓ : Γ.IsMinimizer ħ w) (hd : Γ.dens = ρ) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) :
    ∀ᵐ x, ENNReal.ofReal (ħ ^ 2) * Γ.theta x + Γ.pairPot w x ≤
      ENNReal.ofReal (𝔲 x) * ENNReal.ofReal (f x ^ 2) := by
  have hm := hu.meas.ennreal_ofReal.mul (hf.meas.pow_const 2).ennreal_ofReal
  have hi : (∫⁻ x, ENNReal.ofReal (𝔲 x) * ENNReal.ofReal (f x ^ 2)) ≠ ∞ := by
    have hi' := hu.density_test (φ := 1) measurable_one
    simp only [Pi.one_apply, one_mul, mul_one] at hi'
    rw [hi', ← ofReal_integral_eq_lintegral_ofReal hu.integrable (ae_of_all _ hu.nonneg)]
    exact ENNReal.ofReal_ne_top
  have hh := ae_le_of_test
    ((Γ.measurable_theta.const_mul (ENNReal.ofReal (ħ ^ 2))).add (Γ.measurable_pairPot hw))
    hm isOpen_univ (fun _ _ _ => ne_top_of_le_ne_top hi (setLIntegral_le_lintegral _ _)) ?_
  · exact hh.mono fun x hx => hx (mem_univ x)
  intro a ha _ _
  have hg := ha.pow 2
  refine (hu.weighted_iff hΓ hħ hw hwe hg.continuous.measurable (fun _ => sq_nonneg _)
    hg.2.choose_spec).mpr ?_
  have hS : Supports q s ħ w Γ.dens ℓ := by rw [hd]; exact hs
  have h := hS.excess_le hΓ hħ hw hwe hg (fun _ => sq_nonneg _) (hf.bl_mem hg)
  have he := hu.rep ⟨_, hf.bl_mem hg⟩
  rw [LinearMap.sub_apply, hf.weizLinear_bl hΓ hħ hd hg] at he
  exact h.trans_eq he

/-- The weighted inequality in extended nonnegative values permits
unbounded measurable tests as well. -/
theorem dual_lower_lintegral (hu : HasCorrection hf ħ ℓ 𝔲) (hs : Supports q s ħ w ρ ℓ)
    (hΓ : Γ.IsMinimizer ħ w) (hd : Γ.dens = ρ) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, φ x * Γ.theta x) +
      (∫⁻ p, φ p.1 * w (p.1 - p.2) ∂Γ.pairS) ≤ ∫⁻ x, ENNReal.ofReal (𝔲 x) * φ x ∂ρ := by
  rw [← pair_test hφ hw, ← hu.density_test hφ]
  exact lintegral_mono_ae ((hu.dual_excess hs hΓ hd hħ hw hwe).mono fun _ hx =>
    mul_le_mul_right hx _)

/-- The lower inequality in `eq:dual_upper` holds for every bounded
nonnegative measurable weight, including indicator functions. -/
theorem dual_lower (hu : HasCorrection hf ħ ℓ 𝔲) (hs : Supports q s ħ w ρ ℓ)
    (hΓ : Γ.IsMinimizer ħ w) (hd : Γ.dens = ρ) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {g : X d → ℝ} (hg : Measurable g) (hp : ∀ x, 0 ≤ g x) {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    ħ^2 * (∫⁻ x, ENNReal.ofReal (g x) * Γ.theta x).toReal +
      (∫⁻ p, ENNReal.ofReal (g p.1) * w (p.1 - p.2) ∂Γ.pairS).toReal ≤
        ∫ x, 𝔲 x * g x ∂ρ := by
  apply (hu.weighted_iff hΓ hħ hw hwe hg hp hb).mp
  exact lintegral_mono_ae ((hu.dual_excess hs hΓ hd hħ hw hwe).mono fun x hx =>
    mul_le_mul_right hx _)

end GCOT.GC.HasCorrection
