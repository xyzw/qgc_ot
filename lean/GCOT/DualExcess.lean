import GCOT.DualSupport
import GCOT.DualRay
import GCOT.PaperPrelim

/-!
# The excess bound from a supporting functional

We use the first variation under independent removal and test the support
against the normalized one-particle wave g √ρ. No positivity of g or lower
bound on ρ is needed.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section
namespace GCOT.GC

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)}
    {S : Submodule ℝ (X d → ℝ)} {ℓ : S →ₗ[ℝ] ℝ} {Γ : GC d q s} {g : X d → ℝ}

/-- Derivative of the von Weizsäcker term in direction ηρ for bounded
Lipschitz η, in the coordinates of `removalFirst`. -/
def weizDerivative (ħ : ℝ) (Γ : GC d q s) (η : X d → ℝ) : ℝ :=
  ħ^2 * ∑ i, ∫ x, (trFlow d (coord i)).deriv Γ.sqrtD x *
    (η x * (trFlow d (coord i)).deriv Γ.sqrtD x +
      (fderiv ℝ η x (coord i)) * Γ.sqrtD x)

/-- Write the supporting inequality in affine form, including the intercept. -/
lemma Supports.affine (hs : Supports q s ħ w ρ ℓ) (h1 : (1 : X d → ℝ) ∈ S)
    (f : S) (hp : ∀ x, 0 ≤ f.val x)
    (hf : universalF d q s ħ w (ρ.withDensity fun x => ENNReal.ofReal (f.val x)) ≠ ∞) :
    (universalF d q s ħ w ρ).toReal - ℓ ⟨1,h1⟩ + ℓ f ≤
      (universalF d q s ħ w (ρ.withDensity fun x => ENNReal.ofReal (f.val x))).toReal := by
  let u : S := ⟨1,h1⟩
  have hd : removedDens ρ (u-f).val 1 = ρ.withDensity fun x => ENNReal.ofReal (f.val x) := by
    simp [removedDens, u]
  have h := hs (u-f) 1 one_pos (by intro x; simp [u, hp x]) (hd.symm ▸ hf)
  rw [hd, map_sub, one_mul, sub_sub_eq_add_sub, add_sub_right_comm] at h
  exact h

theorem Supports.raySupport (hs : Supports q s ħ w ρ ℓ) (h1 : (1 : X d → ℝ) ∈ S) :
    RaySupport q s ħ w ρ ((universalF d q s ħ w ρ).toReal - ℓ ⟨1,h1⟩) := by
  intro a ha hf
  let u : S := ⟨1,h1⟩
  have hd : (ρ.withDensity fun x => ENNReal.ofReal ((a • u).val x)) = ENNReal.ofReal a • ρ := by
    simp [u, withDensity_const]
  have h := hs.affine h1 (a • u) (by intro x; simpa [u] using ha) (hd.symm ▸ hf)
  rw [hd, map_smul, smul_eq_mul] at h
  rw [sub_sub_cancel]
  exact h

/-- Supporting inequality for any unnormalized sector whose density is fρ.
For a zero trace the support vanishes in this nonnegative direction. -/
theorem Supports.sector_le (hs : Supports q s ħ w ρ ℓ) (h1 : (1 : X d → ℝ) ∈ S)
    (hF : universalF d q s ħ w ρ ≠ ∞) (f : S) (hm : Measurable f.val)
    (hp : ∀ x, 0 ≤ f.val x) {n : ℕ} (C : Comp d q s n)
    (hd : C.dens = ρ.withDensity fun x => ENNReal.ofReal (f.val x))
    (he : C.energy ħ w ≠ ∞) :
    ((universalF d q s ħ w ρ).toReal - ℓ ⟨1,h1⟩) * C.trace.toReal + ℓ f ≤
      (C.energy ħ w).toReal := by
  by_cases hz : C.trace = 0
  · have h0 : (ρ.withDensity fun x => ENNReal.ofReal (f.val x)) = 0 := by
      rw [← hd, ← Measure.measure_univ_eq_zero, Comp.dens_univ, hz, mul_zero]
    have hd' : removedDens ρ (-f).val 1 = ρ := by
      have hh : (fun x => ENNReal.ofReal (1 - 1 * (-f).val x)) =
          (1 : X d → ℝ≥0∞) + (fun x => ENNReal.ofReal (f.val x)) := by
        ext x
        simp [ENNReal.ofReal_add zero_le_one (hp x)]
      rw [removedDens, hh, withDensity_add_left measurable_one, withDensity_one, h0, add_zero]
    have h := hs (-f) 1 one_pos (by
      intro x
      simp only [one_mul, Submodule.coe_neg, Pi.neg_apply]
      linarith [hp x]) (hd'.symm ▸ hF)
    rw [hd', map_neg, one_mul] at h
    rw [hz, ENNReal.toReal_zero, mul_zero, zero_add]
    linarith [ENNReal.toReal_nonneg (a := C.energy ħ w)]
  let c := (C.trace⁻¹).toNNReal
  have hc : (c : ℝ≥0∞) = C.trace⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hz)
  have ht : (single n (C.smul c)).tot = 1 := by
    rw [tot_single, Comp.trace_smul, hc, ENNReal.inv_mul_cancel hz C.trace_ne_top]
  let k := (c : ℝ) • f
  have hd' : (single n (C.smul c)).dens =
      ρ.withDensity fun x => ENNReal.ofReal (k.val x) := by
    rw [dens_single, Comp.dens_smul, hd, ENNReal.smul_def, ← withDensity_smul _ hm.ennreal_ofReal]
    congr 1
    ext x
    simp [k, ENNReal.ofReal_mul c.coe_nonneg]
  have hle : universalF d q s ħ w (ρ.withDensity fun x => ENNReal.ofReal (k.val x)) ≤
      c * C.energy ħ w := by
    refine iInf_le_of_le _ (iInf_le_of_le ht (iInf_le_of_le hd' ?_))
    rw [energy_single, Comp.energy_smul]
  have hcf := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := c)) he
  have h := (hs.affine h1 k (fun x => mul_nonneg c.coe_nonneg (hp x))
    (ne_top_of_le_ne_top hcf hle)).trans (ENNReal.toReal_mono hcf hle)
  unfold k at h
  rw [map_smul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] at h
  have hct : (c : ℝ) * C.trace.toReal = 1 := by
    rw [← ENNReal.coe_toReal, ← ENNReal.toReal_mul, hc,
      ENNReal.inv_mul_cancel hz C.trace_ne_top, ENNReal.toReal_one]
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ C.trace.toReal from ENNReal.toReal_nonneg)
  linear_combination hh + ((C.energy ħ w).toReal - ℓ f) * hct

private lemma bl_reg {f : X d → ℝ} (hg : BL g) (i : Fin d)
    (hr : (trFlow d (coord i)).Reg f) :
    (trFlow d (coord i)).Reg (fun x => g x * f x) := by
  obtain ⟨⟨L,hL⟩,M,hM⟩ := hg
  exact hr.smul_bl hL.continuous.measurable hM (bl_shift hL i)

private lemma grad_fin_one (hg : BL g) (hd : ρ univ ≠ ∞) (i : Fin d) :
    (∫⁻ x, ‖lineDeriv ℝ g x (coord i)‖ₑ ^ 2 ∂ρ) ≠ ∞ := by
  obtain ⟨⟨L,hL⟩,_⟩ := hg
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (L:ℝ)^2)) hd)
  rw [← lintegral_const]
  refine lintegral_mono fun x => ?_
  rw [Flow.enorm_sq_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_lineDeriv_le_of_lipschitz (𝕜 := ℝ) hL).trans
      (mul_le_of_le_one_right L.coe_nonneg (norm_coord_le i))) 2)

private lemma product_one {f : X d → ℝ} (hr : SqrtDens f ρ) (hg : BL g) (i : Fin d) :
    let τ := trFlow d (coord i)
    (τ.energy (fun x => g x * f x)).toReal =
      (∫ x, τ.deriv f x * (g x ^ 2 * τ.deriv f x +
        (fderiv ℝ (fun y => g y ^ 2) x (coord i)) * f x)) +
      (∫⁻ x, ‖lineDeriv ℝ g x (coord i)‖ₑ ^ 2 ∂ρ).toReal := by
  intro τ
  have hgf := bl_reg hg i (hr.reg i)
  have hL := hg.1.choose_spec
  let H := fun x => (f x)^2 * (lineDeriv ℝ g x (coord i))^2
  have hm : Measurable H := (hr.meas.pow_const 2).mul
    ((measurable_lineDeriv hg.continuous).pow_const 2)
  have hμ : (∫⁻ x, ‖lineDeriv ℝ g x (coord i)‖ₑ ^ 2 ∂ρ) =
      ∫⁻ x, ENNReal.ofReal (H x) := by
    rw [hr.dens, lintegral_withDensity_eq_lintegral_mul _
      (hr.meas.pow_const 2).ennreal_ofReal
      ((measurable_lineDeriv hg.continuous).eNorm.pow_const 2)]
    simp only [Pi.mul_apply, H, ENNReal.ofReal_mul (sq_nonneg _), Flow.enorm_real_sq]
  have hpos : ∀ᵐ x, 0 ≤ H x := Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi : Integrable H := by
    refine ⟨hm.aestronglyMeasurable, lt_top_iff_ne_top.mpr ?_⟩
    refine (lintegral_congr_ae ?_).trans_ne (hμ.symm.trans_ne (grad_fin_one hg hr.fin i))
    filter_upwards [hpos] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
  let D := τ.deriv (fun x => g x * f x)
  have hD : Measurable D := Flow.measurable_deriv _
  have hmem : MemLp D 2 volume := Flow.memLp_two hD (hgf.lintegral_deriv.trans_ne hgf.en)
  have hDi : Integrable (fun x => D x ^ 2) := by
    simp_rw [sq]
    exact hmem.integrable_mul hmem
  have he : (τ.energy (fun x => g x * f x)).toReal = ∫ x, D x ^ 2 := by
    rw [← hgf.lintegral_deriv, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) (hD.pow_const 2).aestronglyMeasurable]
    simp only [D, τ, Flow.enorm_real_sq]
  rw [he, hμ, ← integral_eq_lintegral_of_nonneg_ae hpos hm.aestronglyMeasurable,
    ← sub_eq_iff_eq_add, ← integral_sub hDi hi]
  refine integral_congr_ae ?_
  filter_upwards [(hr.reg i).deriv_smul (G := g) hgf, ae_hasDerivAt_shift hL i,
    hL.ae_differentiableAt (μ := volume)] with x hx he' hd
  have hdx : D x = lineDeriv ℝ g x (coord i) * f x + g x * τ.deriv f x := hx _ he'
  rw [hdx, fderiv_fun_pow 2 hd]
  have hz (r : ℝ) (T : X d →L[ℝ] ℝ) (v : X d) : (r • T) v = r * T v := rfl
  simp only [H, hd.lineDeriv_eq_fderiv, hz,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- The product rule separates the derivative from the weighted gradient. -/
theorem weiz_product (Γ : GC d q s) (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞)
    (hg : BL g) :
    ħ^2 * (weiz (fun x => g x * Γ.sqrtD x)).toReal =
      Γ.weizDerivative ħ (fun x => g x ^ 2) + ħ^2 * (∫⁻ x, gradSq g x ∂Γ.dens).toReal := by
  have hr := Γ.sqrtDens hk hd
  unfold weiz weizDerivative gradSq
  rw [← mul_add, lintegral_finsetSum _ fun i _ =>
    (measurable_lineDeriv hg.continuous).eNorm.pow_const 2,
    ENNReal.toReal_sum (fun i _ => (bl_reg hg i (hr.reg i)).en),
    ENNReal.toReal_sum (fun i _ => grad_fin_one hg hd i), ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => product_one hr hg i)

/-- Testing the support against the one-particle wave g √ρ is valid on
the weighted Sobolev domain, even with zeros and changes of sign. -/
theorem Supports.one_kinetic [NeZero q] (hs : Supports q s ħ w ρ ℓ)
    (h1 : (1 : X d → ℝ) ∈ S) (hF : universalF d q s ħ w ρ ≠ ∞)
    {f : X d → ℝ} (hr : SqrtDens f ρ) (hg : Measurable g) (hb : ∃ M, ∀ x, |g x| ≤ M)
    (hreg : ∀ i, (trFlow d (coord i)).Reg fun x => g x * f x)
    (h2 : (fun x => g x ^ 2) ∈ S) :
    ((universalF d q s ħ w ρ).toReal - ℓ ⟨1,h1⟩) *
      (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂ρ).toReal + ℓ ⟨_,h2⟩ ≤
        ħ^2 * (weiz (fun x => g x * f x)).toReal := by
  let u := fun x => g x * f x
  have hu : Measurable u := hg.mul hr.meas
  have hm := (hg.pow_const 2).ennreal_ofReal
  have hD := (hr.meas.pow_const 2).ennreal_ofReal
  have he : (∫⁻ x, ‖u x‖ₑ ^ 2) = ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂ρ := by
    rw [hr.dens, lintegral_withDensity_eq_lintegral_mul _ hD hm]
    refine lintegral_congr fun x => ?_
    simp only [u, Flow.enorm_real_sq, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
      Pi.mul_apply, mul_comm]
  have hfin : (∫⁻ x, ‖u x‖ₑ ^ 2) ≠ ∞ := by
    obtain ⟨M,hM⟩ := hb
    rw [he]
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M^2)) hr.dens_ne_top)
    rw [← lintegral_const]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM x) 2)
  let C := oneComp s hu hfin (0 : Fin q)
  have hc : C.dens = ρ.withDensity fun x => ENNReal.ofReal (g x ^ 2) := by
    refine Comp.measure_ext_lintegral fun φ hφ => ?_
    unfold C
    rw [oneComp_dens _ _ _ hφ, lintegral_withDensity_eq_lintegral_mul _ hm hφ, hr.dens,
      lintegral_withDensity_eq_lintegral_mul _ hD (hm.mul hφ)]
    refine lintegral_congr fun x => ?_
    simp only [u, Flow.enorm_real_sq, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), Pi.mul_apply]
    ring
  have hce : C.energy ħ w = ENNReal.ofReal (ħ ^ 2) * weiz u := by
    rw [Comp.energy, Comp.cost_zero_one, add_zero, oneComp_kinetic]
  have hwz : weiz u ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ => (hreg i).en
  have hcle := hs.sector_le h1 hF ⟨_,h2⟩ (hg.pow_const 2)
    (fun x => sq_nonneg _) C hc (hce.trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwz))
  have ht : C.trace = ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂ρ :=
    (oneComp_trace _ _ _).trans he
  rw [ht, hce, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hcle
  unfold u at hcle
  exact hcle

/-- The one-particle sector tested with the signed wave g √ρ. -/
theorem Supports.one_upper [NeZero q] (hs : Supports q s ħ w Γ.dens ℓ)
    (h1 : (1 : X d → ℝ) ∈ S) (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞)
    (hF : universalF d q s ħ w Γ.dens ≠ ∞)
    (hg : BL g) (h2 : (fun x => g x ^ 2) ∈ S) :
    ℓ ⟨_,h2⟩ - Γ.weizDerivative ħ (fun x => g x ^ 2) ≤
      ħ^2 * (∫⁻ x, gradSq g x ∂Γ.dens).toReal -
        ((universalF d q s ħ w Γ.dens).toReal - ℓ ⟨1,h1⟩) *
          (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂Γ.dens).toReal := by
  have hcle := hs.one_kinetic h1 hF (Γ.sqrtDens hk hd) hg.continuous.measurable hg.2
    (fun i => bl_reg hg i (Γ.reg_sqrtD hk hd i)) h2
  rw [weiz_product Γ hk hd hg] at hcle
  linarith

/-- The lower bound extends to all nonnegative bounded Lipschitz tests in S. -/
theorem Supports.excess_le (hs : Supports q s ħ w Γ.dens ℓ)
    (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hg : BL g) (hp : ∀ x, 0 ≤ g x) (hS : g ∈ S) :
    ħ^2 * (∫⁻ x, ENNReal.ofReal (g x) * Γ.theta x).toReal +
      (∫⁻ p, ENNReal.ofReal (g p.1) * w (p.1 - p.2) ∂Γ.pairS).toReal ≤
      ℓ ⟨_,hS⟩ - Γ.weizDerivative ħ g := by
  have hm := EReal.coe_le_coe_iff.mp
    ((h.exc_removal hħ hw hwe hg hp).1.trans (hs.rate_le ⟨_,hS⟩))
  unfold removalFirst at hm
  unfold weizDerivative
  linarith

/-- Both inequalities in `eq:dual_upper` for bounded Lipschitz multipliers.
The middle term is given directly by the supporting functional. -/
theorem Supports.dual_upper [NeZero q] (hs : Supports q s ħ w Γ.dens ℓ)
    (h1 : (1 : X d → ℝ) ∈ S) (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hg : BL g) (h2 : (fun x => g x ^ 2) ∈ S) :
    ħ^2 * (∫⁻ x, ENNReal.ofReal (g x ^ 2) * Γ.theta x).toReal +
      (∫⁻ p, ENNReal.ofReal (g p.1 ^ 2) * w (p.1 - p.2) ∂Γ.pairS).toReal ≤
        ℓ ⟨_,h2⟩ - Γ.weizDerivative ħ (fun x => g x ^ 2) ∧
    ℓ ⟨_,h2⟩ - Γ.weizDerivative ħ (fun x => g x ^ 2) ≤
      ħ^2 * (∫⁻ x, gradSq g x ∂Γ.dens).toReal -
        ((universalF d q s ħ w Γ.dens).toReal - ℓ ⟨1,h1⟩) *
          (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂Γ.dens).toReal :=
  ⟨hs.excess_le h hħ hw hwe (hg.pow 2) (fun _ => sq_nonneg _) h2,
   hs.one_upper h1 (h.kinetic_ne_top hħ) h.dens_fin
     (h.energy_eq.symm.trans_ne h.energy_fin) hg h2⟩

end GCOT.GC
