import GCOT.DualSupport
import GCOT.DualRay
import GCOT.AmplitudeDrop

/-!
# Finite segments on the weighted multiplier space

Localize a state of density (1 + δ)ρ by independent thinning. The fiber
contraction inequality controls the retained kinetic energy by the scalar
amplitude energy. The latter is finite by a Lipschitz estimate on a cone,
including the vertex where the density vanishes.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section
namespace GCOT

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)}
    {f g : X d → ℝ}

namespace SqrtDens

/-- Bounded measurable representatives of the paper's multiplier space.
Values on ρ-null sets do not affect the supporting inequality. -/
def multipliers (hf : SqrtDens f ρ) : Submodule ℝ (X d → ℝ) where
  carrier := {g | Measurable g ∧ (∃ M : ℝ, ∀ x, |g x| ≤ M) ∧
    ∀ i, (trFlow d (coord i)).Reg fun x => g x * f x}
  zero_mem' := by
    refine ⟨measurable_zero, ⟨0, by simp⟩, fun i => ?_⟩
    exact ((hf.reg i).deriv_const_mul 0).1
  add_mem' := by
    rintro g k ⟨hm,⟨M,hM⟩,hg⟩ ⟨hn,⟨N,hN⟩,hk⟩
    refine ⟨hm.add hn, ⟨M+N, fun x => (abs_add_le _ _).trans (add_le_add (hM x) (hN x))⟩,
      fun i => ?_⟩
    simp only [Pi.add_apply, add_mul]
    exact (hg i).add (hk i)
  smul_mem' := by
    rintro c g ⟨hm,⟨M,hM⟩,hg⟩
    refine ⟨hm.const_mul c, ⟨|c| * M, fun x => ?_⟩, fun i => ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact ((hg i).deriv_const_mul c).1

lemma bl_mem (hf : SqrtDens f ρ) (hg : BL g) : g ∈ hf.multipliers := by
  refine ⟨hg.continuous.measurable, hg.2, fun i => ?_⟩
  exact (hf.reg i).smul_bl hg.continuous.measurable hg.2.choose_spec
    (bl_shift hg.1.choose_spec i)

lemma one_mem (hf : SqrtDens f ρ) : (1 : X d → ℝ) ∈ hf.multipliers :=
  hf.bl_mem (BL.const 1)

lemma ae_eq_of_dens (hf : SqrtDens f ρ) (hg : SqrtDens g ρ) : f =ᵐ[volume] g := by
  have h := (withDensity_eq_iff_of_sigmaFinite
    (hf.meas.pow_const 2).ennreal_ofReal.aemeasurable
    (hg.meas.pow_const 2).ennreal_ofReal.aemeasurable).mp (hf.dens.symm.trans hg.dens)
  filter_upwards [h] with x hx
  have he := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at he
  nlinarith [hf.nonneg x, hg.nonneg x]

private def cone : Set ℂ := {z | 0 ≤ z.re ∧ z.re / 2 ≤ z.im ∧ z.im ≤ 2 * z.re}
private def geom (z : ℂ) := Real.sqrt (z.re * z.im)

private lemma geom_lip : LipschitzOnWith 4 geom cone := by
  have lower (z : ℂ) (hz : z ∈ cone) : z.re / 2 ≤ geom z := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_le_mul_of_nonneg_left hz.2.1 hz.1]
  have sqr (z : ℂ) (hz : z ∈ cone) : geom z ^ 2 = z.re * z.im :=
    Real.sq_sqrt (mul_nonneg hz.1 (by linarith [hz.1, hz.2.1]))
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, dist_eq_norm]
  norm_num
  have hsum := add_le_add (lower x hx) (lower y hy)
  have hn : 0 ≤ geom x + geom y := by linarith [hx.1, hy.1]
  rcases hn.eq_or_lt with he|hp
  · have hx0 : 0 ≤ geom x := Real.sqrt_nonneg _
    have hy0 : 0 ≤ geom y := Real.sqrt_nonneg _
    rw [show geom x - geom y = 0 by linarith, abs_zero]
    positivity
  rw [← mul_le_mul_iff_left₀ hp, ← abs_of_pos hp, ← abs_mul, mul_comm (geom x - geom y), ← sq_sub_sq,
      sqr x hx, sqr y hy, abs_of_pos hp]
  have hr : |x.re - y.re| ≤ ‖x-y‖ := Complex.abs_re_le_norm _
  have hi : |x.im - y.im| ≤ ‖x-y‖ := Complex.abs_im_le_norm _
  rw [show x.re*x.im - y.re*y.im = (x.re-y.re)*x.im + y.re*(x.im-y.im) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ x.im by linarith [hx.1,hx.2.1]),
    abs_of_nonneg hy.1]
  have ha := mul_le_mul hr hx.2.2 (by linarith [hx.1,hx.2.1]) (norm_nonneg _)
  have hb := mul_le_mul_of_nonneg_left hi hy.1
  nlinarith [mul_le_mul_of_nonneg_left
    (show 2*x.re+y.re ≤ 4*(geom x+geom y) by linarith [hy.1]) (norm_nonneg (x-y))]

lemma cut_reg (hf : SqrtDens f ρ) (hg : g ∈ hf.multipliers)
    {t : ℝ} (ht : ∀ x, |t * g x| ≤ 1/2) (i : Fin d) :
    (trFlow d (coord i)).Reg (fun x => Removal.cut g t x * f x) := by
  have h1 := hf.reg i
  have h2 := h1.add (((hg.2.2 i).deriv_const_mul (-t)).1)
  let u := Flow.cpl f (fun x => f x + -t * (g x * f x))
  have hu : ∀ x, u x ∈ cone := by
    intro x
    refine ⟨hf.nonneg x, ?_, ?_⟩ <;> simp only [u, Flow.cpl] <;>
      nlinarith [hf.nonneg x, mul_le_mul_of_nonneg_right (abs_le.mp (ht x)).1 (hf.nonneg x),
        mul_le_mul_of_nonneg_right (abs_le.mp (ht x)).2 (hf.nonneg x)]
  have hm : Measurable geom := by unfold geom; fun_prop
  have he : (fun x => Removal.cut g t x * f x) = geom ∘ u := by
    funext x
    simp only [Removal.cut, Function.comp_apply, geom, u, Flow.cpl]
    rw [show f x * (f x + -t * (g x * f x)) = (1-t*g x)*f x^2 by ring,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (hf.nonneg x)]
  rw [he]
  exact (h1.cpl h2).comp hm hu (by simp [cone]) (by simp [geom]) geom_lip

end SqrtDens

namespace GC

/-- The scalar amplitude controls the change of energy, with no Lipschitz
hypothesis on the retention function. -/
theorem localization_drop (Γ : GC d q s) (ht : Γ.tot = 1) (hk : Γ.kinetic ≠ ∞)
    (hd : Γ.dens univ ≠ ∞) (ħ : ℝ) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {a : X d → ℝ} (ham : Measurable a) (ha : ∀ x, a x ∈ Icc (0 : ℝ) 1) :
    universalF d q s ħ w (Γ.dens.withDensity fun x => ENNReal.ofReal (a x ^ 2)) +
      ENNReal.ofReal (ħ^2) * weiz Γ.sqrtD ≤
      Γ.energy ħ w + ENNReal.ofReal (ħ^2) * weiz (fun x => a x * Γ.sqrtD x) := by
  have habs (x) : |a x| ≤ 1 := (abs_of_nonneg (ha x).1).trans_le (ha x).2
  choose R htR hdR heR using fun n => Removal.sector (Γ n) ħ hw hwe ham habs
  obtain ⟨D, htD, hdD, heD⟩ := Removal.assemble R ((tsum_congr htR).trans ht) ħ hw
  have hdens : D.dens = Γ.dens.withDensity (fun x => ENNReal.ofReal (a x ^ 2)) := by
    refine Comp.measure_ext_lintegral fun φ hφ => ?_
    rw [hdD φ hφ, lintegral_withDensity_eq_lintegral_mul _
      (ham.pow_const 2).ennreal_ofReal hφ, Γ.lintegral_dens]
    exact tsum_congr fun n => hdR n φ hφ
  have hkin : ∑' n, ∑ i, kinOne (Γ n).μ i (fun z => (a (z.2 i).1 : ℂ) * (Γ n).ψ z) =
      ∑ c, (Γ.obF c).energy fun z => a z.2 • Γ.obV z := by
    simp only [Γ.ob_energy_mul ham]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), tsum_pidx,
      tsum_drop (g := fun n => ∑ i, kinOne (Γ n).μ i (fun z => (a (z.2 i).1 : ℂ) * (Γ n).ψ z))
        (by simp)]
    exact tsum_congr fun n => by unfold kinOne; rfl
  have hdrop : (∑ c, (Γ.obF c).energy (fun z => a z.2 • Γ.obV z)) + weiz Γ.sqrtD ≤
      Γ.kinetic + weiz (fun x => a x * Γ.sqrtD x) := by
    rw [← Γ.ob_kinetic, weiz, weiz, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ =>
      Flow.energy_drop (trFlow d (coord i)) Γ.obM Γ.measurable_obV (Γ.reg_ob hk hd i).sq ham ha
  have hpair : 2⁻¹ * (∫⁻ p, ENNReal.ofReal (a p.1 ^ 2) * ENNReal.ofReal (a p.2 ^ 2) *
      w (p.1 - p.2) ∂Γ.pairS) ≤ Γ.cost w := by
    have hb (x) : ENNReal.ofReal (a x ^ 2) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (by nlinarith [(ha x).1, (ha x).2])
    have hle : (∫⁻ p, ENNReal.ofReal (a p.1 ^ 2) * ENNReal.ofReal (a p.2 ^ 2) *
        w (p.1 - p.2) ∂Γ.pairS) ≤ 2 * Γ.cost w := by
      rw [Γ.two_mul_cost_eq_pairS hw hwe]
      exact lintegral_mono fun p => mul_le_of_le_one_left' (mul_le_one (hb _) (hb _))
    exact (mul_le_mul_right hle _).trans_eq (by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul])
  refine (add_le_add (iInf_le_of_le D (iInf_le_of_le htD
    (iInf_le_of_le hdens (heD.trans (tsum_le_tsum heR))))) le_rfl).trans ?_
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hkin,
    ← lintegral_sum_measure, ← GC.pairS, energy, add_right_comm, ← mul_add,
    add_right_comm _ (Γ.cost w), ← mul_add]
  exact add_le_add (mul_le_mul_right hdrop _) hpair

/-- A measurable retention amplitude is sufficient. Only the product of
the amplitude with the square root of the density needs to be Sobolev. -/
theorem finite_localization (Γ : GC d q s) (ht : Γ.tot = 1) (hk : Γ.kinetic ≠ ∞)
    (hd : Γ.dens univ ≠ ∞) (ħ : ℝ) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hc : Γ.cost w ≠ ∞) {a : X d → ℝ} (ham : Measurable a)
    (ha : ∀ x, a x ∈ Icc (0 : ℝ) 1) (hr : ∀ i, (trFlow d (coord i)).Reg (fun x => a x * Γ.sqrtD x)) :
    universalF d q s ħ w (Γ.dens.withDensity fun x => ENNReal.ofReal (a x ^ 2)) ≠ ∞ := by
  have he : Γ.energy ħ w ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk, hc⟩
  have hf : weiz (fun x => a x * Γ.sqrtD x) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ => (hr i).en
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨he, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf⟩)
    (le_self_add.trans (Γ.localization_drop ht hk hd ħ hw hwe ham ha))

private lemma finite_segment (hf : SqrtDens f ρ) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {δ : ℝ} (hδ : 0 < δ) (hF : universalF d q s ħ w (ENNReal.ofReal (1+δ) • ρ) ≠ ∞)
    (hg : g ∈ hf.multipliers) {t : ℝ} (ht : ∀ x, |t*g x| ≤ min (1/2) δ) :
    universalF d q s ħ w (removedDens ρ g t) ≠ ∞ := by
  have hδ' : 0 < 1 + δ := by linarith
  have hr := hf.scale hδ'.le
  rw [← lt_top_iff_ne_top, universalF] at hF
  simp only [iInf_lt_iff] at hF
  obtain ⟨Γ,htot,hd,he⟩ := hF
  have hd' : Γ.dens univ ≠ ∞ := by rw [hd]; exact hr.dens_ne_top
  have hk : Γ.kinetic ≠ ∞ := by
    intro hx
    have h0 : ENNReal.ofReal (ħ^2) ≠ 0 := by simpa using hħ
    simp [energy,hx,ENNReal.mul_top h0] at he
  have hc : Γ.cost w ≠ ∞ := (ENNReal.add_ne_top.mp he.ne).2
  have hs : Γ.sqrtD =ᵐ[volume] fun x => Real.sqrt (1+δ) * f x :=
    (Γ.sqrtDens hk hd').ae_eq_of_dens (by rw [hd]; exact hr)
  let a (x : X d) := Removal.cut g t x / Real.sqrt (1+δ)
  have ham : Measurable a :=
    (measurable_const.sub (hg.1.const_mul t)).sqrt.div_const _
  have ht' (x) := (ht x).trans (min_le_left _ _)
  have ha (x) : a x ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      (div_le_one (Real.sqrt_pos.mpr hδ')).mpr (Real.sqrt_le_sqrt ?_)⟩
    linarith [(abs_le.mp ((ht x).trans (min_le_right _ _))).1]
  have hasq (x) : (1+δ) * a x ^ 2 = 1-t*g x := by
    unfold a Removal.cut
    rw [div_pow, Real.sq_sqrt hδ'.le, Real.sq_sqrt (by linarith [(abs_le.mp (ht' x)).2])]
    field_simp
  have haρ : Γ.dens.withDensity (fun x => ENNReal.ofReal (a x ^ 2)) = removedDens ρ g t := by
    rw [hd, withDensity_smul_measure, ← withDensity_smul _ (ham.pow_const 2).ennreal_ofReal]
    unfold removedDens
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hδ'.le, hasq]
  rw [← haρ]
  refine Γ.finite_localization htot hk hd' ħ hw hwe hc ham ha fun i => ?_
  apply (hf.cut_reg hg ht' i).congr (ham.mul (Γ.sqrtDens hk hd').meas)
  filter_upwards [hs] with x hx
  rw [Pi.mul_apply, hx, ← mul_assoc, show a x * Real.sqrt (1+δ) = Removal.cut g t x from
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hδ').ne']

/-- Step 2 of relative duality for the whole multiplier space, with no
regularity assumption on the zero set and no particle cutoff. -/
theorem FiniteRay.interior (h : FiniteRay q s ħ w ρ) (hf : SqrtDens f ρ)
    (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) :
    DualInterior q s ħ w ρ hf.multipliers := by
  obtain ⟨δ,hδ,hF⟩ := h
  have hc : 0 < min (1/2) δ := by positivity
  refine ⟨hw, ?_, fun g => g.property.1, ?_⟩
  · have h0 := finite_segment hf hħ hw hwe hδ hF hf.one_mem (t := 0) (by simp [hδ.le])
    simpa [removedDens, withDensity_const] using h0
  intro g
  obtain ⟨M,hM⟩ := g.property.2.1
  have hl : Tendsto (fun t : ℝ => t * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (a := (0:ℝ)) tendsto_id |>.mul_const M)
  filter_upwards [self_mem_nhdsWithin, hl.eventually (gt_mem_nhds hc)] with t ht htM
  have ht' : 0 < t := ht
  have hb (x) : |t * g.val x| ≤ min (1/2) δ := by
    rw [abs_mul, abs_of_pos ht']
    exact (mul_le_mul_of_nonneg_left (hM x) ht'.le).trans (le_of_lt htM)
  exact ⟨fun x => by linarith [(abs_le.mp ((hb x).trans (min_le_left _ _))).2],
    finite_segment hf hħ hw hwe hδ hF g.property hb⟩

/-- In particular, the Coulomb constrained search has a finite removal
rate attained by a supporting functional in every multiplier direction. -/
theorem coulomb_supporting_functional [NeZero q] (hd : 2 ≤ d) (hf : SqrtDens f ρ)
    (hħ : ħ ≠ 0) (g : hf.multipliers) :
    ∃ ℓ : hf.multipliers →ₗ[ℝ] ℝ, Supports q s ħ coul ρ ℓ ∧
      removalRate q s ħ coul ρ g.val = (ℓ g : EReal) ∧
      Tendsto (removalQuot q s ħ coul ρ g.val) (𝓝[>] 0) (𝓝 (ℓ g)) := by
  let _ : IsFiniteMeasure ρ := ⟨lt_top_iff_ne_top.mpr hf.dens_ne_top⟩
  have hi := (finiteRay_coul (q := q) (s := s) hd hf.sqrtH1).interior hf hħ measurable_coul coul_neg
  obtain ⟨ℓ,hs,he⟩ := hi.exists_support g
  refine ⟨ℓ,hs,he,?_⟩
  simpa only [he, EReal.toReal_coe] using hi.limit g

end GC
end GCOT
