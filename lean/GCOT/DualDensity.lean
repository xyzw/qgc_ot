import GCOT.Sectors
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# A density for the correction to the supporting functional

Steps 4 and 5 of `thm:dual_relative`. A one-sided bound by a finite measure
allows extension to its real L² space by Hahn–Banach. The Hilbert space
representative lies between zero and one, as can be checked on indicators.
Only the representing measures have to be summable over the sectors.
The final result `dual_ac_state` obtains the cancellation in the sector
variation formula from the kinetic energy decomposition for a GC state.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace GCOT.GC.DualDensity

/-- Hahn–Banach across a possibly noninjective map. Domination forces
the functional to vanish on its kernel. -/
private lemma extend {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (j : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] ℝ) (p : F → ℝ)
    (hp : ∀ a : ℝ, 0 < a → ∀ x, p (a • x) = a * p x)
    (ha : ∀ x y, p (x + y) ≤ p x + p y)
    (hb : ∀ x, B x ≤ p (j x)) :
    ∃ l : F →ₗ[ℝ] ℝ, (∀ x, l (j x) = B x) ∧ ∀ y, l y ≤ p y := by
  have hz : p 0 = 0 := by
    have h := hp 2 (by norm_num) 0
    rw [smul_zero] at h
    linarith
  have hk {x y : E} (h : j x = j y) : B x ≤ B y := by
    have ht := hb (x-y)
    rw [map_sub, map_sub, h, sub_self, hz] at ht
    exact sub_nonpos.mp ht
  obtain ⟨r, hr⟩ := j.rangeRestrict.exists_rightInverse_of_surjective j.range_rangeRestrict
  have hj (y : j.range) : j (r y) = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun hr y)
  let f : F →ₗ.[ℝ] ℝ := ⟨j.range, B.comp r⟩
  have hf (y : j.range) : B (r y) ≤ p y.val := (hb _).trans_eq (congrArg p (hj y))
  obtain ⟨l, hl, hl'⟩ := exists_extension_of_le_sublinear f p hp ha hf
  refine ⟨l, fun x => ?_, hl'⟩
  exact (hl (j.rangeRestrict x)).trans
    (le_antisymm (hk (hj (j.rangeRestrict x))) (hk (hj (j.rangeRestrict x)).symm))

variable {α : Type*} [MeasurableSpace α] {S : Submodule ℝ (α → ℝ)} {ν : Measure α}

private def posInt (f : Lp ℝ 2 ν) : ℝ := ∫ x, max (f x) 0 ∂ν

private lemma posInt_hom (a : ℝ) (ha : 0 < a) (f : Lp ℝ 2 ν) :
    posInt (a • f) = a * posInt f := by
  unfold posInt
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a f] with x hx
  simp only [hx, Pi.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ ha.le, mul_zero]

section finite
variable [IsFiniteMeasure ν]

private lemma posInt_add (f g : Lp ℝ 2 ν) : posInt (f + g) ≤ posInt f + posInt g := by
  have hi (u : Lp ℝ 2 ν) := ((Lp.memLp u).integrable (by norm_num)).pos_part
  unfold posInt
  rw [← integral_add (hi f) (hi g)]
  refine integral_mono_ae (hi _) ((hi f).add (hi g)) ?_
  filter_upwards [Lp.coeFn_add f g] with x hx
  simp only [hx, Pi.add_apply]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

private lemma posInt_bound (f : Lp ℝ 2 ν) :
    posInt f ≤ ‖Lp.const 2 ν (1 : ℝ)‖ * ‖f‖ := by
  have hf := (Lp.memLp f).integrable (by norm_num)
  calc
    posInt f ≤ ∫ x, |f x| ∂ν :=
      integral_mono hf.pos_part hf.abs fun x => max_le (le_abs_self _) (abs_nonneg _)
    _ = inner ℝ (Lp.const 2 ν (1 : ℝ)) |f| := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const 2 ν (1 : ℝ), Lp.coeFn_abs f] with x h₁ h₂
      simp only [h₁, h₂, Real.inner_apply, Function.const_apply, one_mul]
    _ ≤ _ := by simpa only [norm_abs_eq_norm] using real_inner_le_norm (Lp.const 2 ν (1 : ℝ)) |f|

private lemma riesz (l : Lp ℝ 2 ν →ₗ[ℝ] ℝ) (hl : ∀ f, l f ≤ posInt f) :
    ∃ u : Lp ℝ 2 ν, ∀ f : Lp ℝ 2 ν, l f = ∫ x, u x * f x ∂ν := by
  have hn (f : Lp ℝ 2 ν) : ‖l f‖ ≤ ‖Lp.const 2 ν (1 : ℝ)‖ * ‖f‖ := by
    have hb (g) := (hl g).trans (posInt_bound g)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨neg_le.mp (by simpa only [map_neg, norm_neg] using hb (-f)), hb f⟩
  let L := l.mkContinuous _ hn
  refine ⟨(InnerProductSpace.toDual ℝ (Lp ℝ 2 ν)).symm L, fun f => ?_⟩
  simp_rw [← Real.inner_apply, ← L2.inner_def, InnerProductSpace.toDual_symm_apply]
  rfl

private lemma bounds (u : Lp ℝ 2 ν)
    (hu : ∀ f : Lp ℝ 2 ν, (∫ x, u x * f x ∂ν) ≤ posInt f) :
    (∀ᵐ x ∂ν, 0 ≤ u x) ∧ (∀ᵐ x ∂ν, u x ≤ 1) := by
  have hi := (Lp.memLp u).integrable (by norm_num)
  have h (s : Set α) (hs : MeasurableSet s) (c : ℝ) :
      (∫ x in s, u x ∂ν) * c ≤ ∫ _ in s, max c 0 ∂ν := by
    let g := s.indicator (fun _ => c)
    have hg : MemLp g 2 ν := (memLp_const c).indicator hs.nullMeasurableSet
    have he : (∫ x, u x * hg.toLp g x ∂ν) = (∫ x in s, u x ∂ν) * c := by
      rw [← integral_mul_const, ← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with x hx
      by_cases hxs : x ∈ s <;> simp [hx, g, hxs]
    have hp : posInt (hg.toLp g) = ∫ _ in s, max c 0 ∂ν := by
      rw [posInt, ← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with x hx
      by_cases hxs : x ∈ s <;> simp [hx, g, hxs]
    exact he.symm.trans_le ((hu _).trans_eq hp)
  constructor
  · apply ae_nonneg_of_forall_setIntegral_nonneg hi
    intro s hs _
    simpa using h s hs (-1)
  · apply ae_le_of_forall_setIntegral_le hi (integrable_const (1 : ℝ))
    intro s hs _
    simpa using h s hs 1

/-- A signed-test comparison with a finite measure gives a positive
representing measure dominated by that same measure. No density assumption
on the subspace of test functions is required. -/
theorem dominated_measure (B : S →ₗ[ℝ] ℝ)
    (h2 : ∀ g : S, MemLp g.val 2 ν)
    (hb : ∀ g : S, B g ≤ ∫ x, max (g.val x) 0 ∂ν) :
    ∃ β : Measure α, β ≤ ν ∧ ∀ g : S, B g = ∫ x, g.val x ∂β := by
  let j : S →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun := fun g => (h2 g).toLp g.val
      map_add' := fun g k => MemLp.toLp_add (h2 g) (h2 k)
      map_smul' := fun c g => MemLp.toLp_const_smul c (h2 g) }
  have he (g : S) : ⇑(j g) =ᵐ[ν] g.val := (h2 g).coeFn_toLp
  have hp (g : S) : B g ≤ posInt (j g) := by
    refine (hb g).trans_eq (integral_congr_ae ?_)
    filter_upwards [he g] with x hx using by rw [hx]
  obtain ⟨l, hj, hl⟩ := extend j B posInt posInt_hom posInt_add hp
  obtain ⟨u, hu⟩ := riesz l hl
  obtain ⟨hn, h₁⟩ := bounds u (fun f => (hu f).symm.trans_le (hl f))
  let b := fun x => ENNReal.ofReal (u x)
  have hm : Measurable b := (Lp.stronglyMeasurable u).measurable.ennreal_ofReal
  refine ⟨ν.withDensity b, ?_, fun g => ?_⟩
  · refine le_trans (withDensity_mono (g := 1) ?_) withDensity_one.le
    filter_upwards [h₁] with x hx using (ENNReal.ofReal_le_ofReal hx).trans_eq ENNReal.ofReal_one
  · rw [← hj, hu, integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hn, he g] with x hx hx' using by simp [b, ENNReal.toReal_ofReal hx, hx']

end finite
omit [MeasurableSpace α] in
/-- Positivity controls the remainder by the tail tested against one.
A pointwise partition of unity alone would not suffice, because continuity
of the supporting functional under monotone limits is not yet known. -/
theorem sector_sum (Q : S →ₗ[ℝ] ℝ) (one : S) (h1 : one.val = 1)
    (hq : ∀ g : S, (∀ x, 0 ≤ g.val x) → 0 ≤ Q g)
    (R : ℕ → S) (hR : ∀ (T : Finset ℕ) x, ∑ n ∈ T, (R n).val x ≤ 1)
    (hs : HasSum (fun n => Q (R n)) (Q one))
    (g : S) {C : ℝ} (hg : ∀ x, |g.val x| ≤ C)
    (G : ℕ → S) (hG : ∀ n x, (G n).val x = g.val x * (R n).val x) :
    HasSum (fun n => Q (G n)) (Q g) := by
  have ht : Tendsto (fun T : Finset ℕ => C * (Q one - ∑ n ∈ T, Q (R n))) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using ((show Tendsto
      (fun T : Finset ℕ => ∑ n ∈ T, Q (R n)) atTop (𝓝 (Q one)) from hs).const_sub (Q one)).const_mul C
  change Tendsto (fun T : Finset ℕ => ∑ n ∈ T, Q (G n)) atTop (𝓝 (Q g))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => norm_nonneg _) ?_
  intro T
  let A := one - ∑ n ∈ T, R n
  let D := (∑ n ∈ T, G n) - g
  have hh (x) : |D.val x| ≤ C * A.val x := by
    have h : D.val x = -(g.val x * (1 - ∑ n ∈ T, (R n).val x)) := by
      simp only [D, Submodule.coe_sub, Pi.sub_apply, Submodule.coe_sum, Finset.sum_apply, hG,
        ← Finset.mul_sum]
      ring
    rw [h, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hR T x))]
    simpa only [A, Submodule.coe_sub, h1, Pi.sub_apply, Pi.one_apply, Submodule.coe_sum, Finset.sum_apply]
      using mul_le_mul_of_nonneg_right (hg x) (sub_nonneg.mpr (hR T x))
  have hl := hq (C • A + D) fun x => by
    change 0 ≤ C * A.val x + D.val x
    linarith only [(abs_le.mp (hh x)).1]
  have hu := hq (C • A - D) fun x => sub_nonneg.mpr (abs_le.mp (hh x)).2
  simp only [map_add, map_sub, map_smul, smul_eq_mul, A, D, map_sum] at hl hu
  simp only [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Positive measures of finite mass can be summed as soon as the
sector expansion converges on one. Radon–Nikodym then gives the density
of this sum with respect to the reference measure. -/
theorem sum_density (ρ : Measure α) [SigmaFinite ρ] (β : ℕ → Measure α)
    [∀ n, IsFiniteMeasure (β n)] (hac : ∀ n, β n ≪ ρ)
    (Q : S →ₗ[ℝ] ℝ) (one : S) (h1 : one.val = 1)
    (hm : ∀ g : S, Measurable g.val)
    (hb : ∀ g : S, ∃ C, ∀ x, |g.val x| ≤ C)
    (hs : ∀ g : S, HasSum (fun n => ∫ x, g.val x ∂β n) (Q g)) :
    ∃ 𝔲 : α → ℝ, Measurable 𝔲 ∧ (∀ x, 0 ≤ 𝔲 x) ∧ Integrable 𝔲 ρ ∧
      ρ.withDensity (fun x => ENNReal.ofReal (𝔲 x)) = Measure.sum β ∧
      ∀ g : S, Q g = ∫ x, 𝔲 x * g.val x ∂ρ := by
  have ht : HasSum (fun n => ((β n) univ).toReal) (Q one) := by
    simpa only [h1, Pi.one_apply, integral_const, measureReal_def, smul_eq_mul, mul_one] using hs one
  have hf : (Measure.sum β) univ = ENNReal.ofReal (Q one) := by
    rw [Measure.sum_apply _ MeasurableSet.univ, ← ht.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) ht.summable]
    exact tsum_congr fun n => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  let μ := Measure.sum β
  have : IsFiniteMeasure μ := ⟨hf.trans_lt ENNReal.ofReal_lt_top⟩
  have ha : μ ≪ ρ := by
    intro t ht
    rw [show μ = Measure.sum β from rfl, Measure.sum_apply_of_countable, tsum_eq_zero_iff]
    exact fun n => hac n ht
  let 𝔲 (x) := (μ.rnDeriv ρ x).toReal
  have hr := μ.measurable_rnDeriv ρ
  have hr' := μ.rnDeriv_lt_top ρ
  have hμ := μ.withDensity_rnDeriv_eq ρ ha
  refine ⟨𝔲, hr.ennreal_toReal, fun _ => ENNReal.toReal_nonneg,
    integrable_toReal_of_lintegral_ne_top hr.aemeasurable (μ.lintegral_rnDeriv_lt_top ρ).ne,
    ?_, fun g => ?_⟩
  · refine (withDensity_congr_ae ?_).trans hμ
    filter_upwards [hr'] with x hx using ENNReal.ofReal_toReal hx.ne
  · obtain ⟨C,hC⟩ := hb g
    have hi : Integrable g.val μ := (integrable_const C).mono' (hm g).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
    calc
      Q g = ∫ x, g.val x ∂μ := (hs g).tsum_eq.symm.trans (integral_sum_measure hi).symm
      _ = ∫ x, g.val x ∂ρ.withDensity (μ.rnDeriv ρ) := by rw [hμ]
      _ = _ := integral_withDensity_eq_integral_toReal_smul hr hr' g.val

/-- On a vector lattice it suffices to compare nonnegative tests,
as in `eq:dual_dom`. -/
lemma signed_bound (B : S →ₗ[ℝ] ℝ)
    (hp : ∀ g : S, (fun x => max (g.val x) 0) ∈ S)
    (hd : ∀ g : S, (∀ x, 0 ≤ g.val x) → 0 ≤ B g ∧ B g ≤ ∫ x, g.val x ∂ν)
    (g : S) : B g ≤ ∫ x, max (g.val x) 0 ∂ν := by
  let p : S := ⟨_, hp g⟩
  have hl := (hd (p - g) fun x => sub_nonneg.mpr (le_max_left _ _)).1
  rw [map_sub] at hl
  exact (sub_nonneg.mp hl).trans (hd p fun _ => le_max_right _ _).2

/-- Representation of the correction `Q` in `eq:dual_ac`. The analytic inputs
are positivity of `Q`, sector mass convergence, the differentiated sector
identity and cancellation of its cross terms, and comparison of the sector
functionals on nonnegative tests. No bound is imposed on the sum of the
dominating measures `ν n`. -/
theorem dual_ac (ρ : Measure α) [SigmaFinite ρ] (ν : ℕ → Measure α)
    [∀ n, IsFiniteMeasure (ν n)] (hac : ∀ n, ν n ≪ ρ)
    (hm : ∀ g : S, Measurable g.val) (hb : ∀ g : S, ∃ C, ∀ x, |g.val x| ≤ C)
    (hp : ∀ g : S, (fun x => max (g.val x) 0) ∈ S)
    (one : S) (h1 : one.val = 1)
    (Q : S →ₗ[ℝ] ℝ) (hq : ∀ g : S, (∀ x, 0 ≤ g.val x) → 0 ≤ Q g)
    (R : ℕ → S) (hR : ∀ (T : Finset ℕ) x, ∑ n ∈ T, (R n).val x ≤ 1)
    (hs : HasSum (fun n => Q (R n)) (Q one))
    (B : ℕ → S →ₗ[ℝ] ℝ) (D : ℕ → S → ℝ)
    (hd : ∀ n (g : S), (∀ x, 0 ≤ g.val x) → 0 ≤ B n g ∧ B n g ≤ ∫ x, g.val x ∂ν n)
    (hv : ∀ n (g : S), ∃ f : S, (∀ x, f.val x = g.val x * (R n).val x) ∧
      Q f = B n g + D n g)
    (hc : ∀ g : S, HasSum (fun n => D n g) 0) :
    ∃ 𝔲 : α → ℝ, Measurable 𝔲 ∧ (∀ x, 0 ≤ 𝔲 x) ∧ Integrable 𝔲 ρ ∧
      (∀ g : S, Q g = ∫ x, 𝔲 x * g.val x ∂ρ) ∧
      ∃ β : ℕ → Measure α, (∀ n, β n ≤ ν n) ∧
        (∀ n (g : S), B n g = ∫ x, g.val x ∂β n) ∧
        ρ.withDensity (fun x => ENNReal.ofReal (𝔲 x)) = Measure.sum β := by
  have h2 (n) (g : S) : MemLp g.val 2 (ν n) := by
    obtain ⟨C,hC⟩ := hb g
    exact MemLp.of_bound (hm g).aestronglyMeasurable C
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  choose β hβ he using fun n => dominated_measure (B n) (h2 n) (signed_bound (B n) hp (hd n))
  have hfin (n) : IsFiniteMeasure (β n) :=
    ⟨lt_of_le_of_lt (hβ n univ) (measure_lt_top _ _)⟩
  have ha (n) := (Measure.absolutelyContinuous_of_le (hβ n)).trans (hac n)
  have ht (g : S) : HasSum (fun n => ∫ x, g.val x ∂β n) (Q g) := by
    obtain ⟨C,hC⟩ := hb g
    choose G hG hV using fun n => hv n g
    have hh := (sector_sum Q one h1 hq R hR hs g hC G hG).sub (hc g)
    simpa only [hV, add_sub_cancel_right, sub_zero, he] using hh
  obtain ⟨u, hu, hn, hi, hsum, hq'⟩ := sum_density ρ β ha Q one h1 hm hb ht
  exact ⟨u, hu, hn, hi, hq', β, hβ, he, hsum⟩


section cross

variable {d q : ℕ} {s : Stat} (Γ : GC d q s)

/-- The relative derivative of the square root of the sector density. -/
def sectorDeriv (c : Fin d) (n : ℕ) (x : X d) : ℝ :=
  (trFlow d (coord c)).deriv (Γ.sec n).sqrtD x - Γ.logD c x * (Γ.sec n).sqrtD x

/-- One half of the weighted derivative of the sector fraction `R n`. -/
def halfDR (c : Fin d) (n : ℕ) (x : X d) : ℝ :=
  (Γ.sec n).sqrtD x / Γ.sqrtD x * sectorDeriv Γ c n x

private lemma sector_sq (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) :
    ∀ᵐ x, HasSum (fun n => (Γ.sec n).sqrtD x ^ 2) (Γ.sqrtD x ^ 2) := by
  filter_upwards [Γ.secV_sq hk hd] with x hx
  have hf : ∑' n, ENNReal.ofReal ((Γ.sec n).sqrtD x ^ 2) ≠ ∞ :=
    hx.trans_ne ENNReal.ofReal_ne_top
  have h := (ENNReal.summable_toReal hf).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), hx] at h
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h

lemma halfDR_sum (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (c : Fin d) :
    ∀ᵐ x, HasSum (fun n => halfDR Γ c n x) 0 := by
  filter_upwards [sector_sq Γ hk hd, Γ.secV_deriv hk hd c] with x h h'
  have hs := (h'.1.hasSum.sub (h.mul_left (Γ.logD c x))).mul_left (Γ.sqrtD x)⁻¹
  rw [← h'.2.1] at hs
  have hz : (Γ.sqrtD x)⁻¹ * (Γ.sqrtD x * (trFlow d (coord c)).deriv Γ.sqrtD x -
      Γ.logD c x * Γ.sqrtD x ^ 2) = 0 := by
    by_cases hh : Γ.sqrtD x = 0
    · simp [hh]
    unfold logD
    field_simp
    ring
  rw [hz] at hs
  exact hs.congr_fun fun n => by unfold halfDR sectorDeriv; ring

private lemma sectorDeriv_bound (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (c : Fin d) :
    ∀ᵐ x, (Summable fun n => sectorDeriv Γ c n x ^ 2) ∧
      ∑' n, sectorDeriv Γ c n x ^ 2 ≤ (Γ.theta x).toReal := by
  have hf : (∫⁻ x, Γ.theta x) ≠ ∞ := by
    rw [Γ.kinetic_eq_weiz_add hk hd] at hk
    exact (ENNReal.add_ne_top.mp hk).2
  filter_upwards [Γ.theta_sectors hk hd, ae_lt_top Γ.measurable_theta hf] with x hx ht
  have hle : ∑' n, ‖sectorDeriv Γ c n x‖ₑ ^ 2 ≤ Γ.theta x := by
    rw [hx]
    exact (Finset.single_le_sum (f := fun j => ∑' n, ‖sectorDeriv Γ j n x‖ₑ ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ c)).trans le_add_self
  have hh := ENNReal.summable_toReal (ne_top_of_le_ne_top ht.ne hle)
  have ht' := ENNReal.toReal_mono ht.ne hle
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.pow_ne_top eNorm_ne_top)] at ht'
  simpa only [ENNReal.toReal_pow, toReal_eNorm, Real.norm_eq_abs, sq_abs] using And.intro hh ht'

/-- The cross term in one direction cancels for every L² test. The sum of
the absolute integrands is bounded by the square of the test plus the
excess density, even when arbitrarily many sectors are occupied. -/
theorem cross_sum (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (c : Fin d)
    {f : X d → ℝ} (hf : MemLp f 2 volume) :
    HasSum (fun n => ∫ x, f x * halfDR Γ c n x) 0 := by
  have ht : (∫⁻ x, Γ.theta x) ≠ ∞ := by
    rw [Γ.kinetic_eq_weiz_add hk hd] at hk
    exact (ENNReal.add_ne_top.mp hk).2
  have hi := integrable_toReal_of_lintegral_ne_top Γ.measurable_theta.aemeasurable ht
  let W (n : ℕ) (x : X d) := (f x / Γ.sqrtD x) ^ 2 * (Γ.sec n).sqrtD x ^ 2 +
    sectorDeriv Γ c n x ^ 2
  have hm (n : ℕ) : Measurable (sectorDeriv Γ c n) := by
    have hm : Measurable (Γ.logD c) :=
      (Flow.measurable_deriv (τ := trFlow d (coord c)) Γ.sqrtD).div Γ.measurable_sqrtD
    exact (Flow.measurable_deriv _).sub (hm.mul (Γ.sec n).measurable_sqrtD)
  have hb : ∀ᵐ x, (Summable fun n => W n x) ∧ ∑' n, W n x ≤ f x ^ 2 + (Γ.theta x).toReal := by
    filter_upwards [sector_sq Γ hk hd, sectorDeriv_bound Γ hk hd c] with x hx hx'
    have h := (hx.mul_left ((f x / Γ.sqrtD x)^2)).add hx'.1.hasSum
    refine ⟨h.summable, h.tsum_eq.trans_le (add_le_add ?_ hx'.2)⟩
    by_cases h0 : Γ.sqrtD x = 0
    · simpa [h0] using sq_nonneg (f x)
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h0)]
  have hW (n) : AEStronglyMeasurable (W n) volume :=
    ((((hf.aemeasurable.div Γ.measurable_sqrtD.aemeasurable).pow_const 2).mul
      (((Γ.sec n).measurable_sqrtD.pow_const 2).aemeasurable)).add
      ((hm n).pow_const 2).aemeasurable).aestronglyMeasurable
  have hm' (n) : Measurable (halfDR Γ c n) :=
    ((Γ.sec n).measurable_sqrtD.div Γ.measurable_sqrtD).mul (hm n)
  have hlim := hasSum_integral_of_dominated_convergence (F := fun n x => f x * halfDR Γ c n x)
    (f := fun _ => (0 : ℝ)) (μ := volume) W
    (fun n => hf.aestronglyMeasurable.mul (hm' n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_le]
      let a := f x / Γ.sqrtD x * (Γ.sec n).sqrtD x
      have e : f x * halfDR Γ c n x = a * sectorDeriv Γ c n x := by
        unfold halfDR a; ring
      rw [e, show W n x = a ^ 2 + sectorDeriv Γ c n x ^ 2 by unfold W a; ring]
      constructor <;> nlinarith [sq_nonneg (a + sectorDeriv Γ c n x),
        sq_nonneg (a - sectorDeriv Γ c n x)])
    (hb.mono fun _ h => h.1)
    ((hf.integrable_sq.add hi).mono' (AEStronglyMeasurable.tsum hW) (by
      filter_upwards [hb] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun n => by unfold W; positivity))]
      exact hx.2))
    ((halfDR_sum Γ hk hd c).mono fun x hx => by simpa only [mul_zero] using hx.mul_left (f x))
  simpa only [integral_zero] using hlim

/-- The sector variation contributes ħ²/2 times the pairing of the
weighted derivatives of the test and the fraction. -/
def crossTerm (ħ : ℝ) (f : Fin d → X d → ℝ) (n : ℕ) : ℝ :=
  ħ ^ 2 * ∑ c, ∫ x, f c x * halfDR Γ c n x

theorem crossTerm_sum (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (ħ : ℝ)
    {f : Fin d → X d → ℝ} (hf : ∀ c, MemLp (f c) 2 volume) :
    HasSum (crossTerm Γ ħ f) 0 := by
  have h := hasSum_sum (s := Finset.univ) fun c _ => cross_sum Γ hk hd c (hf c)
  have ht := h.mul_left (ħ ^ 2)
  rw [Finset.sum_const_zero, mul_zero] at ht
  exact ht

/-- Step 5 for the GC state. Given the sector first variation formula
with square-integrable multiplier derivatives, the comparison on positive
tests, and the mass equality, the correction admits a density. -/
theorem dual_ac_state (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (ħ : ℝ)
    {S : Submodule ℝ (X d → ℝ)} (ν : ℕ → Measure (X d))
    [∀ n, IsFiniteMeasure (ν n)] (hac : ∀ n, ν n ≪ Γ.dens)
    (hm : ∀ g : S, Measurable g.val) (hb : ∀ g : S, ∃ C, ∀ x, |g.val x| ≤ C)
    (hp : ∀ g : S, (fun x => max (g.val x) 0) ∈ S)
    (one : S) (h1 : one.val = 1)
    (Q : S →ₗ[ℝ] ℝ) (hq : ∀ g : S, (∀ x, 0 ≤ g.val x) → 0 ≤ Q g)
    (R : ℕ → S) (hR : ∀ (T : Finset ℕ) x, ∑ n ∈ T, (R n).val x ≤ 1)
    (hs : HasSum (fun n => Q (R n)) (Q one))
    (B : ℕ → S →ₗ[ℝ] ℝ) (D : S → Fin d → X d → ℝ)
    (hD : ∀ g c, MemLp (D g c) 2 volume)
    (hdom : ∀ n (g : S), (∀ x, 0 ≤ g.val x) → 0 ≤ B n g ∧ B n g ≤ ∫ x, g.val x ∂ν n)
    (hv : ∀ n (g : S), ∃ f : S, (∀ x, f.val x = g.val x * (R n).val x) ∧
      Q f = B n g + crossTerm Γ ħ (D g) n) :
    ∃ 𝔲 : X d → ℝ, Measurable 𝔲 ∧ (∀ x, 0 ≤ 𝔲 x) ∧ Integrable 𝔲 Γ.dens ∧
      ∀ g : S, Q g = ∫ x, 𝔲 x * g.val x ∂Γ.dens := by
  have : IsFiniteMeasure Γ.dens := ⟨hd.lt_top⟩
  obtain ⟨u, hu, hn, hi, he, _⟩ := dual_ac Γ.dens ν hac hm hb hp one h1 Q hq R hR hs B
    (fun n g => crossTerm Γ ħ (D g) n) hdom hv (fun g => crossTerm_sum Γ hk hd ħ (hD g))
  exact ⟨u, hu, hn, hi, he⟩

end cross

end GCOT.GC.DualDensity
