import GCOT.ProdStruct
import GCOT.Marked
import GCOT.FisherId

/-!
# Uniqueness of the dual variable (`prop:dual_uniqueness`)

The analytic input `GC.CommonSectorMinimum` expresses the local minimality of
the two sector deficits under the same symmetric multiplier. Differentiating
and symmetrizing gives `GC.DualSum`, the identity for the difference of
the potential sums on each occupied block. The corresponding projections in
the one-body space cut the square root of the density into disjoint Sobolev
functions. Indecomposability forces the difference to be constant.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

noncomputable section
namespace GCOT

variable {d q : ℕ} {s : Stat}

/-- A nontrivial splitting into two disjoint nonnegative Sobolev functions is impossible. -/
def IndecomposableSqrt (f : X d → ℝ) : Prop :=
  ∀ g k : X d → ℝ, (∀ c, (trFlow d (coord c)).Reg g) →
    (∀ c, (trFlow d (coord c)).Reg k) → (∀ᵐ x, 0 ≤ g x) → (∀ᵐ x, 0 ≤ k x) →
    (∀ᵐ x, f x = g x + k x) → (∀ᵐ x, g x * k x = 0) →
    (∀ᵐ x, g x = 0) ∨ (∀ᵐ x, k x = 0)

private lemma proportional_split {f g k : X d → ℝ}
    (hf : ∀ c, (trFlow d (coord c)).Reg f) {O : Set (X d)}
    (ho : IsOpen O) (hc : IsPreconnected O)
    (hp : ∀ x ∈ O, ∃ r > 0, ∃ δ > 0, ∀ᵐ y, y ∈ Metric.ball x r → δ < f y)
    (hg : ∀ c, (trFlow d (coord c)).Reg g) (hk : ∀ c, (trFlow d (coord c)).Reg k)
    (he : ∀ᵐ x, f x = g x + k x) (hdis : ∀ᵐ x, g x * k x = 0) :
    ∃ a : ℝ, ∀ᵐ x, x ∈ O → g x = a * f x := by
  have hder (c : Fin d) : ∀ᵐ x, x ∈ O →
      f x * (trFlow d (coord c)).deriv g x = g x * (trFlow d (coord c)).deriv f x := by
    filter_upwards [he, hdis, (hg c).deriv_eq_zero, (hk c).deriv_eq_zero,
      (hf c).deriv_congr ((hg c).add (hk c)).meas he, (hg c).deriv_add (hk c)]
      with x hx hd hg₀ hk₀ hder hadd _
    rw [hx, hder, hadd]
    rcases mul_eq_zero.mp hd with h|h
    · rw [hg₀ h, h, zero_mul, mul_zero]
    · rw [hk₀ h, h, add_zero, add_zero]
  exact proportional_X hg hf ho hc hp hder

/-- It suffices that the amplitude be locally bounded below on a connected
open set and vanish almost everywhere off that set. -/
theorem indecomposableSqrt_of_local_lower {f : X d → ℝ}
    (hf : ∀ c, (trFlow d (coord c)).Reg f) {O : Set (X d)}
    (ho : IsOpen O) (hc : IsPreconnected O)
    (hp : ∀ x ∈ O, ∃ r > 0, ∃ δ > 0, ∀ᵐ y, y ∈ Metric.ball x r → δ < f y)
    (hz : ∀ᵐ x, x ∉ O → f x = 0) : IndecomposableSqrt f := by
  intro g k hg hk _ _ he hdis
  obtain ⟨a, ha⟩ := proportional_split hf ho hc hp hg hk he hdis
  have hg_eq : ∀ᵐ x, g x = a * f x := by
    filter_upwards [ha, he, hdis, hz] with x hx heq hd hz'
    by_cases h : x ∈ O
    · exact hx h
    rw [hz' h, mul_zero]
    rcases mul_eq_zero.mp hd with h₀|h₀
    · exact h₀
    · rw [hz' h, h₀, add_zero] at heq
      exact heq.symm
  by_cases h : a = 0
  · left
    filter_upwards [hg_eq] with x hx using by rw [hx, h, zero_mul]
  right
  filter_upwards [hg_eq, he, hdis] with x hx hsum hd
  by_contra hneq
  rw [hsum, (mul_eq_zero.mp hd).resolve_right hneq, zero_add] at hx
  exact mul_ne_zero h hneq hx.symm

/-- In particular a continuous representative with connected positivity set suffices. -/
theorem SqrtDens.indecomposable {ρ : Measure (X d)} {f : X d → ℝ}
    (hf : SqrtDens f ρ) (hcont : Continuous f) (hc : IsPreconnected {x | 0 < f x}) :
    IndecomposableSqrt f := by
  refine indecomposableSqrt_of_local_lower hf.reg (isOpen_lt continuous_const hcont) hc ?_ ?_
  · intro x hx
    obtain ⟨δ, hδ, hδx⟩ := exists_between (show 0 < f x from hx)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_lt continuous_const hcont).mem_nhds hδx)
    exact ⟨r, hr, δ, hδ, ae_of_all _ fun _ hy => hsub hy⟩
  · exact ae_of_all _ fun x hx => le_antisymm (not_lt.mp hx) (hf.nonneg x)

namespace GC

/-- The continuous representative need not equal the one-body amplitude pointwise. -/
theorem indecomposable_sqrtD {Γ : GC d q s} (hk : Γ.kinetic ≠ ∞)
    (hd : Γ.dens univ ≠ ∞) {f : X d → ℝ} (hf : SqrtDens f Γ.dens) (hcont : Continuous f)
    (hc : IsPreconnected {x | 0 < f x}) : IndecomposableSqrt Γ.sqrtD := by
  intro g k hg hk' hg₀ hk₀ he hd'
  exact hf.indecomposable hcont hc g k hg hk' hg₀ hk₀
    ((sqrtDens_unique hf (Γ.sqrtDens hk hd)).trans he) hd'

/-- For the difference `h = 𝔲 - 𝔲'`, the constant is `b = e' - e`. This includes
the vacuum, whose empty sum forces `b = 0` if the vacuum is occupied. -/
def DualSum (Γ : GC d q s) (h : X d → ℝ) (b : ℝ) : Prop :=
  ∀ n, ∀ᵐ z ∂(Γ n).law, ∑ i, h (z i).1 = b

variable {Γ : GC d q s} {h : X d → ℝ} {b : ℝ}

/-- The value inferred from the other particles, independent of the tagged position. -/
private def restValue (Γ : GC d q s) (h : X d → ℝ) (b : ℝ) (p : Γ.Ob) : ℝ :=
  b - ∑ i, h (p.2.2.1 i).1

private lemma measurable_restValue (Γ : GC d q s) (hm : Measurable h) (b : ℝ) :
    Measurable (restValue Γ h b) := by
  refine measurable_of_sigma fun a => ?_
  change Measurable (fun y : Γ.ObA a => b - ∑ i, h (y.2.1 i).1)
  exact measurable_const.sub (Finset.measurable_fun_sum
    (f := fun i (y : Γ.ObA a) => h (y.2.1 i).1) Finset.univ fun _ _ => by fun_prop)

private lemma DualSum.rest (hs : Γ.DualSum h b) (hm : Measurable h) :
    ∀ᵐ x, ∀ᵐ p ∂Γ.obM, Γ.obV (p, x) ≠ 0 → h x = restValue Γ h b p := by
  have key (a : PIdx) :
      ∀ᵐ x, ∀ᵐ y ∂restM d q a.1 (Γ (a.1 + 1)).μ,
        Γ.obV (⟨a, y⟩, x) ≠ 0 → h x = restValue Γ h b ⟨a, y⟩ := by
    have ha := hs (a.1 + 1)
    unfold Comp.law at ha
    have hψ := ae_of_ae_map measurable_snd.aemeasurable ha
    rw [ae_withDensity_iff (Γ (a.1 + 1)).measurable_sq] at hψ
    have hi := (measurePreserving_ins a.2 _).quasiMeasurePreserving.ae hψ
    have hxy := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hi)
    filter_upwards [hxy] with x hx
    filter_upwards [hx] with y hy hne
    have hh : ∑ i, h ((ins a.2 (y, x)).2 i).1 = b :=
      hy (pow_ne_zero _ (eNorm_ne_zero.mpr hne))
    rw [Fin.sum_univ_succAbove _ a.2] at hh
    simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hh
    exact eq_sub_iff_add_eq.mpr hh
  filter_upwards [ae_all_iff.mpr key] with x hx
  refine Measure.ae_sum_iff.mpr fun a => ?_
  have m : Measurable (fun p : Γ.Ob => Γ.obV (p, x)) :=
    Γ.measurable_obV.comp measurable_prodMk_right
  refine (ae_map_iff (measurable_sigma_mk a).aemeasurable ?_).mpr (hx a)
  simp only [ne_eq, imp_iff_not_or, not_not, ofPred_or]
  exact (measurableSet_eq_fun m measurable_const).union
    (measurableSet_eq_fun measurable_const (measurable_restValue Γ hm b))

/-- The indicator in the tagged variable acts on the one-body data as a fixed
projection on the remaining variables. In particular the cut preserves H¹. -/
theorem DualSum.reg_indicator (hs : Γ.DualSum h b) (hm : Measurable h)
    (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) {J : Set ℝ} (hJ : MeasurableSet J)
    (c : Fin d) : (trFlow d (coord c)).Reg ((h ⁻¹' J).indicator Γ.sqrtD) := by
  classical
  let P : Γ.Ob → ℝ := (restValue Γ h b ⁻¹' J).indicator 1
  have hP : Measurable P := measurable_one.indicator (hJ.preimage (measurable_restValue Γ hm b))
  let W : Γ.Ob × X d → ℂ := fun z => P z.1 • Γ.obV z
  have hw : (Γ.obF c).Reg W := by
    refine (Γ.reg_ob hk hd c).smul_lip (hP.comp measurable_fst) (C := 1) (K := 0) ?_ ?_
    · intro z
      by_cases hz : restValue Γ h b z.1 ∈ J <;> simp [P, hz]
    · intro k z
      simp [Flow.dq, obF, Flow.prodRight]
  refine (hw.marg Γ.obM).congr (Γ.measurable_sqrtD.indicator (hJ.preimage hm)) ?_
  filter_upwards [hs.rest hm] with x hx
  have e : ∀ᵐ p ∂Γ.obM, W (p, x) = if h x ∈ J then Γ.obV (p, x) else 0 := by
    filter_upwards [hx] with p hp
    by_cases hv : Γ.obV (p, x) = 0
    · simp [W, hv]
    rw [hp hv]
    by_cases hj : restValue Γ h b p ∈ J <;> simp [W, P, hj]
  unfold Flow.marg
  rw [lintegral_congr_ae (e.mono fun p hp => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hp)]
  by_cases hxJ : h x ∈ J <;> simp [indicator, hxJ, sqrtD, Flow.marg]

/-- Every Borel set of values is null or conull for the density. -/
theorem DualSum.zero_one (hs : Γ.DualSum h b) (hm : Measurable h)
    (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (hi : IndecomposableSqrt Γ.sqrtD)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    (∀ᵐ x ∂Γ.dens, h x ∉ J) ∨ (∀ᵐ x ∂Γ.dens, h x ∈ J) := by
  have hz := hi _ _ (hs.reg_indicator hm hk hd hJ) (hs.reg_indicator hm hk hd hJ.compl)
    (ae_of_all _ (indicator_nonneg fun x _ => Γ.sqrtD_nonneg x))
    (ae_of_all _ (indicator_nonneg fun x _ => Γ.sqrtD_nonneg x))
    (ae_of_all _ fun x => (congrFun (indicator_self_add_compl (h ⁻¹' J) Γ.sqrtD) x).symm)
    (ae_of_all _ fun x => by by_cases hx : h x ∈ J <;> simp [hx])
  have m : Measurable (fun x => ENNReal.ofReal (Γ.sqrtD x ^ 2)) := by
    have := Γ.measurable_sqrtD
    fun_prop
  rw [Γ.dens_eq hd, ae_withDensity_iff m, ae_withDensity_iff m]
  rcases hz with hz|hz
  · left
    filter_upwards [hz] with x hx hne hmem
    rw [indicator_of_mem (show x ∈ h ⁻¹' J from hmem)] at hx
    exact hne (by simp [hx])
  · right
    filter_upwards [hz] with x hx hne
    by_contra hmem
    rw [indicator_of_mem (show x ∈ h ⁻¹' Jᶜ from hmem)] at hx
    exact hne (by simp [hx])

private lemma constant_of_rational_cuts {ρ : Measure (X d)}
    (hcut : ∀ r : ℚ, (∀ᵐ x ∂ρ, h x ∉ Iic (r : ℝ)) ∨ (∀ᵐ x ∂ρ, h x ∈ Iic (r : ℝ))) :
    ∃ a : ℝ, ∀ᵐ x ∂ρ, h x = a := by
  by_cases hρ : ρ = 0
  · exact ⟨0, by simp [hρ]⟩
  have := ae_neBot.mpr hρ
  have good : ∀ᵐ x ∂ρ, ∀ r : ℚ, h x ≤ r ↔ (∀ᵐ y ∂ρ, h y ≤ r) := by
    rw [ae_all_iff]
    intro r
    rcases hcut r with no|yes
    · filter_upwards [no] with x hx
      refine ⟨fun le => absurd le hx, fun le => ?_⟩
      obtain ⟨_, hy, hy'⟩ := (no.and le).exists
      exact absurd hy' hy
    · filter_upwards [yes] with x hx using ⟨fun _ => yes, fun _ => hx⟩
  obtain ⟨x₀, hx₀⟩ := good.exists
  refine ⟨h x₀, ?_⟩
  filter_upwards [good] with x hx
  have e (r : ℚ) := (hx r).trans (hx₀ r).symm
  rcases lt_trichotomy (h x) (h x₀) with lt|eq|gt
  · obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn lt
    exact absurd ((e r).mp hr₁.le) hr₂.not_ge
  · exact eq
  · obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn gt
    exact absurd ((e r).mpr hr₁.le) hr₂.not_ge

/-- Rational cuts separate values on one common set of full density. -/
theorem DualSum.constant (hs : Γ.DualSum h b) (hm : Measurable h)
    (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (hi : IndecomposableSqrt Γ.sqrtD) :
    ∃ a : ℝ, ∀ᵐ x ∂Γ.dens, h x = a := by
  exact constant_of_rational_cuts fun _ => hs.zero_one hm hk hd hi measurableSet_Iic

/-- Local uniqueness on a connected open set with an essential positive
lower bound in a neighborhood of each point. No condition is imposed outside. -/
theorem DualSum.local_constant (hs : Γ.DualSum h b) (hm : Measurable h)
    (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) {O : Set (X d)}
    (ho : IsOpen O) (hc : IsPreconnected O)
    (hp : ∀ x ∈ O, ∃ r > 0, ∃ δ > 0, ∀ᵐ y, y ∈ Metric.ball x r → δ < Γ.sqrtD y) :
    ∃ a : ℝ, ∀ᵐ x ∂Γ.dens, x ∈ O → h x = a := by
  simp_rw [← ae_restrict_iff' ho.measurableSet]
  apply constant_of_rational_cuts
  intro r
  let J := Iic (r : ℝ)
  have hJ : MeasurableSet J := measurableSet_Iic
  obtain ⟨a,ha⟩ := proportional_split (Γ.reg_sqrtD hk hd) ho hc hp
    (hs.reg_indicator hm hk hd hJ) (hs.reg_indicator hm hk hd hJ.compl)
    (ae_of_all _ fun x => (congrFun (indicator_self_add_compl (h ⁻¹' J) Γ.sqrtD) x).symm)
    (ae_of_all _ fun x => by by_cases hx : h x ∈ J <;> simp [hx])
  have m := (Γ.measurable_sqrtD.pow_const 2).ennreal_ofReal
  rw [ae_restrict_iff' ho.measurableSet, ae_restrict_iff' ho.measurableSet,
    Γ.dens_eq hd, ae_withDensity_iff m, ae_withDensity_iff m]
  by_cases ha₀ : a = 0
  · left
    filter_upwards [ha] with x hx hne hO hmem
    have he := hx hO
    rw [indicator_of_mem (show x ∈ h ⁻¹' J from hmem), ha₀, zero_mul] at he
    exact hne (by simp [he])
  · right
    filter_upwards [ha] with x hx hne hO
    by_contra hmem
    have he := hx hO
    rw [indicator_of_notMem (show x ∉ h ⁻¹' J from hmem)] at he
    exact hne (by simp [(mul_eq_zero.mp he.symm).resolve_left ha₀])

/-- A constant difference contributes exactly `n a` in an occupied sector. -/
theorem DualSum.sector (hs : Γ.DualSum h b) {a : ℝ} (ha : ∀ᵐ x ∂Γ.dens, h x = a)
    {n : ℕ} (hn : (Γ n).trace ≠ 0) : (n : ℝ) * a = b := by
  have hc : ∀ᵐ x ∂(Γ n).dens, h x = a := Measure.ae_sum_iff.mp ha n
  have hz : ∀ᵐ z ∂(Γ n).law, ∀ i, h (z i).1 = a := by
    rw [ae_all_iff]
    intro i
    have hm : Measurable (fun z : Fin n → Pt d q => (z i).1) := by fun_prop
    have hi : (Γ n).law.map (fun z => (z i).1) ≤ (Γ n).dens :=
      Finset.single_le_sum (f := fun j => (Γ n).law.map (fun z => (z j).1))
        (fun _ _ => bot_le) (Finset.mem_univ i)
    exact ae_of_ae_map hm.aemeasurable (hi.absolutelyContinuous.ae_le hc)
  rw [Comp.trace_eq_law] at hn
  have := ae_neBot.mpr (Measure.measure_univ_ne_zero.mp hn)
  obtain ⟨z, h₁, h₂⟩ := (hz.and (hs n)).exists
  simpa [h₁] using h₂

/-- `prop:dual_uniqueness` from the occupied-sector sum relation. -/
theorem dual_uniqueness (hs : Γ.DualSum h b) (hm : Measurable h)
    (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (hi : IndecomposableSqrt Γ.sqrtD) :
    ∃ a : ℝ, (∀ᵐ x ∂Γ.dens, h x = a) ∧ ∀ n, (Γ n).trace ≠ 0 → (n : ℝ) * a = b := by
  obtain ⟨a, ha⟩ := hs.constant hm hk hd hi
  exact ⟨a, ha, fun _ hn => hs.sector ha hn⟩

/-- Two different occupied particle numbers force both differences to vanish,
even if they occur in different states with the same density. -/
theorem dual_uniqueness_two {Γ' : GC d q s} (hs : Γ.DualSum h b) (hs' : Γ'.DualSum h b)
    (heq : Γ.dens = Γ'.dens) (hm : Measurable h)
    (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (hi : IndecomposableSqrt Γ.sqrtD)
    {n m : ℕ} (hn : (Γ n).trace ≠ 0) (hm' : (Γ' m).trace ≠ 0) (hnm : n ≠ m) :
    b = 0 ∧ (∀ᵐ x ∂Γ.dens, h x = 0) := by
  obtain ⟨a, ha, hall⟩ := dual_uniqueness hs hm hk hd hi
  have h₁ := hall n hn
  have h₂ := hs'.sector (a := a) (heq ▸ ha) hm'
  have hmul : ((n : ℝ) - m) * a = 0 := by rw [sub_mul, h₁, h₂, sub_self]
  have hne : (n : ℝ) ≠ m := by exact_mod_cast hnm
  have ha₀ := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  rw [ha₀, mul_zero] at h₁
  exact ⟨h₁.symm, ha₀ ▸ ha⟩

section variation

open scoped ContDiff

variable {n : ℕ}

/-- The right side of the relative bound, as a function of the positions. -/
def dualField (e : ℝ) (u : X d → ℝ) (x : Fin n → X d) : ℝ := e + ∑ i, u (x i)

private lemma measurable_dualField {u : X d → ℝ} (e : ℝ) (hu : Measurable u) :
    Measurable (dualField (n := n) e u) := by
  unfold dualField
  fun_prop

private lemma integrable_dualField {u : X d → ℝ} (e : ℝ) (hu : Measurable u)
    (hi : Integrable u Γ.dens) : Integrable (dualField e u) (Γ n).plaw := by
  have hc := hi.mono_measure (Measure.le_sum (fun n => (Γ n).dens) n)
  unfold Comp.dens at hc
  refine (integrable_const _).add (integrable_finsetSum
    (f := fun i (x : Fin n → X d) => u (x i)) Finset.univ fun i _ => ?_)
  have h : Integrable u ((Γ n).law.map fun z => (z i).1) :=
    integrable_finsetSum_measure.mp hc i (Finset.mem_univ _)
  exact (integrable_map_measure (hu.comp (measurable_pi_apply i)).aestronglyMeasurable
    measurable_pos.aemeasurable).mpr
      ((integrable_map_measure hu.aestronglyMeasurable
        (show Measurable (fun z : Fin n → Pt d q => (z i).1) from by fun_prop).aemeasurable).mp h)

private lemma test_integrable {μ : Measure (Fin n → X d)} {f g : (Fin n → X d) → ℝ}
    (hf : Integrable f μ) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => g x * f x) μ := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg
  exact hf.bdd_mul hg.measurable.aestronglyMeasurable (ae_of_all _ hC)

private lemma test_deriv {μ : Measure (Fin n → X d)} {f g : (Fin n → X d) → ℝ}
    (hf : Integrable f μ) (hg : Continuous g) (hc : HasCompactSupport g) :
    HasDerivAt (fun t : ℝ => ∫ x, (1 + t * g x) ^ 2 * f x ∂μ)
      (2 * ∫ x, g x * f x ∂μ) 0 := by
  have h₁ := test_integrable hf hg hc
  have h₂ := test_integrable h₁ hg hc
  have eq (t : ℝ) :
      (∫ x, (1 + t * g x) ^ 2 * f x ∂μ) =
        (∫ x, f x ∂μ) + 2 * t * (∫ x, g x * f x ∂μ) + t ^ 2 * (∫ x, g x * (g x * f x) ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add hf (h₁.const_mul (2 * t)),
      ← integral_add (f := fun x => f x + 2 * t * (g x * f x))
        (hf.add (h₁.const_mul (2 * t))) (h₂.const_mul (t ^ 2))]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  simp_rw [eq]
  have h := hasDerivAt_id' (0 : ℝ)
  simpa using! (((hasDerivAt_const 0 (∫ x, f x ∂μ)).add
    ((h.const_mul 2).mul_const (∫ x, g x * f x ∂μ))).add
      ((h.pow 2).mul_const (∫ x, g x * (g x * f x) ∂μ)))

/-- It suffices to test a symmetric residual against symmetric smooth functions. -/
private lemma ae_zero_of_symmetric_tests (C : Comp d q s n) {f : (Fin n → X d) → ℝ}
    (hm : Measurable f) (hf : Integrable f C.plaw)
    (hs : ∀ (π : Equiv.Perm (Fin n)) x, f (x ∘ π) = f x)
    (ht : ∀ g, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ (π : Equiv.Perm (Fin n)) x, g (x ∘ π) = g x) →
      (∫ x, g x * f x ∂C.plaw) = 0) : ∀ᵐ x ∂C.plaw, f x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hc
  let P := Equiv.Perm (Fin n)
  let T : P → (Fin n → X d) → (Fin n → X d) := fun π x => x ∘ π
  have hT (π : P) : ContDiff ℝ ∞ (T π) :=
    contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ => X d) (π i))
  let G : (Fin n → X d) → ℝ := fun x => ∑ π : P, g (T π x)
  have hG : ContDiff ℝ ∞ G := ContDiff.sum fun π _ => hg.comp (hT π)
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.intro
      (isCompact_iUnion fun π => hc.isCompact.image (hT π).continuous) fun x hx => ?_
    refine Finset.sum_eq_zero fun π _ => ?_
    by_contra hn
    exact hx (mem_iUnion.mpr ⟨π.symm, T π x, subset_tsupport g hn,
      funext fun i => congrArg x (π.apply_symm_apply i)⟩)
  have hGs : ∀ (σ : P) x, G (x ∘ σ) = G x :=
    fun σ x => Equiv.sum_comp (Equiv.mulLeft σ) (fun π => g (T π x))
  have htest := ht G hG hGc hGs
  have perm (π : P) : C.plaw.map (T π) = C.plaw := by
    refine Comp.measure_ext_lintegral fun F hF => ?_
    rw [lintegral_map hF (hT π).continuous.measurable]
    exact C.lintegral_plaw_perm π hF
  have hm' : Measurable (fun x => g x * f x) := hg.continuous.measurable.mul hm
  have hpt (π : P) (x : Fin n → X d) : g (T π x) * f x = g (T π x) * f (T π x) :=
    by rw [show f (T π x) = _ from hs π x]
  have eq (π : P) : (∫ x, g (T π x) * f x ∂C.plaw) = ∫ x, g x * f x ∂C.plaw := by
    simp_rw [hpt π]
    have e := integral_map (μ := C.plaw) (hT π).continuous.measurable.aemeasurable
      hm'.aestronglyMeasurable
    rw [perm] at e
    exact e.symm
  have hi (π : P) : Integrable (fun x => g (T π x) * f x) C.plaw := by
    simp_rw [hpt π]
    apply (integrable_map_measure hm'.aestronglyMeasurable
      (hT π).continuous.measurable.aemeasurable).mp
    rw [perm]
    exact test_integrable hf hg.continuous hc
  unfold G at htest
  simp_rw [Finset.sum_mul] at htest
  rw [integral_finsetSum _ fun π _ => hi π] at htest
  simp_rw [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htest
  exact (mul_eq_zero.mp htest).resolve_left (by positivity)

/-- Input from the relative sector bound with equality on occupied waves.
For a real symmetric multiplier `1 + t g`, the same differentiable energy
`E t` works for both dual pairs. Each difference has a minimum at zero.
Here the expectation uses the unnormalized position law of each block. -/
def CommonSectorMinimum (Γ : GC d q s) (e : ℝ) (u : X d → ℝ) (e' : ℝ) (u' : X d → ℝ) : Prop :=
  ∀ (n : ℕ) (g : (Fin n → X d) → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
    (∀ (π : Equiv.Perm (Fin n)) x, g (x ∘ π) = g x) →
    ∃ E : ℝ → ℝ, DifferentiableAt ℝ E 0 ∧
      IsLocalMin (fun t => E t - ∫ x, (1 + t * g x) ^ 2 * dualField e u x ∂(Γ n).plaw) 0 ∧
      IsLocalMin (fun t => E t - ∫ x, (1 + t * g x) ^ 2 * dualField e' u' x ∂(Γ n).plaw) 0

variable {e e' : ℝ} {u u' : X d → ℝ}

/-- Differentiation and symmetrization yield the sum relation on the actual
configuration law, including the vacuum. -/
theorem CommonSectorMinimum.dualSum (hmin : Γ.CommonSectorMinimum e u e' u')
    (hu : Measurable u) (hu' : Measurable u') (hi : Integrable u Γ.dens) (hi' : Integrable u' Γ.dens) :
    Γ.DualSum (fun x => u x - u' x) (e' - e) := by
  intro n
  have h₁ := integrable_dualField (n := n) e hu hi
  have h₂ := integrable_dualField (n := n) e' hu' hi'
  have hsym (v : X d → ℝ) (a : ℝ) (π : Equiv.Perm (Fin n)) x :
      dualField a v (x ∘ π) = dualField a v x :=
    congrArg (a + ·) (Equiv.sum_comp π (fun i => v (x i)))
  have hz : ∀ᵐ x ∂(Γ n).plaw, dualField e u x - dualField e' u' x = 0 := by
    refine ae_zero_of_symmetric_tests (Γ n)
      ((measurable_dualField e hu).sub (measurable_dualField e' hu')) (h₁.sub h₂)
      (fun π x => by simp only [hsym]) ?_
    intro g hg hc hs
    obtain ⟨E, hE, he, he'⟩ := hmin n g hg hc hs
    have d₁ := he.hasDerivAt_eq_zero (hE.hasDerivAt.sub (test_deriv h₁ hg.continuous hc))
    have d₂ := he'.hasDerivAt_eq_zero (hE.hasDerivAt.sub (test_deriv h₂ hg.continuous hc))
    simp_rw [mul_sub]
    rw [integral_sub (test_integrable h₁ hg.continuous hc) (test_integrable h₂ hg.continuous hc)]
    linarith
  filter_upwards [ae_of_ae_map measurable_pos.aemeasurable hz] with z hz'
  simp only [dualField, pos] at hz'
  rw [Finset.sum_sub_distrib]
  linarith

/-- Uniqueness modulo an additive constant from the common sector minima. -/
theorem CommonSectorMinimum.uniqueness (hmin : Γ.CommonSectorMinimum e u e' u')
    (hu : Measurable u) (hu' : Measurable u') (hi : Integrable u Γ.dens) (hi' : Integrable u' Γ.dens)
    (hk : Γ.kinetic ≠ ⊤) (hd : Γ.dens univ ≠ ⊤) (hI : IndecomposableSqrt Γ.sqrtD) :
    ∃ a : ℝ, (∀ᵐ x ∂Γ.dens, u x - u' x = a) ∧ ∀ n, (Γ n).trace ≠ 0 → (n : ℝ) * a = e' - e :=
  dual_uniqueness (hmin.dualSum hu hu' hi hi') (hu.sub hu') hk hd hI

/-- Exact uniqueness if two particle numbers are occupied at this density. -/
theorem CommonSectorMinimum.unique_of_two {Γ' : GC d q s}
    (hmin : Γ.CommonSectorMinimum e u e' u') (hmin' : Γ'.CommonSectorMinimum e u e' u')
    (heq : Γ.dens = Γ'.dens) (hu : Measurable u) (hu' : Measurable u')
    (hi : Integrable u Γ.dens) (hi' : Integrable u' Γ.dens)
    (hk : Γ.kinetic ≠ ⊤) (hd : Γ.dens univ ≠ ⊤) (hI : IndecomposableSqrt Γ.sqrtD)
    {m : ℕ} (hn : (Γ n).trace ≠ 0) (hm : (Γ' m).trace ≠ 0) (hne : n ≠ m) :
    e = e' ∧ u =ᵐ[Γ.dens] u' := by
  obtain ⟨he, h⟩ := dual_uniqueness_two (hmin.dualSum hu hu' hi hi')
    (hmin'.dualSum hu hu' (heq ▸ hi) (heq ▸ hi')) heq (hu.sub hu') hk hd hI hn hm hne
  exact ⟨(sub_eq_zero.mp he).symm, h.mono fun _ hx => sub_eq_zero.mp hx⟩

end variation

end GC
end GCOT
