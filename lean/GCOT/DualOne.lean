import GCOT.DualPositive
import GCOT.DualRemoval

/-!
# Relative duality for mass at most one

The vacuum and the one-particle sector give exact linearity on the mass
ray up to mass one. Positivity then determines a supporting functional
on all bounded multipliers from its value on the constant function.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section
namespace GCOT.GC

variable {d q : ℕ} [NeZero q] {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)}
    {f : X d → ℝ} {hf : SqrtDens f ρ} {ℓ : hf.multipliers →ₗ[ℝ] ℝ}

private lemma one_value (q : ℕ) [NeZero q] (s : Stat) (ħ : ℝ)
    (hf : SqrtDens f ρ) (hw : Measurable w) (hm : ρ univ ≤ 1) :
    (universalF d q s ħ w ρ).toReal = hf.weizLinear ħ ⟨1,hf.one_mem⟩ := by
  rw [(one_particle s hf (0 : Fin q) hm ħ hw).2.2, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), hf.weizLinear_one]

private lemma one_scale (q : ℕ) [NeZero q] (s : Stat) (ħ : ℝ)
    (hf : SqrtDens f ρ) (hw : Measurable w) {a : ℝ} (ha : 0 ≤ a)
    (hm : (ENNReal.ofReal a • ρ) univ ≤ 1) :
    universalF d q s ħ w (ENNReal.ofReal a • ρ) ≠ ∞ ∧
    (universalF d q s ħ w (ENNReal.ofReal a • ρ)).toReal =
      a * hf.weizLinear ħ ⟨1,hf.one_mem⟩ := by
  rw [(one_particle s (hf.scale ha) (0 : Fin q) hm ħ hw).2.2]
  refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf.scale ha).weiz_ne_top,?_⟩
  rw [hf.weizLinear_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  unfold weiz
  simp_rw [Flow.Reg.energy_const_mul, ← Finset.mul_sum, Flow.enorm_real_sq, Real.sq_sqrt ha,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
  ring

private lemma small_positive (hs : Supports q s ħ w ρ ℓ) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hm : ρ univ ≤ 1)
    (g : hf.multipliers) (hp : ∀ x, 0 ≤ g.val x) :
    0 ≤ (ℓ - hf.weizLinear ħ) g := by
  obtain ⟨Γ,hΓ,hd⟩ : ∃ Γ : GC d q s, Γ.IsMinimizer ħ w ∧ Γ.dens = ρ := by
    obtain ⟨hd,hΓ,_⟩ := one_particle s hf (0 : Fin q) hm ħ hw
    exact ⟨_,hΓ,hd⟩
  subst ρ
  exact hs.positive hΓ hħ hw hwe g hp

private lemma eq_weiz (hs : Supports q s ħ w ρ ℓ) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hm : ρ univ ≤ 1)
    (h1 : ℓ ⟨1,hf.one_mem⟩ ≤ hf.weizLinear ħ ⟨1,hf.one_mem⟩) :
    ℓ = hf.weizLinear ħ := by
  let u : hf.multipliers := ⟨1,hf.one_mem⟩
  have h₀ : (ℓ - hf.weizLinear ħ) u = 0 :=
    le_antisymm (sub_nonpos.mpr h1) (small_positive hs hħ hw hwe hm u (fun _ => zero_le_one))
  ext g
  obtain ⟨M,hM⟩ := g.property.2.1
  have hp := small_positive hs hħ hw hwe hm (M • u + g) (fun x => by
    change 0 ≤ M * 1 + g.val x
    linarith [(abs_le.mp (hM x)).1])
  have hn := small_positive hs hħ hw hwe hm (M • u - g) (fun x => by
    change 0 ≤ M * 1 - g.val x
    linarith [(abs_le.mp (hM x)).2])
  rw [map_add, map_smul, h₀, smul_zero, zero_add, LinearMap.sub_apply] at hp
  rw [map_sub, map_smul, h₀, smul_zero, LinearMap.sub_apply] at hn
  linarith

/-- Below and at mass one the supporting functional minimizing the slope
in the mass direction has e = 0 and correction identically zero. -/
theorem dual_one (hf : SqrtDens f ρ) (hħ : ħ ≠ 0) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hm : ρ univ ≤ 1) (hr : FiniteRay q s ħ w ρ) :
    Supports q s ħ w ρ (hf.weizLinear ħ) ∧
      dualIntercept q s ħ w hf (hf.weizLinear ħ) = 0 ∧
      HasCorrection hf ħ (hf.weizLinear ħ) 0 := by
  have hi := hr.interior hf hħ hw hwe
  obtain ⟨l,hs,he⟩ := hi.exists_support ⟨1,hf.one_mem⟩
  have h1 : l ⟨1,hf.one_mem⟩ ≤ hf.weizLinear ħ ⟨1,hf.one_mem⟩ := by
    rw [← EReal.coe_le_coe_iff, ← he]
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun ht1 => iSup_le fun _ => ?_
    have ht' : t ≤ 1 := by simpa using ht1 0
    have hm' : (ENNReal.ofReal (1 - t) • ρ) univ ≤ 1 := by
      rw [smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le
        (ENNReal.ofReal_le_one.mpr (by linarith))).trans hm
    rw [EReal.coe_le_coe_iff, removalQuot, div_le_iff₀ ht, one_value q s ħ hf hw hm]
    simp only [removedDens, Pi.one_apply, mul_one, withDensity_const]
    rw [(one_scale q s ħ hf hw (sub_nonneg.mpr ht') hm').2]
    linarith
  refine ⟨(eq_weiz hs hħ hw hwe hm h1) ▸ hs, ?_, ?_⟩
  · rw [dualIntercept, one_value q s ħ hf hw hm, sub_self]
  · exact ⟨measurable_zero, fun _ => le_rfl, integrable_zero _ _ _,
      fun g => by simp⟩

/-- The same zero correction realizes the minimum simultaneously for all
nonnegative directions, including at mass one. -/
theorem dual_one_removal (hf : SqrtDens f ρ) (hħ : ħ ≠ 0) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hm : ρ univ ≤ 1) (hr : FiniteRay q s ħ w ρ)
    (g : hf.multipliers) (hp : ∀ x, 0 ≤ g.val x) :
    removalRate q s ħ w ρ g.val = (hf.weizLinear ħ g : EReal) ∧
    Tendsto (removalQuot q s ħ w ρ g.val) (𝓝[>] 0) (𝓝 (hf.weizLinear ħ g)) := by
  have hi := hr.interior hf hħ hw hwe
  have hs := (dual_one hf hħ hw hwe hm hr).1
  have he : removalRate q s ħ w ρ g.val = (hf.weizLinear ħ g : EReal) := by
    apply le_antisymm (hs.rate_le g)
    obtain ⟨l,hl,he⟩ := hi.exists_support g
    rw [he,EReal.coe_le_coe_iff]
    exact sub_nonneg.mp (small_positive hl hħ hw hwe hm g hp)
  exact ⟨he, by simpa only [he,EReal.toReal_coe] using hi.limit g⟩

private lemma expand_mass (hm : ρ univ < 1) :
    ∃ a : ℝ, 1 < a ∧ (ENNReal.ofReal a • ρ) univ ≤ 1 := by
  have hfin := ne_top_of_lt (hm.trans ENNReal.one_lt_top)
  have hlt : (ρ univ).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr hm
  refine ⟨2 - (ρ univ).toReal, by linarith, ?_⟩
  rw [smul_apply, smul_eq_mul, ← ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 - (ρ univ).toReal)]
  nlinarith [sq_nonneg (1 - (ρ univ).toReal)]

theorem finiteRay_of_mass_lt_one (hf : SqrtDens f ρ) (hw : Measurable w) (hm : ρ univ < 1) :
    FiniteRay q s ħ w ρ := by
  obtain ⟨a,ha,hA⟩ := expand_mass hm
  refine ⟨a - 1,sub_pos.mpr ha,?_⟩
  rw [add_sub_cancel]
  exact (one_scale q s ħ hf hw (by linarith : 0 ≤ a) hA).1

/-- With a nonzero vacuum fraction the ray remains linear to the right of
the reference density. Every supporting functional is then Wρ. -/
theorem Supports.eq_weiz_of_mass_lt_one (hs : Supports q s ħ w ρ ℓ) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hm : ρ univ < 1) :
    ℓ = hf.weizLinear ħ := by
  obtain ⟨a,ha,hA⟩ := expand_mass hm
  have ha' : 0 ≤ a := by linarith
  obtain ⟨hF,he⟩ := one_scale q s ħ hf hw ha' hA
  have h := hs.raySupport hf.one_mem a ha' hF
  rw [he, sub_sub_cancel, one_value q s ħ hf hw hm.le] at h
  apply eq_weiz hs hħ hw hwe hm.le
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  linarith

/-- Full representation of all supporting functionals below mass one. -/
theorem correctionExists_of_mass_lt_one (hf : SqrtDens f ρ) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hm : ρ univ < 1) :
    CorrectionExists q s ħ w hf := by
  intro l hl
  rw [hl.eq_weiz_of_mass_lt_one hħ hw hwe hm]
  exact ⟨0, (dual_one hf hħ hw hwe hm.le
    (finiteRay_of_mass_lt_one (q := q) (s := s) hf hw hm)).2.2⟩

/-- Two-sided differentiability along every signed multiplier below mass one. -/
theorem dual_one_derivative (q : ℕ) [NeZero q] (s : Stat) (hf : SqrtDens f ρ)
    (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hm : ρ univ < 1) (g : hf.multipliers) :
    HasDerivAt
      (fun t => (universalF d q s ħ w (ρ.withDensity fun x => ENNReal.ofReal (1 + t * g.val x))).toReal)
      (hf.weizLinear ħ g) 0 := by
  have hr : FiniteRay q s ħ w ρ := finiteRay_of_mass_lt_one hf hw hm
  apply (hr.interior hf hħ hw hwe).derivative_of_supports g
  intro l hl
  rw [hl.eq_weiz_of_mass_lt_one hħ hw hwe hm]

end GCOT.GC
