import GCOT.Prelim

/-!
# One-sided mass removal

The limit in `eq:exc_removal` is a supremum of secant slopes. We take the
supremum only over parameters with a nonnegative remaining density and a
finite energy, so no value is assigned by subtracting infinite quantities.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT
noncomputable section

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)} {η : X d → ℝ}

def removedDens (ρ : Measure (X d)) (η : X d → ℝ) (t : ℝ) : Measure (X d) :=
  ρ.withDensity fun x => ENNReal.ofReal (1 - t * η x)

lemma removedDens_mix (ρ : Measure (X d)) (hη : Measurable η) {u t : ℝ}
    (ht : ∀ x, t*η x ≤ 1) {a b : ℝ≥0} (hab : a + b = 1) (hu : u = b*t) :
    removedDens ρ η u = a • ρ + b • removedDens ρ η t := by
  have hm : Measurable fun x => ENNReal.ofReal (1 - t*η x) := by fun_prop
  have ha : (a : ℝ) + b = 1 := by exact_mod_cast hab
  have he : (fun x => ENNReal.ofReal (1-u*η x)) = (a : ℝ≥0∞) • (1 : X d → ℝ≥0∞) +
      (b : ℝ≥0∞) • (fun x => ENNReal.ofReal (1-t*η x)) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
    rw [show 1-u*η x = a + (b : ℝ)*(1-t*η x) by rw [hu]; linarith,
      ENNReal.ofReal_add a.coe_nonneg (mul_nonneg b.coe_nonneg (sub_nonneg.mpr (ht x))),
      ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  unfold removedDens
  rw [he, withDensity_add_left (measurable_one.const_smul _), withDensity_smul _ measurable_one,
    withDensity_one, withDensity_smul _ hm, ENNReal.smul_def, ENNReal.smul_def]

namespace GC

def removalQuot (q : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞) (ρ : Measure (X d))
    (η : X d → ℝ) (t : ℝ) : ℝ :=
  ((universalF d q s ħ w ρ).toReal -
    (universalF d q s ħ w (removedDens ρ η t)).toReal) / t

def removalRate (q : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞) (ρ : Measure (X d))
    (η : X d → ℝ) : EReal :=
  ⨆ t : ℝ, ⨆ _ : 0 < t, ⨆ _ : ∀ x, t * η x ≤ 1,
    ⨆ _ : universalF d q s ħ w (removedDens ρ η t) ≠ ∞, (removalQuot q s ħ w ρ η t : EReal)

lemma removalQuot_anti (hw : Measurable w) (hη : Measurable η)
    (hf : universalF d q s ħ w ρ ≠ ∞) {u t : ℝ} (hu : 0 < u) (hut : u ≤ t)
    (ht : ∀ x, t * η x ≤ 1) (hft : universalF d q s ħ w (removedDens ρ η t) ≠ ∞) :
    removalQuot q s ħ w ρ η t ≤ removalQuot q s ħ w ρ η u := by
  have ht0 := hu.trans_le hut
  let b : ℝ≥0 := ⟨u/t, (div_pos hu ht0).le⟩
  let a : ℝ≥0 := ⟨1-u/t, sub_nonneg.mpr ((div_le_one ht0).mpr hut)⟩
  have hab : a+b = 1 := by apply NNReal.eq; change 1-u/t+u/t = 1; ring
  have he : u = (b : ℝ)*t := (div_mul_cancel₀ u ht0.ne').symm
  have h := universalE_convex (q := q) (s := s) ħ (measurable_pairC hw) ρ (removedDens ρ η t) hab
  rw [← removedDens_mix ρ hη ht hab he, universalE_pairC, universalE_pairC, universalE_pairC] at h
  have h1 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := a)) hf
  have h2 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := b)) hft
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1,h2⟩) h
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.coe_toReal] at h3
  rw [show (a : ℝ) = 1-u/t from rfl, show (b : ℝ) = u/t from rfl] at h3
  unfold removalQuot
  rw [div_le_div_iff₀ ht0 hu]
  field_simp at h3
  linarith

/-- Convexity gives existence of the right limit, with +∞ allowed. -/
theorem removal_limit (hw : Measurable w) (hη : Measurable η)
    (hf : universalF d q s ħ w ρ ≠ ∞)
    (hadm : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ x, t*η x ≤ 1) ∧
      universalF d q s ħ w (removedDens ρ η t) ≠ ∞) :
    removalRate q s ħ w ρ η ≠ ⊥ ∧
    Tendsto (fun t => (removalQuot q s ħ w ρ η t : EReal)) (𝓝[>] 0)
      (𝓝 (removalRate q s ħ w ρ η)) := by
  have hub : ∀ᶠ t in 𝓝[>] (0 : ℝ), (removalQuot q s ħ w ρ η t : EReal) ≤
      removalRate q s ħ w ρ η := by
    filter_upwards [hadm, self_mem_nhdsWithin] with t ht ht0
    exact le_iSup_of_le t (le_iSup_of_le (show 0 < t from ht0)
      (le_iSup_of_le ht.1 (le_iSup_of_le ht.2 le_rfl)))
  obtain ⟨t,ht⟩ := hub.exists
  refine ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) ht, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    simp only [removalRate, lt_iSup_iff] at ha
    obtain ⟨u, hu, h1, h2, h3⟩ := ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)]
      with v hv hvu
    exact h3.trans_le (EReal.coe_le_coe_iff.mpr (removalQuot_anti hw hη hf hv (le_of_lt hvu) h1 h2))
  · exact fun _ ha => hub.mono fun _ ht' => ht'.trans_lt ha

/-- A quadratic upper bound on the energy after localization gives a lower
bound for the removal rate without any differentiability assumption on F. -/
theorem removal_of_expansion (hw : Measurable w) (hη : Measurable η)
    (hf : universalF d q s ħ w ρ ≠ ∞) {A C : ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ x, t * η x ≤ 1) ∧
      universalF d q s ħ w (removedDens ρ η t) ≠ ∞ ∧
      (universalF d q s ħ w (removedDens ρ η t)).toReal ≤
        (universalF d q s ħ w ρ).toReal - t*A + t^2*C) :
    (A : EReal) ≤ removalRate q s ħ w ρ η ∧
    Tendsto (fun t => (removalQuot q s ħ w ρ η t : EReal)) (𝓝[>] 0)
      (𝓝 (removalRate q s ħ w ρ η)) := by
  have ht := (removal_limit hw hη hf (h.mono fun _ h' => ⟨h'.1,h'.2.1⟩)).2
  have ha : Tendsto (fun t : ℝ => A - t*C) (𝓝[>] 0) (𝓝 A) := by
    simpa using ((tendsto_const_nhds (x := A)).sub
      (tendsto_nhdsWithin_of_tendsto_nhds (a := (0 : ℝ)) tendsto_id |>.mul_const C))
  refine ⟨le_of_tendsto_of_tendsto (EReal.tendsto_coe.mpr ha) ht ?_,ht⟩
  filter_upwards [h, self_mem_nhdsWithin] with t he ht0
  rw [EReal.coe_le_coe_iff, removalQuot, le_div_iff₀ (show 0 < t from ht0)]
  linarith [he.2.2]

end GC
end
end GCOT
