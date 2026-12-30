import GCOT.BL
import GCOT.Flow
import GCOT.Conf

/-!
# The functional equation `W(x - y) = u(x) + u(y)` on an open set

If it holds almost everywhere on `B × B`, then `W` is almost everywhere constant on `B - B`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise

set_option linter.unusedSectionVars false

namespace GCOT

variable {d : ℕ} {B : Set (X d)}

/-- A property of the differences. -/
lemma ae_diff_of_ae_prod (hB : IsOpen B) {P : X d → Prop}
    (h : ∀ᵐ p ∂((volume : Measure (X d)).prod volume), p.1 ∈ B → p.2 ∈ B → P (p.1 - p.2)) :
    ∀ᵐ z, z ∈ B - B → P z := by
  have hT : MeasurePreserving (fun p : X d × X d => (p.2 + p.1, p.2)) (volume.prod volume) (volume.prod volume) := by
    have h1 := measurePreserving_prod_add (volume : Measure (X d)) (volume : Measure (X d))
    have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (X d))) (ν := volume)).comp
      (h1.comp Measure.measurePreserving_swap)
    exact h2
  have h3 := hT.quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with z hz hzB
  obtain ⟨a, ha, b, hb, rfl⟩ := hzB
  have hO : IsOpen {y : X d | y ∈ B ∧ y + (a - b) ∈ B} := hB.inter (hB.preimage (continuous_id.add continuous_const))
  have hpos : volume {y : X d | y ∈ B ∧ y + (a - b) ∈ B} ≠ 0 :=
    (hO.measure_pos volume ⟨b, hb, by simpa using ha⟩).ne'
  by_contra hP
  refine hpos (measure_mono_null ?_ (ae_iff.1 hz))
  rintro y ⟨h1, h2⟩ h4
  have := h4 h2 h1
  simp only [add_sub_cancel_left] at this
  exact hP this

/-- `g(x) + g(y) = 0` almost everywhere on `A × A` implies `g = 0`. -/
lemma ae_zero_of_add {A : Set (X d)} {g : X d → ℝ}
    (h : ∀ᵐ p ∂((volume : Measure (X d)).prod volume), p.1 ∈ A → p.2 ∈ A → g p.1 + g p.2 = 0) :
    ∀ᵐ x, x ∈ A → g x = 0 := by
  have h1 := Measure.ae_ae_of_ae_prod h
  by_cases h0 : ∀ᵐ x : X d, x ∉ A
  · filter_upwards [h0] with x hx hxA; exact absurd hxA hx
  · have h2 : ∃ᶠ x in ae (volume : Measure (X d)), x ∈ A := h0
    obtain ⟨x₀, hx₀A, hx₀⟩ := (h2.and_eventually h1).exists
    -- `g = - g(x₀)` almost everywhere on `A`
    have h3 : ∀ᵐ y : X d, y ∈ A → g y = - g x₀ := by
      filter_upwards [hx₀] with y hy hyA; linarith [hy hx₀A hyA]
    obtain ⟨x₁, ⟨hx₁A, hx₁⟩, hx₁'⟩ := ((h2.and_eventually h3).and_eventually h1).exists
    obtain ⟨x₂, ⟨hx₂A, hx₂⟩, hx₂'⟩ := ((h2.and_eventually h3).and_eventually hx₁').exists
    have h4 := hx₂' hx₁A hx₂A
    simp only at h4
    rw [hx₁ hx₁A, hx₂ hx₂A] at h4
    have h5 : g x₀ = 0 := by linarith
    filter_upwards [h3] with y hy hyA; rw [hy hyA, h5, neg_zero]

/-- The functional equation. -/
theorem ae_const_of_add (hB : IsOpen B) (hne : B.Nonempty) {W u : X d → ℝ} (hu : Measurable u)
    (h : ∀ᵐ p ∂((volume : Measure (X d)).prod volume), p.1 ∈ B → p.2 ∈ B → W (p.1 - p.2) = u p.1 + u p.2) :
    ∃ C, ∀ᵐ z, z ∈ B - B → W z = C := by
  -- invariance by translations
  have h1 : ∀ v : X d, ∀ᵐ x, x ∈ B → x + v ∈ B → u (x + v) = u x := by
    intro v
    have hT : MeasurePreserving (fun p : X d × X d => (p.1 + v, p.2 + v)) (volume.prod volume) (volume.prod volume) :=
      (measurePreserving_add_right (volume : Measure (X d)) v).prod (measurePreserving_add_right volume v)
    have h2 := hT.quasiMeasurePreserving.ae h
    have h3 := ae_zero_of_add (A := {x | x ∈ B ∧ x + v ∈ B}) (g := fun x => u (x + v) - u x) (by
      filter_upwards [h, h2] with p hp hp' hp1 hp2
      have e1 := hp hp1.1 hp2.1
      have e2 := hp' hp1.2 hp2.2
      rw [add_sub_add_right_eq_sub] at e2
      linarith)
    filter_upwards [h3] with x hx hx1 hx2
    linarith [hx ⟨hx1, hx2⟩]
  -- `u` is constant on `B`
  have hm : MeasurableSet {p : X d × X d | p.1 ∈ B → p.1 + p.2 ∈ B → u (p.1 + p.2) = u p.1} := by
    have m1 : MeasurableSet {p : X d × X d | p.1 ∈ B} := measurable_fst hB.measurableSet
    have m2 : MeasurableSet {p : X d × X d | p.1 + p.2 ∈ B} := (measurable_fst.add measurable_snd) hB.measurableSet
    have m3 : MeasurableSet {p : X d × X d | u (p.1 + p.2) = u p.1} :=
      measurableSet_eq_fun (hu.comp (measurable_fst.add measurable_snd)) (hu.comp measurable_fst)
    exact m1.imp (m2.imp m3)
  have h2 : ∀ᵐ p ∂((volume : Measure (X d)).prod volume), p.1 ∈ B → p.1 + p.2 ∈ B → u (p.1 + p.2) = u p.1 := by
    have h3 : ∀ᵐ v : X d, ∀ᵐ x : X d, x ∈ B → x + v ∈ B → u (x + v) = u x := Eventually.of_forall h1
    have hm' : MeasurableSet {p : X d × X d | p.2 ∈ B → p.2 + p.1 ∈ B → u (p.2 + p.1) = u p.2} := measurable_swap hm
    have h4 := (Measure.ae_prod_iff_ae_ae hm').2 h3
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h4
  have h3 := Measure.ae_ae_of_ae_prod h2
  have hpos : volume B ≠ 0 := (hB.measure_pos volume hne).ne'
  have hfr : ∃ᶠ x in ae (volume : Measure (X d)), x ∈ B := by
    rw [Filter.Frequently]; intro h0
    exact hpos (by simpa [ae_iff] using h0)
  obtain ⟨x₀, hx₀B, hx₀⟩ := (hfr.and_eventually h3).exists
  have h4 : ∀ᵐ y : X d, y ∈ B → u y = u x₀ := by
    have h5 := (measurePreserving_add_left (volume : Measure (X d)) (-x₀)).quasiMeasurePreserving.ae hx₀
    filter_upwards [h5] with y hy hyB
    simp only [add_neg_cancel_left] at hy
    exact hy hx₀B hyB
  refine ⟨u x₀ + u x₀, ae_diff_of_ae_prod hB ?_⟩
  have h5 : ∀ᵐ p : X d × X d ∂((volume : Measure (X d)).prod volume), p.1 ∈ B → u p.1 = u x₀ :=
    Measure.quasiMeasurePreserving_fst.ae h4
  have h6 : ∀ᵐ p : X d × X d ∂((volume : Measure (X d)).prod volume), p.2 ∈ B → u p.2 = u x₀ :=
    Measure.quasiMeasurePreserving_snd.ae h4
  filter_upwards [h, h5, h6] with p hp hp1 hp2 hpB hpB'
  rw [hp hpB hpB', hp1 hpB, hp2 hpB']

/-! ### Approximation of the open sets -/

lemma exists_bl_approx {E : Type*} [PseudoMetricSpace E] {U : Set E} (hU : IsOpen U) : ∃ f : ℕ → E → ℝ, (∀ n, BL (f n)) ∧
    (∀ n x, x ∉ U → f n x = 0) ∧ (∀ n x, 0 ≤ f n x ∧ f n x ≤ 1) ∧ ∀ x ∈ U, Tendsto (fun n => f n x) atTop (𝓝 1) := by
  by_cases hne : (Uᶜ).Nonempty
  · refine ⟨fun n x => min 1 (n * Metric.infDist x Uᶜ), fun n => ⟨⟨n, ?_⟩, 1, fun x => ?_⟩, fun n x hx => ?_, fun n x => ?_, fun x hx => ?_⟩
    · have h1 : LipschitzWith (n * 1 : ℝ≥0) fun x : E => (n : ℝ) * Metric.infDist x Uᶜ := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        have := (Metric.lipschitz_infDist_pt Uᶜ).dist_le_mul x y
        rw [Real.dist_eq] at this
        simp only [NNReal.coe_one, one_mul] at this
        simp only [mul_one, NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)
      rw [mul_one] at h1
      exact h1.const_min 1
    · rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))]; exact min_le_left _ _
    · simp only
      rw [Metric.infDist_zero_of_mem hx, mul_zero, min_eq_right zero_le_one]
    · exact ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg), min_le_left _ _⟩
    · have hpos : 0 < Metric.infDist x Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 (by simpa using hx)
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (1 / Metric.infDist x Uᶜ)
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [min_eq_left]
      rw [← div_le_iff₀ hpos]
      exact hN.trans (by exact_mod_cast hn)
  · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    exact ⟨fun _ _ => 1, fun _ => BL.const 1, fun _ x hx => absurd (by rw [hne]; trivial) hx, fun _ _ => ⟨zero_le_one, le_rfl⟩,
      fun _ _ => tendsto_const_nhds⟩

/-- Two finite measures on a product, tested with products of squares of functions which vanish off `B`. -/
lemma ext_of_test (hB : IsOpen B) {μ₁ μ₂ : Measure (X d × X d)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h1 : ∀ᵐ p ∂μ₁, p.1 ∈ B ∧ p.2 ∈ B) (h2 : ∀ᵐ p ∂μ₂, p.1 ∈ B ∧ p.2 ∈ B)
    (h : ∀ f f' : X d → ℝ, BL f → BL f' → (∀ x, x ∉ B → f x = 0) → (∀ x, x ∉ B → f' x = 0) →
      ∫⁻ p, ENNReal.ofReal (f p.1 ^ 2) * ENNReal.ofReal (f' p.2 ^ 2) ∂μ₁
        = ∫⁻ p, ENNReal.ofReal (f p.1 ^ 2) * ENNReal.ofReal (f' p.2 ^ 2) ∂μ₂) : μ₁ = μ₂ := by
  have key : ∀ U V : Set (X d), IsOpen U → IsOpen V → μ₁ (U ×ˢ V) = μ₂ (U ×ˢ V) := by
    intro U V hU hV
    obtain ⟨f, f1, f2, f3, f4⟩ := exists_bl_approx (hU.inter hB)
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_bl_approx (hV.inter hB)
    have hlim : ∀ (ν : Measure (X d × X d)) [IsFiniteMeasure ν], (∀ᵐ p ∂ν, p.1 ∈ B ∧ p.2 ∈ B) →
        Tendsto (fun n => ∫⁻ p, ENNReal.ofReal (f n p.1 ^ 2) * ENNReal.ofReal (g n p.2 ^ 2) ∂ν) atTop (𝓝 (ν (U ×ˢ V))) := by
      intro ν _ hν
      rw [← lintegral_indicator_one (hU.measurableSet.prod hV.measurableSet)]
      refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (fun n => ?_) (by simp) ?_
      · exact (((f1 n).continuous.measurable.comp measurable_fst).pow_const 2).ennreal_ofReal.mul
          (((g1 n).continuous.measurable.comp measurable_snd).pow_const 2).ennreal_ofReal
      · refine Eventually.of_forall fun p => ?_
        have a1 : ENNReal.ofReal (f n p.1 ^ 2) ≤ 1 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (f3 n _).1 (f3 n _).2)
        have a2 : ENNReal.ofReal (g n p.2 ^ 2) ≤ 1 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (g3 n _).1 (g3 n _).2)
        exact (mul_le_mul' a1 a2).trans (one_mul 1).le
      · filter_upwards [hν] with p hp
        by_cases hpm : p ∈ U ×ˢ V
        · rw [indicator_of_mem hpm, Pi.one_apply]
          have b1 := ((ENNReal.continuous_ofReal.tendsto _).comp ((f4 p.1 ⟨hpm.1, hp.1⟩).pow 2))
          have b2 := ((ENNReal.continuous_ofReal.tendsto _).comp ((g4 p.2 ⟨hpm.2, hp.2⟩).pow 2))
          simp only [one_pow, ENNReal.ofReal_one] at b1 b2
          have b3 := ENNReal.Tendsto.mul b1 (Or.inl one_ne_zero) b2 (Or.inl one_ne_zero)
          rw [one_mul] at b3
          exact b3
        · rw [indicator_of_notMem hpm]
          refine tendsto_const_nhds.congr fun n => ?_
          by_cases hp1 : p.1 ∈ U
          · have : p.2 ∉ V := fun hv => hpm ⟨hp1, hv⟩
            rw [g2 n p.2 (fun hx => this hx.1)]; simp
          · rw [f2 n p.1 (fun hx => hp1 hx.1)]; simp
    refine tendsto_nhds_unique (hlim μ₁ h1) ((hlim μ₂ h2).congr fun n => ?_)
    exact (h _ _ (f1 n) (g1 n) (fun x hx => f2 n x fun hx' => hx hx'.2) (fun x hx => g2 n x fun hx' => hx hx'.2)).symm
  have hsp : IsCountablySpanning {U : Set (X d) | IsOpen U} := ⟨fun _ => univ, fun _ => (isOpen_univ : IsOpen (univ : Set (X d))), iUnion_const _⟩
  refine ext_of_generate_finite (image2 (· ×ˢ ·) {U : Set (X d) | IsOpen U} {V : Set (X d) | IsOpen V}) ?_
    (isPiSystem_isOpen.prod isPiSystem_isOpen) ?_ ?_
  · refine (generateFrom_eq_prod ?_ ?_ hsp hsp).symm <;> exact (BorelSpace.measurable_eq).symm
  · rintro _ ⟨U, hU, V, hV, rfl⟩; exact key U V hU hV
  · rw [← univ_prod_univ]; exact key _ _ isOpen_univ isOpen_univ

end GCOT
