import GCOT.NecPair
import GCOT.NecAbs
import GCOT.DisjProd

/-!
# The family of tubes

The hypotheses of the abstract theorem for the family of tubes, and a trial state with one particle in each tube.
-/

open MeasureTheory Filter Topology Set Laplacian InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d : ℕ} [NeZero d]

/-- The sum of the functions on the tubes. -/
noncomputable def sumB {L : ℕ} (ℓ : ℝ) (b : X d → ℝ) (R : Fin L → X d ≃ₗᵢ[ℝ] X d) (x : X d) : ℝ := ∑ i, tubB ℓ b R i x

/-- The sum of the supersolutions. -/
noncomputable def sumG {L : ℕ} (ℓ : ℝ) (g : X d → ℝ) (R : Fin L → X d ≃ₗᵢ[ℝ] X d) (x : X d) : ℝ := ∑ i, g (sim (R i) ℓ x)

omit [NeZero d] in
lemma contDiff_sim {f : X d → ℝ} (hf : ContDiff ℝ 2 f) (R : X d ≃ₗᵢ[ℝ] X d) (ℓ : ℝ) : ContDiff ℝ 2 fun x => f (sim R ℓ x) :=
  hf.comp (sim R ℓ).contDiff

omit [NeZero d] in
lemma hasCompactSupport_sim {f : X d → ℝ} (hf : HasCompactSupport f) (R : X d ≃ₗᵢ[ℝ] X d) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    HasCompactSupport fun x => f (sim R ℓ x) := by
  obtain ⟨M, hM, h⟩ := hf.exists_pos_le_norm
  refine HasCompactSupport.intro (isCompact_closedBall (0 : X d) (ℓ * M)) fun x hx => h _ ?_
  rw [mem_closedBall_zero_iff, not_le, norm_sim R hℓ x] at hx
  exact (lt_of_mul_lt_mul_left hx hℓ.le).le

namespace Tubes

variable {a w K ℓ : ℝ} {L : ℕ} {b g : X d → ℝ} {i1 : Fin d} {R : Fin L → X d ≃ₗᵢ[ℝ] X d} (T : Tubes d a w K ℓ L b g i1 R)
include T

lemma uniq {i j : Fin L} {x : X d} (hi : b (sim (R i) ℓ x) ≠ 0) (hj : b (sim (R j) ℓ x) ≠ 0) : i = j := by
  by_contra h
  have := (T.sep h hi hj).1
  simp at this

lemma sumB_eq {i : Fin L} {x : X d} (hi : b (sim (R i) ℓ x) ≠ 0) : sumB ℓ b R x = tubB ℓ b R i x := by
  unfold sumB
  refine Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h
  by_contra h
  exact hj (T.uniq ((T.tubB_ne j x).1 h) hi)

lemma sumG_eq {i : Fin L} {x : X d} (hi : b (sim (R i) ℓ x) ≠ 0) : sumG ℓ g R x = g (sim (R i) ℓ x) := by
  unfold sumG
  refine Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h
  by_contra h
  exact hj (T.uniq ((T.U.suppg _).1 h) hi)

omit T [NeZero d] in
lemma exists_of_sumB {x : X d} (h : sumB ℓ b R x ≠ 0) : ∃ i, b (sim (R i) ℓ x) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine h (Finset.sum_eq_zero fun i _ => ?_)
  unfold tubB; rw [hcon i, mul_zero]

lemma eventually_ne {i : Fin L} {x : X d} (hi : b (sim (R i) ℓ x) ≠ 0) : ∀ᶠ y in 𝓝 x, b (sim (R i) ℓ y) ≠ 0 :=
  (T.U.hb.continuous.comp (sim (R i) ℓ).continuous).continuousAt.eventually_ne hi

lemma contDiff_tubB (i : Fin L) : ContDiff ℝ 2 (tubB ℓ b R i) := contDiff_const.mul (contDiff_sim T.U.hb (R i) ℓ)

lemma hasCompactSupport_tubB (i : Fin L) : HasCompactSupport (tubB ℓ b R i) := (hasCompactSupport_sim T.U.hbc (R i) T.hℓ).mul_left

/-- The logarithmic Laplacian of the sum. -/
lemma lap_sumB {i : Fin L} {x : X d} (hi : b (sim (R i) ℓ x) ≠ 0) :
    Δ (sumB ℓ b R) x / sumB ℓ b R x = (ℓ⁻¹) ^ 2 * (Δ b (sim (R i) ℓ x) / b (sim (R i) ℓ x)) ∧ Δ (sumB ℓ b R) x = Δ (tubB ℓ b R i) x := by
  have hℓ := T.hℓ
  have hc : √((ℓ ^ d)⁻¹) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 : sumB ℓ b R =ᶠ[𝓝 x] tubB ℓ b R i := (T.eventually_ne hi).mono fun y hy => T.sumB_eq hy
  have h2 : Δ (sumB ℓ b R) x = Δ (tubB ℓ b R i) x := (laplacian_congr_nhds h1).eq_of_nhds
  have h3 : Δ (tubB ℓ b R i) x = √((ℓ ^ d)⁻¹) * ((ℓ⁻¹) ^ 2 * Δ b (sim (R i) ℓ x)) := by
    have h4 : tubB ℓ b R i = √((ℓ ^ d)⁻¹) • fun y => b (sim (R i) ℓ y) := rfl
    rw [h4, laplacian_smul _ (contDiff_sim T.U.hb (R i) ℓ).contDiffAt, laplacian_sim (R i) ℓ T.U.hb x, smul_eq_mul]
  refine ⟨?_, h2⟩
  rw [h2, h3, T.sumB_eq hi]
  unfold tubB
  rw [mul_div_mul_left _ _ hc, mul_div_assoc]

lemma lap_sumG {i : Fin L} {x : X d} (hi : b (sim (R i) ℓ x) ≠ 0) :
    Δ (sumG ℓ g R) x / sumG ℓ g R x = (ℓ⁻¹) ^ 2 * (Δ g (sim (R i) ℓ x) / g (sim (R i) ℓ x)) := by
  have h1 : sumG ℓ g R =ᶠ[𝓝 x] fun y => g (sim (R i) ℓ y) := (T.eventually_ne hi).mono fun y hy => T.sumG_eq hy
  rw [(laplacian_congr_nhds h1).eq_of_nhds, laplacian_sim (R i) ℓ T.U.hg x, T.sumG_eq hi, mul_div_assoc]

/-- The hypotheses of the abstract theorem. -/
theorem necData {ħ H : ℝ} (hħ : 0 < ħ) (hH : 0 < H) (hH2 : ħ ^ 2 = H * ℓ) (hHa : H * a ^ (1 / 4 : ℝ) / 8 = 1) (hK : 0 ≤ K) :
    NecData d ħ (H * (4 * K + 1) / ℓ) (sumB ℓ b R) (sumG ℓ g R) (ℓ * a) (2 * ℓ) where
  hħ := hħ
  hκ := by have := T.hℓ; positivity
  hr := mul_pos T.hℓ T.ha
  hB := by unfold sumB; exact ContDiff.sum fun i _ => T.contDiff_tubB i
  hBc := by
    have h : sumB ℓ b R = ∑ i, tubB ℓ b R i := by ext x; unfold sumB; rw [Finset.sum_apply]
    rw [h]
    exact HasCompactSupport.finset_sum fun i _ => T.hasCompactSupport_tubB i
  hB0 := fun x => Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (T.U.hb0 _)
  hγ := by unfold sumG; exact ContDiff.sum fun i _ => contDiff_sim T.U.hg (R i) ℓ
  hγc := by
    have h : sumG ℓ g R = ∑ i, fun x => g (sim (R i) ℓ x) := by ext x; unfold sumG; rw [Finset.sum_apply]
    rw [h]
    exact HasCompactSupport.finset_sum fun i _ => hasCompactSupport_sim T.U.hgc (R i) T.hℓ
  hγ0 := fun x => Finset.sum_nonneg fun i _ => T.U.hg0 _
  supp := fun x hx => by
    obtain ⟨i, hi⟩ := exists_of_sumB hx
    rw [T.sumG_eq hi]; exact (T.U.suppg _).2 hi
  low := fun x hx => by
    obtain ⟨i, hi⟩ := exists_of_sumB hx
    obtain ⟨h1, h2, h3, h4⟩ := T.norm_bounds hi
    exact (mul_le_mul_of_nonneg_left h1.le T.hℓ.le).trans h3
  up := fun x hx => by
    obtain ⟨i, hi⟩ := exists_of_sumB hx
    obtain ⟨h1, h2, h3, h4⟩ := T.norm_bounds hi
    have := T.hℓ
    nlinarith
  comp := fun x hx => by
    obtain ⟨i, hi⟩ := exists_of_sumB hx
    obtain ⟨h1, h2, h3, h4⟩ := T.norm_bounds hi
    have hℓ := T.hℓ
    rw [(T.lap_sumB hi).1, T.lap_sumG hi]
    have h5 := T.U.comp _ hi
    set u := sim (R i) ℓ x with hu
    have hu0 : 0 < u 0 := T.ha.trans h1
    set p := Δ b u / b u with hp
    set p' := Δ g u / g u with hp'
    have e1 : ∀ t : ℝ, ħ ^ 2 * (ℓ⁻¹ ^ 2 * t) = H / ℓ * t := fun t => by rw [hH2]; field_simp
    rw [e1, e1]
    have h6 : 1 / ‖x‖ ≤ 1 / (ℓ * u 0) := one_div_le_one_div_of_le (mul_pos hℓ hu0) h3
    have h7 : H / ℓ * (a ^ (1 / 4 : ℝ) / 8 / u 0) = 1 / (ℓ * u 0) := by
      have : H / ℓ * (a ^ (1 / 4 : ℝ) / 8 / u 0) = (H * a ^ (1 / 4 : ℝ) / 8) / (ℓ * u 0) := by field_simp
      rw [this, hHa]
    have h8 := mul_le_mul_of_nonneg_left h5 (div_pos hH hℓ).le
    have h9 : H / ℓ * (p + (4 * K + 1) - a ^ (1 / 4 : ℝ) / 8 / u 0) = H / ℓ * p + H * (4 * K + 1) / ℓ - 1 / (ℓ * u 0) := by
      rw [mul_sub, h7]; ring
    rw [h9] at h8
    linarith

/-- The attraction of the nucleus on one tube. -/
lemma attr_ge {H : ℝ} (hHa : H * a ^ (1 / 4 : ℝ) / 8 = 1) (i : Fin L) :
    Integrable (fun x => 1 / (2 * ‖x‖) * tubB ℓ b R i x ^ 2) ∧ H / (256 * ℓ) ≤ ∫ x, 1 / (2 * ‖x‖) * tubB ℓ b R i x ^ 2 := by
  have hℓ := T.hℓ
  have ha := T.ha
  have hc := (T.contDiff_tubB i).continuous
  have h0 : ∀ x, 0 ≤ 1 / (2 * ‖x‖) * tubB ℓ b R i x ^ 2 := fun x => by positivity
  have hm : Measurable fun x : X d => 1 / (2 * ‖x‖) * tubB ℓ b R i x ^ 2 := by
    have := hc.measurable
    fun_prop
  have hi2 : Integrable fun x => tubB ℓ b R i x ^ 2 := by
    refine (hc.pow 2).integrable_of_hasCompactSupport ?_
    simp_rw [sq]; exact (T.hasCompactSupport_tubB i).mul_right
  have hi : Integrable fun x => 1 / (2 * ‖x‖) * tubB ℓ b R i x ^ 2 := by
    refine (hi2.const_mul (1 / (2 * (ℓ * a)))).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (h0 x)]
    by_cases hx : tubB ℓ b R i x = 0
    · rw [hx]; simp
    · obtain ⟨h1, h2, h3, h4⟩ := T.norm_bounds ((T.tubB_ne i x).1 hx)
      have h5 : ℓ * a ≤ ‖x‖ := (mul_le_mul_of_nonneg_left h1.le hℓ.le).trans h3
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  refine ⟨hi, ?_⟩
  have hm0 : Measurable fun u : X d => ENNReal.ofReal (1 / u 0) := by fun_prop
  have hP : 0 < a ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ha _
  have h1 : H / (256 * ℓ) = 1 / (4 * ℓ) * (1 / (8 * a ^ (1 / 4 : ℝ))) := by
    have h2 : H = 8 / a ^ (1 / 4 : ℝ) := by rw [eq_div_iff hP.ne']; linarith
    rw [h2]; field_simp; norm_num
  have h2 : ENNReal.ofReal (H / (256 * ℓ)) ≤ ENNReal.ofReal (∫ x, 1 / (2 * ‖x‖) * tubB ℓ b R i x ^ 2) := by
    rw [h1, ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
    refine (mul_le_mul_right T.U.lower _).trans ?_
    rw [← T.lintegral_tub i (F := fun u => ENNReal.ofReal (1 / u 0)) hm0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    by_cases hx : tubB ℓ b R i x = 0
    · simp only [hx]; simp
    · obtain ⟨h1, h2, h3, h4⟩ := T.norm_bounds ((T.tubB_ne i x).1 hx)
      have hu := ha.trans h1
      rw [ENNReal.ofReal_mul (by positivity), Flow.enorm_real_sq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by linarith [mul_pos hℓ hu]) (by linarith)
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg h0)).1 h2

/-- The mutual interaction of all tubes. -/
lemma pairs_le : ∑ i : Fin L, ∑ j ∈ Finset.Ioi i, ∫⁻ x, (∫⁻ y, coul (x - y) * ‖tubB ℓ b R j y‖ₑ ^ 2) * ‖tubB ℓ b R i x‖ₑ ^ 2
    ≤ ENNReal.ofReal (64 * mutI.toReal * L ^ 2 / ℓ) := by
  have hℓ := T.hℓ
  have h1 : ∀ i j : Fin L, pw (1 / 2) ((i : ℝ) / L - (j : ℝ) / L) = pw (1 / 2) (((j : ℝ) - i) / L) := fun i j => by
    unfold pw; rw [abs_sub_comm, ← sub_div]
  calc _ ≤ ∑ i : Fin L, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (2 / ℓ) * (16 * mutI) * pw (1 / 2) (((j : ℝ) - i) / L) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        refine (T.pair_le (Finset.mem_Ioi.1 hj).ne).trans (le_of_eq ?_)
        rw [h1]; ring
    _ = ENNReal.ofReal (2 / ℓ) * (16 * mutI) * ∑ i : Fin L, ∑ j ∈ Finset.Ioi i, pw (1 / 2) (((j : ℝ) - i) / L) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (2 / ℓ) * (16 * mutI) * ENNReal.ofReal (2 * L ^ 2) := mul_le_mul_right (sum_pairs L) _
    _ = ENNReal.ofReal (64 * mutI.toReal * L ^ 2 / ℓ) := by
        have h2 : mutI = ENNReal.ofReal mutI.toReal := (ENNReal.ofReal_toReal mutI_ne_top).symm
        have h3 : (16 : ℝ≥0∞) = ENNReal.ofReal 16 := by simp
        have h4 : 0 ≤ mutI.toReal := ENNReal.toReal_nonneg
        rw [h2, h3, ENNReal.toReal_ofReal h4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

variable {q : ℕ}

/-- **The trial state** with one particle in each tube. -/
theorem trial (s : Stat) (σ₀ : Fin q) {ħ H : ℝ} (hHa : H * a ^ (1 / 4 : ℝ) / 8 = 1) :
    ∃ C : Comp d q s L, C.trace = 1 ∧ C.dens {x | sumB ℓ b R x ≠ 0}ᶜ = 0 ∧ C.FinE (potW ħ (sumB ℓ b R)) ∧
      C.eV ħ (potW ħ (sumB ℓ b R)) ≤ -(L * (H / (256 * ℓ))) + 64 * mutI.toReal * L ^ 2 / ℓ := by
  have hℓ := T.hℓ
  have hbm : ∀ i, Measurable (tubB ℓ b R i) := fun i => (T.contDiff_tubB i).continuous.measurable
  have hBm : Measurable (sumB ℓ b R) := by
    unfold sumB; exact Finset.measurable_fun_sum _ fun i _ => hbm i
  have hn : ∀ i, ∫⁻ x, ‖tubB ℓ b R i x‖ₑ ^ 2 = 1 := fun i => by
    have h := T.lintegral_tub i (F := fun _ => 1) measurable_const
    simp only [one_mul] at h
    rw [h, T.U.norm]
  obtain ⟨C, c1, c2, c3, c4⟩ := exists_disjProd (d := d) s σ₀ L (tubB ℓ b R) (fun i => {x | tubB ℓ b R i x ≠ 0}) hbm hn
    (fun i => (hbm i (measurableSet_singleton 0)).compl) (fun i x hx => by simpa using hx)
    (fun i j hij => Set.disjoint_left.2 fun x hx hy => hij (T.uniq ((T.tubB_ne i x).1 hx) ((T.tubB_ne j x).1 hy)))
  have hW := fun i => weiz_c2 (T.contDiff_tubB i) (T.hasCompactSupport_tubB i)
  -- the density as a sum of measures
  set ν : Fin L → Measure (X d) := fun i => volume.withDensity fun x => ‖tubB ℓ b R i x‖ₑ ^ 2 with hν
  have hν1 : ∀ i (φ : X d → ℝ≥0∞), Measurable φ → ∫⁻ x, φ x ∂(ν i) = ∫⁻ x, φ x * ‖tubB ℓ b R i x‖ₑ ^ 2 := fun i φ hφ => by
    rw [hν]
    simp only
    rw [lintegral_withDensity_eq_lintegral_mul _ ((hbm i).eNorm.pow_const 2) hφ]
    exact lintegral_congr fun x => by simp only [Pi.mul_apply]; rw [mul_comm]
  have hdens : C.dens = ∑ i, ν i := by
    refine Comp.measure_ext_lintegral fun φ hφ => ?_
    rw [c2 φ hφ, lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun i _ => (hν1 i φ hφ).symm
  set W := potW ħ (sumB ℓ b R) with hWd
  have hpt : ∀ i x, W x * tubB ℓ b R i x ^ 2 = ħ ^ 2 * (tubB ℓ b R i x * Δ (tubB ℓ b R i) x) - 1 / (2 * ‖x‖) * tubB ℓ b R i x ^ 2 := fun i x => by
    by_cases hx : tubB ℓ b R i x = 0
    · rw [hx]; simp
    · have hx' := (T.tubB_ne i x).1 hx
      have h1 : W x = ħ ^ 2 * (Δ (tubB ℓ b R i) x / tubB ℓ b R i x) - 1 / (2 * ‖x‖) := by
        rw [hWd]; unfold potW; rw [(T.lap_sumB hx').2, T.sumB_eq hx']
      rw [h1]
      generalize 1 / (2 * ‖x‖) = t
      field_simp
  have hint : ∀ i, Integrable W (ν i) ∧ ∫ x, W x ∂(ν i) = -(ħ ^ 2 * (weiz (tubB ℓ b R i)).toReal) - ∫ x, 1 / (2 * ‖x‖) * tubB ℓ b R i x ^ 2 := fun i => by
    obtain ⟨h1, h2⟩ := integral_sqDens (f := W) (hbm i) (hν1 i)
    obtain ⟨a1, -⟩ := T.attr_ge hHa i
    obtain ⟨w1, w2, w3⟩ := hW i
    have h3 : (fun x => W x * tubB ℓ b R i x ^ 2) = fun x => ħ ^ 2 * (tubB ℓ b R i x * Δ (tubB ℓ b R i) x) - 1 / (2 * ‖x‖) * tubB ℓ b R i x ^ 2 := funext (hpt i)
    refine ⟨h1.2 ?_, ?_⟩
    · rw [h3]; exact (w1.const_mul _).sub a1
    · rw [h2, h3, integral_sub (w1.const_mul _) a1, integral_const_mul, w3]; ring
  have hcost : C.cost coul ≤ ENNReal.ofReal (64 * mutI.toReal * L ^ 2 / ℓ) := by
    rw [c3 coul measurable_coul coul_neg]; exact T.pairs_le
  have hkin : ∑ i, weiz (tubB ℓ b R i) ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ => (hW i).2.1
  have hF : C.FinE W := ⟨ne_top_of_le_ne_top hkin c4, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcost, by
    rw [hdens]; exact integrable_finsetSum_measure.2 fun i _ => (hint i).1⟩
  refine ⟨C, c1, ?_, hF, ?_⟩
  · have hT : MeasurableSet {x | sumB ℓ b R x ≠ 0}ᶜ := (hBm (measurableSet_singleton 0)).compl.compl
    have h1 := c2 (indicator {x | sumB ℓ b R x ≠ 0}ᶜ 1) (measurable_one.indicator hT)
    rw [lintegral_indicator_one hT] at h1
    rw [h1]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← lintegral_zero (μ := (volume : Measure (X d)))]
    refine lintegral_congr fun x => ?_
    by_cases hx : tubB ℓ b R i x = 0
    · rw [hx]; simp
    · have h2 : x ∉ {x | sumB ℓ b R x ≠ 0}ᶜ := fun h => h (by rw [mem_ofPred_eq, T.sumB_eq ((T.tubB_ne i x).1 hx)]; exact hx)
      rw [indicator_of_notMem h2, zero_mul]
  · have e1 : ∫ x, W x ∂C.dens = ∑ i, (-(ħ ^ 2 * (weiz (tubB ℓ b R i)).toReal) - ∫ x, 1 / (2 * ‖x‖) * tubB ℓ b R i x ^ 2) := by
      rw [hdens, integral_finsetSum_measure fun i _ => (hint i).1]
      exact Finset.sum_congr rfl fun i _ => (hint i).2
    have e2 : C.kinetic.toReal ≤ ∑ i, (weiz (tubB ℓ b R i)).toReal := by
      rw [← ENNReal.toReal_sum fun i _ => (hW i).2.1]
      exact ENNReal.toReal_mono hkin c4
    have e3 : (C.cost coul).toReal ≤ 64 * mutI.toReal * L ^ 2 / ℓ :=
      ENNReal.toReal_le_of_le_ofReal (by have : 0 ≤ mutI.toReal := ENNReal.toReal_nonneg; positivity) hcost
    have e4 : (L : ℝ) * (H / (256 * ℓ)) ≤ ∑ i, ∫ x, 1 / (2 * ‖x‖) * tubB ℓ b R i x ^ 2 := by
      calc (L : ℝ) * (H / (256 * ℓ)) = ∑ _i : Fin L, H / (256 * ℓ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => (T.attr_ge hHa i).2
    unfold Comp.eV
    rw [e1, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have e5 := mul_le_mul_of_nonneg_left e2 (sq_nonneg ħ)
    linarith

end Tubes

end GCOT
