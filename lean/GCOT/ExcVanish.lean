import GCOT.Correl
import GCOT.FuncEq
import GCOT.Exclusion

/-!
# Vanishing of the excess (`thm:exc_vanishing`)

If `Θ_{Γ*} = 0` almost everywhere on the connected open set `B ⊂ {ρ > 0}`, and if `w` is not almost everywhere constant
on `B - B`, then there is almost surely at most one particle in `B`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q m : ℕ} {s : Stat}

/-! ### From the correlation identity to the functional equation -/

section func

variable {ν : Measure (X d)} [IsFiniteMeasure ν] {B : Set (X d)} {w : X d → ℝ≥0∞} {h₀ : X d → ℝ}

/-- The interaction of two weights. -/
noncomputable def EE (ν : Measure (X d)) (w φ φ' : X d → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ y, φ' y * ∫⁻ x, φ x * w (x - y) ∂ν ∂ν

lemma EE_eq_prod (hw : Measurable w) {φ φ' : X d → ℝ≥0∞} (hφ : Measurable φ) (hφ' : Measurable φ') :
    EE ν w φ φ' = ∫⁻ p, φ p.1 * φ' p.2 * w (p.1 - p.2) ∂(ν.prod ν) := by
  have hm : Measurable fun p : X d × X d => φ p.1 * φ' p.2 * w (p.1 - p.2) :=
    ((hφ.comp measurable_fst).mul (hφ'.comp measurable_snd)).mul (hw.comp (measurable_fst.sub measurable_snd))
  rw [lintegral_prod_symm' _ hm]
  unfold EE
  refine lintegral_congr fun y => ?_
  have hm2 : Measurable fun x => φ x * w (x - y) := hφ.mul (hw.comp (measurable_id.sub measurable_const))
  rw [← lintegral_const_mul _ hm2]
  exact lintegral_congr fun x => by ring

/-- The potential of the weight `φ`. -/
noncomputable def potA (ν : Measure (X d)) (w φ : X d → ℝ≥0∞) (x : X d) : ℝ≥0∞ := ∫⁻ y, φ y * w (x - y) ∂ν

lemma measurable_potA (hw : Measurable w) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) : Measurable (potA ν w φ) :=
  Measurable.lintegral_prod_right' (f := fun p : X d × X d => φ p.2 * w (p.1 - p.2))
    ((hφ.comp measurable_snd).mul (hw.comp (measurable_fst.sub measurable_snd)))

lemma EE_right (hw : Measurable w) {φ φ' : X d → ℝ≥0∞} (hφ : Measurable φ) (hφ' : Measurable φ') :
    EE ν w φ φ' = ∫⁻ x, φ x * potA ν w φ' x ∂ν := by
  have hm : Measurable fun p : X d × X d => φ p.1 * φ' p.2 * w (p.1 - p.2) :=
    ((hφ.comp measurable_fst).mul (hφ'.comp measurable_snd)).mul (hw.comp (measurable_fst.sub measurable_snd))
  rw [EE_eq_prod hw hφ hφ', lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hm2 : Measurable fun y => φ' y * w (x - y) := hφ'.mul (hw.comp (measurable_const.sub measurable_id))
  unfold potA
  rw [← lintegral_const_mul _ hm2]
  exact lintegral_congr fun y => by ring

lemma EE_left (hwe : ∀ x, w (-x) = w x) {φ φ' : X d → ℝ≥0∞} :
    EE ν w φ φ' = ∫⁻ y, φ' y * potA ν w φ y ∂ν := by
  unfold EE potA
  refine lintegral_congr fun y => ?_
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← hwe, neg_sub]

theorem func_eq (hB : IsOpen B) (hνB : ∀ᵐ x ∂ν, x ∈ B) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hb : BL h₀) (_hb0 : ∀ x, x ∉ B → h₀ x = 0) (_hm0 : ∫⁻ x, ENNReal.ofReal (h₀ x ^ 2) ∂ν = 1)
    (hfin : ∫⁻ p, w (p.1 - p.2) ∂(ν.prod ν) ≠ ∞)
    (hid : ∀ f f' : X d → ℝ, BL f → BL f' → (∀ x, x ∉ B → f x = 0) → (∀ x, x ∉ B → f' x = 0) →
      EE ν w (fun x => ENNReal.ofReal (f x ^ 2)) (fun x => ENNReal.ofReal (f' x ^ 2))
        + (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν) * (∫⁻ x, ENNReal.ofReal (f' x ^ 2) ∂ν)
          * EE ν w (fun x => ENNReal.ofReal (h₀ x ^ 2)) (fun x => ENNReal.ofReal (h₀ x ^ 2))
      = (∫⁻ x, ENNReal.ofReal (f' x ^ 2) ∂ν) * EE ν w (fun x => ENNReal.ofReal (f x ^ 2)) (fun x => ENNReal.ofReal (h₀ x ^ 2))
        + (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν) * EE ν w (fun x => ENNReal.ofReal (h₀ x ^ 2)) (fun x => ENNReal.ofReal (f' x ^ 2))) :
    ∃ (a : X d → ℝ≥0∞) (D : ℝ≥0∞), Measurable a ∧ D ≠ ∞ ∧ (∀ᵐ x ∂ν, a x ≠ ∞) ∧
      ∀ᵐ p ∂(ν.prod ν), w (p.1 - p.2) + D = a p.1 + a p.2 := by
  have hsq : ∀ {f : X d → ℝ}, BL f → Measurable fun x => ENNReal.ofReal (f x ^ 2) := fun hf =>
    (hf.continuous.measurable.pow_const 2).ennreal_ofReal
  set χ : X d → ℝ≥0∞ := fun x => ENNReal.ofReal (h₀ x ^ 2) with hχ
  have hχm : Measurable χ := hsq hb
  obtain ⟨M, hM⟩ := hb.2
  have hχM : ∀ x, χ x ≤ ENNReal.ofReal (M ^ 2) := fun x => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (h₀ x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
  set a := potA ν w χ with ha
  have ham : Measurable a := measurable_potA hw hχm
  have hwp : Measurable fun p : X d × X d => w (p.1 - p.2) := hw.comp (measurable_fst.sub measurable_snd)
  -- the finiteness
  have hIa : ∫⁻ x, a x ∂ν ≠ ∞ := by
    have h1 : ∫⁻ x, a x ∂ν = ∫⁻ p, χ p.2 * w (p.1 - p.2) ∂(ν.prod ν) :=
      (lintegral_prod _ ((hχm.comp measurable_snd).mul hwp).aemeasurable).symm
    rw [h1]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M ^ 2)) hfin) ?_
    rw [← lintegral_const_mul _ hwp]
    exact lintegral_mono fun p => mul_le_mul' (hχM _) le_rfl
  have hD : EE ν w χ χ ≠ ∞ := by
    rw [EE_right hw hχm hχm]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M ^ 2)) hIa) ?_
    rw [← lintegral_const_mul _ ham]
    exact lintegral_mono fun p => mul_le_mul' (hχM _) le_rfl
  set D := EE ν w χ χ with hDdef
  have hF1 : Measurable fun p : X d × X d => w (p.1 - p.2) + D := hwp.add_const D
  have hF2 : Measurable fun p : X d × X d => a p.1 + a p.2 := (ham.comp measurable_fst).add (ham.comp measurable_snd)
  have hI1 : ∫⁻ p, (w (p.1 - p.2) + D) ∂(ν.prod ν) ≠ ∞ := by
    rw [lintegral_add_right _ measurable_const, lintegral_const]
    exact ENNReal.add_ne_top.2 ⟨hfin, ENNReal.mul_ne_top hD (measure_ne_top _ _)⟩
  have hI2 : ∫⁻ p, (a p.1 + a p.2) ∂(ν.prod ν) ≠ ∞ := by
    have e1 : ∫⁻ p, a p.1 ∂(ν.prod ν) = (∫⁻ x, a x ∂ν) * ν univ := by
      have := lintegral_prod_mul (μ := ν) (ν := ν) ham.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
      simpa using this
    have e2 : ∫⁻ p, a p.2 ∂(ν.prod ν) = ν univ * ∫⁻ x, a x ∂ν := by
      have := lintegral_prod_mul (μ := ν) (ν := ν) (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable ham.aemeasurable
      simpa using this
    have ham1 : Measurable fun p : X d × X d => a p.1 := ham.comp measurable_fst
    rw [lintegral_add_left ham1, e1, e2]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hIa (measure_ne_top _ _), ENNReal.mul_ne_top (measure_ne_top _ _) hIa⟩
  have : IsFiniteMeasure ((ν.prod ν).withDensity fun p => w (p.1 - p.2) + D) := isFiniteMeasure_withDensity hI1
  have : IsFiniteMeasure ((ν.prod ν).withDensity fun p => a p.1 + a p.2) := isFiniteMeasure_withDensity hI2
  have hBB : ∀ᵐ p ∂(ν.prod ν), p.1 ∈ B ∧ p.2 ∈ B := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hνB, Measure.quasiMeasurePreserving_snd.ae hνB] with p h1 h2
    exact ⟨h1, h2⟩
  have hext := ext_of_test hB (μ₁ := (ν.prod ν).withDensity fun p => w (p.1 - p.2) + D)
    (μ₂ := (ν.prod ν).withDensity fun p => a p.1 + a p.2)
    ((withDensity_absolutelyContinuous _ _).ae_le hBB) ((withDensity_absolutelyContinuous _ _).ae_le hBB) (by
      intro f f' hf hf' hf0 hf'0
      have hfm := hsq hf
      have hfm' := hsq hf'
      have hFm : Measurable fun p : X d × X d => ENNReal.ofReal (f p.1 ^ 2) * ENNReal.ofReal (f' p.2 ^ 2) :=
        (hfm.comp measurable_fst).mul (hfm'.comp measurable_snd)
      rw [lintegral_withDensity_eq_lintegral_mul _ hF1 hFm, lintegral_withDensity_eq_lintegral_mul _ hF2 hFm]
      have e1 : ∫⁻ p, ((fun p : X d × X d => w (p.1 - p.2) + D) * fun p : X d × X d => ENNReal.ofReal (f p.1 ^ 2) * ENNReal.ofReal (f' p.2 ^ 2)) p ∂(ν.prod ν)
          = EE ν w (fun x => ENNReal.ofReal (f x ^ 2)) (fun x => ENNReal.ofReal (f' x ^ 2))
            + (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν) * (∫⁻ x, ENNReal.ofReal (f' x ^ 2) ∂ν) * D := by
        rw [EE_eq_prod hw hfm hfm', ← lintegral_prod_mul hfm.aemeasurable hfm'.aemeasurable, ← lintegral_mul_const _ hFm,
          ← lintegral_add_left (hFm.fun_mul hwp)]
        refine lintegral_congr fun p => ?_
        simp only [Pi.mul_apply]; ring
      have e2 : ∫⁻ p, ((fun p : X d × X d => a p.1 + a p.2) * fun p : X d × X d => ENNReal.ofReal (f p.1 ^ 2) * ENNReal.ofReal (f' p.2 ^ 2)) p ∂(ν.prod ν)
          = (∫⁻ x, ENNReal.ofReal (f' x ^ 2) ∂ν) * EE ν w (fun x => ENNReal.ofReal (f x ^ 2)) χ
            + (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν) * EE ν w χ (fun x => ENNReal.ofReal (f' x ^ 2)) := by
        have hA1 : Measurable fun x => ENNReal.ofReal (f x ^ 2) * a x := hfm.mul ham
        have hA2 : Measurable fun x => ENNReal.ofReal (f' x ^ 2) * a x := hfm'.mul ham
        have hA3 : Measurable fun p : X d × X d => ENNReal.ofReal (f p.1 ^ 2) * a p.1 * ENNReal.ofReal (f' p.2 ^ 2) :=
          (hA1.comp measurable_fst).fun_mul (hfm'.comp measurable_snd)
        rw [EE_right hw hfm hχm, EE_left hwe, mul_comm (∫⁻ x, ENNReal.ofReal (f' x ^ 2) ∂ν),
          ← lintegral_prod_mul hA1.aemeasurable hfm'.aemeasurable, ← lintegral_prod_mul hfm.aemeasurable hA2.aemeasurable,
          ← lintegral_add_left hA3]
        refine lintegral_congr fun p => ?_
        simp only [Pi.mul_apply]; ring
      rw [e1, e2]
      exact hid f f' hf hf' hf0 hf'0)
  refine ⟨a, D, ham, hD, (ae_lt_top ham hIa).mono fun x hx => hx.ne, ?_⟩
  exact (withDensity_eq_iff hF1.aemeasurable hF2.aemeasurable hI1).1 hext

end func

/-! ### The theorem -/

lemma massR_eq {r : X d → ℝ} (hr : Measurable r) {B : Set (X d)} (hB : MeasurableSet B) {φ : X d → ℝ≥0∞} (hφ : Measurable φ)
    (h0 : ∀ x, x ∉ B → φ x = 0) : massR r φ = ∫⁻ x, φ x ∂((volume.restrict B).withDensity fun x => ‖r x‖ₑ ^ 2) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (hr.eNorm.pow_const 2) hφ, ← lintegral_indicator hB]
  unfold massR
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]; exact mul_comm _ _
  · rw [indicator_of_notMem hx, h0 x hx, zero_mul]

lemma DR_eq_EE {r : X d → ℝ} (hr : Measurable r) {B : Set (X d)} (hB : MeasurableSet B) {w : X d → ℝ≥0∞} (hw : Measurable w)
    {φ φ' : X d → ℝ≥0∞} (hφ : Measurable φ) (h0 : ∀ x, x ∉ B → φ x = 0) (hφ' : Measurable φ') (h0' : ∀ x, x ∉ B → φ' x = 0) :
    DR r w φ φ' = EE ((volume.restrict B).withDensity fun x => ‖r x‖ₑ ^ 2) w φ φ' := by
  have e : ∀ y, massR r (fun x => φ x * w (x - y)) = ∫⁻ x, φ x * w (x - y) ∂((volume.restrict B).withDensity fun x => ‖r x‖ₑ ^ 2) :=
    fun y => massR_eq hr hB (hφ.mul (hw.comp (measurable_id.sub measurable_const))) fun x hx => by rw [h0 x hx, zero_mul]
  unfold DR EE
  simp only [e]
  have : SFinite ((volume.restrict B).withDensity fun x => ‖r x‖ₑ ^ 2) := inferInstance
  refine massR_eq hr hB (hφ'.mul ?_) fun x hx => by rw [h0' x hx, zero_mul]
  exact Measurable.lintegral_prod_right' (f := fun p : X d × X d => φ p.2 * w (p.2 - p.1))
    ((hφ.comp measurable_snd).mul (hw.comp (measurable_snd.sub measurable_fst)))

lemma DR_smul_left {r : X d → ℝ} {w φ φ' : X d → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞) :
    DR r w (fun x => c * φ x) φ' = c * DR r w φ φ' := by
  unfold DR massR
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun y => ?_
  simp only [mul_assoc]
  rw [lintegral_const_mul' _ _ hc]; ring

lemma DR_smul_right {r : X d → ℝ} {w φ φ' : X d → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞) :
    DR r w φ (fun x => c * φ' x) = c * DR r w φ φ' := by
  unfold DR massR
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun y => by ring

lemma massR_smul {r : X d → ℝ} {φ : X d → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞) : massR r (fun x => c * φ x) = c * massR r φ := by
  unfold massR
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun y => by ring

/-- A normalized test function. -/
lemma exists_normalized {r : X d → ℝ} (hr : Measurable r) {B : Set (X d)} (hB : IsOpen B) (hM : massR r (B.indicator 1) ≠ ∞)
    (hpos : massR r (B.indicator 1) ≠ 0) : ∃ h₀ : X d → ℝ, BL h₀ ∧ (∀ x, x ∉ B → h₀ x = 0) ∧
      massR r (fun x => ENNReal.ofReal (h₀ x ^ 2)) = 1 := by
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_bl_approx hB
  have hr2 : Measurable fun x => ‖r x‖ₑ ^ 2 := hr.eNorm.pow_const 2
  have hle : ∀ n, massR r (fun x => ENNReal.ofReal (f n x ^ 2)) ≤ massR r (B.indicator 1) := by
    intro n
    unfold massR
    refine lintegral_mono fun x => mul_le_mul' ?_ le_rfl
    show ENNReal.ofReal (f n x ^ 2) ≤ B.indicator 1 x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (f3 n x).1 (f3 n x).2)
    · rw [f2 n x hx]; simp
  have hex : ∃ n, massR r (fun x => ENNReal.ofReal (f n x ^ 2)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hpos ?_
    have h1 : ∀ᵐ x, ∀ n, ENNReal.ofReal (f n x ^ 2) * ‖r x‖ₑ ^ 2 = 0 := by
      refine ae_all_iff.2 fun n => ?_
      have hm : Measurable fun x => ENNReal.ofReal (f n x ^ 2) * ‖r x‖ₑ ^ 2 :=
        (((f1 n).continuous.measurable.pow_const 2).ennreal_ofReal).mul hr2
      exact (lintegral_eq_zero_iff hm).1 (hcon n)
    unfold massR
    rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
    filter_upwards [h1] with x hx
    by_cases hxB : x ∈ B
    · obtain ⟨n, hn⟩ := ((f4 x hxB).eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
      have h2 := hx n
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rw [ENNReal.ofReal_eq_zero] at h3
        exact absurd h3 (not_le.2 (pow_pos hn 2))
      · rw [h3, mul_zero]
    · rw [indicator_of_notMem hxB, zero_mul]
  obtain ⟨n, hn⟩ := hex
  set M := massR r (fun x => ENNReal.ofReal (f n x ^ 2)) with hMn
  have hMt : M ≠ ∞ := ne_top_of_le_ne_top hM (hle n)
  have hMp : 0 < M.toReal := ENNReal.toReal_pos hn hMt
  refine ⟨fun x => √(M.toReal⁻¹) * f n x, (f1 n).const_mul _, fun x hx => by simp only [f2 n x hx, mul_zero], ?_⟩
  have e : ∀ x, ENNReal.ofReal ((√(M.toReal⁻¹) * f n x) ^ 2) = ENNReal.ofReal (M.toReal⁻¹) * ENNReal.ofReal (f n x ^ 2) := by
    intro x
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hMp.le), ENNReal.ofReal_mul (inv_nonneg.2 hMp.le)]
  simp only [e]
  rw [massR_smul ENNReal.ofReal_ne_top, ← hMn]
  nth_rewrite 2 [← ENNReal.ofReal_toReal hMt]
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hMp.le), inv_mul_cancel₀ hMp.ne', ENNReal.ofReal_one]

section thm

variable {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞} {B : Set (X d)}

lemma GC.IsMinimizer.DR_indicator_ne_top (h : Γ.IsMinimizer ħ w) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {r : X d → ℝ}
    (hr : Measurable r) (hB : MeasurableSet B) (hP : ∀ i, PS (Γ (m + 1)).μ i r B (Γ (m + 1)).ψ)
    (hM : massR r (B.indicator 1) ≠ ∞) (hZ : pairsIn (Γ (m + 1)) B ≠ 0) : DR r w (B.indicator 1) (B.indicator 1) ≠ ∞ := by
  set C := Γ (m + 1) with hC
  intro ht
  have hcf : C.ex (costF w) ≠ ∞ := by
    show C.cost w ≠ ∞
    refine ne_top_of_le_ne_top (h.comp_energy_ne_top (m + 1)) ?_
    unfold Comp.energy; exact le_add_self
  obtain ⟨p, -, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ
  have hBm : Measurable (B.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hB
  have hB0 : ∀ x, x ∉ B → B.indicator (1 : X d → ℝ≥0∞) x = 0 := fun x hx => indicator_of_notMem hx _
  have h1 := PS.pair_formula hr C.meas (Ne.symm p.2) (hP p.1.1) (hP p.1.2) hB hw hBm hB0 hBm hB0
  have h2 : massR r (fun y => B.indicator (1 : X d → ℝ≥0∞) y * massR r fun x => B.indicator (1 : X d → ℝ≥0∞) x * w (x - y)) = ∞ := ht
  have h1' := h1.trans (congrArg₂ (· * ·) h2 (rfl : _ = C.ex fun z => B.indicator (1 : X d → ℝ≥0∞) (z p.1.1).1
    * B.indicator (1 : X d → ℝ≥0∞) (z p.1.2).1))
  rw [ENNReal.top_mul hp0] at h1'
  refine ENNReal.mul_ne_top hM (ENNReal.mul_ne_top hM ?_) h1'
  refine ne_top_of_le_ne_top hcf ?_
  unfold Comp.ex expect
  refine lintegral_mono fun z => ?_
  have h3 : ∀ x, B.indicator (1 : X d → ℝ≥0∞) x ≤ 1 := fun x => indicator_le_self' (fun _ _ => zero_le) x
  have h4 : w ((z.2 p.1.1).1 - (z.2 p.1.2).1) ≤ costF w z.2 := by
    rw [costF_split hwe p.2]; exact le_self_add
  calc _ ≤ 1 * 1 * costF w z.2 * ‖C.ψ z‖ₑ ^ 2 :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (h3 _) (h3 _)) h4) le_rfl
    _ = _ := by rw [one_mul, one_mul]

/-- The main step: the pairs of particles in `B`. -/
theorem GC.IsMinimizer.pairsIn_eq_zero (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {r : X d → ℝ} (hr : Measurable r) (hB : IsOpen B) (hP : ∀ i, PS (Γ (m + 1)).μ i r B (Γ (m + 1)).ψ)
    (hM : massR r (B.indicator 1) ≠ ∞) (hrp : ∀ᵐ x, x ∈ B → 0 < r x)
    (hwB : ¬ ∃ C : ℝ≥0∞, ∀ᵐ z, z ∈ B - B → w z = C) : pairsIn (Γ (m + 1)) B = 0 := by
  by_contra hZ
  have hne : B.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    subst hcon
    exact hwB ⟨0, Eventually.of_forall fun z hz => by simp at hz⟩
  have hBm := hB.measurableSet
  set ν : Measure (X d) := (volume.restrict B).withDensity fun x => ‖r x‖ₑ ^ 2 with hν
  have hr2 : Measurable fun x => ‖r x‖ₑ ^ 2 := hr.eNorm.pow_const 2
  have hBi : Measurable (B.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hBm
  have hB0 : ∀ x, x ∉ B → B.indicator (1 : X d → ℝ≥0∞) x = 0 := fun x hx => indicator_of_notMem hx _
  have hνu : ν univ = massR r (B.indicator 1) := by
    rw [massR_eq hr hBm hBi hB0, lintegral_indicator_one hBm, hν, withDensity_apply _ MeasurableSet.univ,
      withDensity_apply _ hBm, Measure.restrict_univ, Measure.restrict_restrict hBm, inter_self]
  have : IsFiniteMeasure ν := ⟨by rw [hνu]; exact hM.lt_top⟩
  have hac : volume.restrict B ≪ ν := by
    refine withDensity_absolutelyContinuous' hr2.aemeasurable ?_
    rw [ae_restrict_iff' hBm]
    filter_upwards [hrp] with x hx hxB
    exact pow_ne_zero 2 (by simpa using (hx hxB).ne')
  have hνB : ∀ᵐ x ∂ν, x ∈ B := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hBm)
  have hpos : massR r (B.indicator 1) ≠ 0 := by
    rw [← hνu]
    intro h0
    have h1 := hac h0
    rw [Measure.restrict_apply_univ] at h1
    exact (hB.measure_pos volume hne).ne' h1
  obtain ⟨h₀, b1, b2, b3⟩ := exists_normalized hr hB hM hpos
  have hsq : ∀ {f : X d → ℝ}, BL f → Measurable fun x => ENNReal.ofReal (f x ^ 2) := fun hf =>
    (hf.continuous.measurable.pow_const 2).ennreal_ofReal
  have hz : ∀ {f : X d → ℝ}, (∀ x, x ∉ B → f x = 0) → ∀ x, x ∉ B → ENNReal.ofReal (f x ^ 2) = 0 := fun hf x hx => by
    rw [hf x hx]; simp
  have hmassfin : ∀ {f : X d → ℝ}, BL f → (∀ x, x ∉ B → f x = 0) → massR r (fun x => ENNReal.ofReal (f x ^ 2)) ≠ ∞ := by
    intro f hf hf0
    obtain ⟨M, hM'⟩ := hf.2
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M ^ 2)) hM) ?_
    rw [← massR_smul ENNReal.ofReal_ne_top]
    unfold massR
    refine lintegral_mono fun x => mul_le_mul' ?_ le_rfl
    show ENNReal.ofReal (f x ^ 2) ≤ ENNReal.ofReal (M ^ 2) * B.indicator 1 x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs (f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM' _) 2
    · rw [hf0 x hx]; simp
  -- the functional equation
  have hfin : ∫⁻ p, w (p.1 - p.2) ∂(ν.prod ν) ≠ ∞ := by
    have h1 := h.DR_indicator_ne_top hw hwe hr hBm hP hM hZ
    rw [DR_eq_EE hr hBm hw hBi hB0 hBi hB0, EE_eq_prod hw hBi hBi] at h1
    rw [lintegral_congr_ae (g := fun p : X d × X d => B.indicator 1 p.1 * B.indicator 1 p.2 * w (p.1 - p.2))]
    · exact h1
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hνB, Measure.quasiMeasurePreserving_snd.ae hνB] with p h1 h2
      rw [indicator_of_mem h1, indicator_of_mem h2]; simp
  obtain ⟨a, D, ha, hD, hafin, hfe⟩ := func_eq hB hνB hw hwe b1 b2 (by rw [← massR_eq hr hBm (hsq b1) (hz b2)]; exact b3) hfin (by
    intro f f' hf hf' hf0 hf'0
    rw [← massR_eq hr hBm (hsq hf) (hz hf0), ← massR_eq hr hBm (hsq hf') (hz hf'0),
      ← DR_eq_EE hr hBm hw (hsq hf) (hz hf0) (hsq hf') (hz hf'0), ← DR_eq_EE hr hBm hw (hsq b1) (hz b2) (hsq b1) (hz b2),
      ← DR_eq_EE hr hBm hw (hsq hf) (hz hf0) (hsq b1) (hz b2), ← DR_eq_EE hr hBm hw (hsq b1) (hz b2) (hsq hf') (hz hf'0)]
    set M := massR r (fun x => ENNReal.ofReal (f x ^ 2)) with hMf
    set M' := massR r (fun x => ENNReal.ofReal (f' x ^ 2)) with hMf'
    have hMt : M ≠ ∞ := hmassfin hf hf0
    have hMt' : M' ≠ ∞ := hmassfin hf' hf'0
    have e : ∀ {N : ℝ≥0∞}, N ≠ ∞ → ∀ x, ENNReal.ofReal ((√N.toReal * h₀ x) ^ 2) = N * ENNReal.ofReal (h₀ x ^ 2) := by
      intro N hN x
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hN]
    have tf : ∀ {f : X d → ℝ}, BL f → (∀ x, x ∉ B → f x = 0) → ∀ {N : ℝ≥0∞}, N ≠ ∞ →
        massR r (fun x => ENNReal.ofReal (f x ^ 2)) = N →
        TestFam r B fun b : Bool => if b then f else fun x => √N.toReal * h₀ x := by
      intro f hf hf0 N hN hfN
      have hm : massR r (fun x => ENNReal.ofReal ((√N.toReal * h₀ x) ^ 2)) = N := by
        simp only [e hN]; rw [massR_smul hN, b3, mul_one]
      refine ⟨fun b => ?_, fun b => ?_, ?_⟩
      · cases b
        · simpa using b1.const_mul _
        · simpa using hf
      · cases b
        · intro x hx; simp [b2 x hx]
        · simpa using hf0
      · have h1 : ∀ b : Bool, massR r (fun x => ENNReal.ofReal ((if b then f else fun x => √N.toReal * h₀ x) x ^ 2)) = N := by
          intro b; cases b
          · simpa using hm
          · simpa using hfN
        intro b b'; rw [h1, h1]
    have hid := (h.correlation_identity hħ hw hwe hr hBm hP (tf hf hf0 hMt rfl) (tf hf' hf'0 hMt' rfl) hM hZ).1
    simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, e hMt, e hMt'] at hid
    rw [DR_smul_left hMt, DR_smul_right hMt', DR_smul_right hMt', DR_smul_left hMt] at hid
    rw [mul_assoc]; exact hid)
  -- transfer to the Lebesgue measure
  have hac2 : (volume.restrict B).prod (volume.restrict B) ≪ ν.prod ν := hac.prod hac
  have hae : ∀ {P : X d × X d → Prop}, (∀ᵐ p ∂(ν.prod ν), P p) →
      ∀ᵐ p ∂((volume : Measure (X d)).prod volume), p.1 ∈ B → p.2 ∈ B → P p := by
    intro P hPp
    have h1 := hac2.ae_le hPp
    rw [Measure.prod_restrict] at h1
    have h2 := (ae_restrict_iff' (hBm.prod hBm)).1 h1
    filter_upwards [h2] with p hp h3 h4 using hp ⟨h3, h4⟩
  have h1 : ∀ᵐ p ∂(ν.prod ν), w (p.1 - p.2) ≠ ∞ ∧
      (w (p.1 - p.2)).toReal = ((a p.1).toReal - D.toReal / 2) + ((a p.2).toReal - D.toReal / 2) := by
    filter_upwards [hfe, Measure.quasiMeasurePreserving_fst.ae hafin, Measure.quasiMeasurePreserving_snd.ae hafin] with p hp h1 h2
    have h3 : w (p.1 - p.2) ≠ ∞ := by
      intro h4; rw [h4, top_add] at hp
      exact ENNReal.add_ne_top.2 ⟨h1, h2⟩ hp.symm
    refine ⟨h3, ?_⟩
    have h4 := congrArg ENNReal.toReal hp
    rw [ENNReal.toReal_add h3 hD, ENNReal.toReal_add h1 h2] at h4
    linarith
  obtain ⟨c, hc⟩ := ae_const_of_add hB hne (W := fun z => (w z).toReal) (u := fun x => (a x).toReal - D.toReal / 2)
    (ha.ennreal_toReal.sub_const _) (by filter_upwards [hae h1] with p hp h2 h3 using (hp h2 h3).2)
  have hc' := ae_diff_of_ae_prod hB (P := fun z => w z ≠ ∞) (by filter_upwards [hae h1] with p hp h2 h3 using (hp h2 h3).1)
  refine hwB ⟨ENNReal.ofReal c, ?_⟩
  filter_upwards [hc, hc'] with z h2 h3 h4
  rw [← h2 h4, ENNReal.ofReal_toReal (h3 h4)]

/-- If there are no pairs of particles in `B`, then `n_B ≤ 1` almost surely. -/
lemma Comp.numIn_le_one (C : Comp d q s (m + 1)) (hB : MeasurableSet B) (h : pairsIn C B = 0) :
    ∀ᵐ z ∂C.law, numIn B z ≤ 1 := by
  have hBm : Measurable (B.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hB
  have hp : ∀ l, Measurable fun z : Fin (m + 1) → Pt d q => B.indicator (1 : X d → ℝ≥0∞) (z l).1 := fun l =>
    hBm.comp (measurable_fst.comp (measurable_pi_apply l))
  have h1 : ∀ᵐ z ∂C.law, ∀ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2},
      B.indicator (1 : X d → ℝ≥0∞) (z p.1.1).1 * B.indicator (1 : X d → ℝ≥0∞) (z p.1.2).1 = 0 := by
    refine ae_all_iff.2 fun p => ?_
    have hm : Measurable fun z : Fin (m + 1) → Pt d q => B.indicator (1 : X d → ℝ≥0∞) (z p.1.1).1
        * B.indicator (1 : X d → ℝ≥0∞) (z p.1.2).1 := (hp _).fun_mul (hp _)
    have h2 : C.ex (fun z => B.indicator (1 : X d → ℝ≥0∞) (z p.1.1).1 * B.indicator (1 : X d → ℝ≥0∞) (z p.1.2).1) = 0 :=
      (Finset.sum_eq_zero_iff.1 h) p (Finset.mem_univ p)
    rw [← C.lintegral_law hm] at h2
    exact (lintegral_eq_zero_iff hm).1 h2
  filter_upwards [h1] with z hz
  classical
  by_contra hcon
  push Not at hcon
  unfold numIn at hcon
  obtain ⟨i, hi, k, hk, hik⟩ := Finset.one_lt_card.1 hcon
  have h3 := hz ⟨(i, k), hik⟩
  simp only at h3
  rw [indicator_of_mem (by simpa using hi), indicator_of_mem (by simpa using hk)] at h3
  simp at h3

/-- If `n_B ≤ 1` almost surely then `ρ(B) ≤ 1`. -/
lemma GC.dens_le_one (htot : Γ.tot = 1) (hB : MeasurableSet B) (h : ∀ n, ∀ᵐ z ∂(Γ n).law, numIn B z ≤ 1) : Γ.dens B ≤ 1 := by
  rw [← Γ.exN_id hB, ← one_mul Γ.tot |>.trans htot |> fun e : 1 * Γ.tot = 1 => e, ← Γ.exN_const B 1]
  unfold GC.exN
  refine tsum_le_tsum fun n => ?_
  have hm : Measurable fun z : Fin n → Pt d q => ((numIn B z : ℕ) : ℝ≥0∞) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_numIn hB)
  rw [← (Γ n).lintegral_law hm, ← (Γ n).lintegral_law measurable_const]
  refine lintegral_mono_ae ?_
  filter_upwards [h n] with z hz
  exact_mod_cast hz

/-- The function `√ρ` is locally bounded from below on an open set where `ρ` is continuous and positive. -/
lemma GC.sqrtD_lower (hd : Γ.dens univ ≠ ∞) (hB : IsOpen B) {ρ : X d → ℝ} (hρ : ContinuousOn ρ B) (hρ0 : ∀ x ∈ B, 0 < ρ x)
    (hdens : Γ.dens.restrict B = (volume.restrict B).withDensity fun x => ENNReal.ofReal (ρ x)) :
    ∀ x ∈ B, ∃ r > 0, ∃ δ > 0, ∀ᵐ y, y ∈ Metric.ball x r → δ < Γ.sqrtD y := by
  have hBm := hB.measurableSet
  -- the identity `√ρ² = ρ`
  have h1 : ∀ᵐ x, x ∈ B → Γ.sqrtD x ^ 2 = ρ x := by
    have hm2 : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (volume.restrict B) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hρ.aemeasurable hBm)
    have hm1 : Measurable fun x => ENNReal.ofReal (Γ.sqrtD x ^ 2) := (Γ.measurable_sqrtD.pow_const 2).ennreal_ofReal
    have h2 : (volume.restrict B).withDensity (fun x => ENNReal.ofReal (Γ.sqrtD x ^ 2))
        = (volume.restrict B).withDensity fun x => ENNReal.ofReal (ρ x) := by
      rw [← hdens, Γ.dens_eq hd, restrict_withDensity hBm]
    have h3 := (withDensity_eq_iff_of_sigmaFinite hm1.aemeasurable hm2).1 h2
    filter_upwards [(ae_restrict_iff' hBm).1 h3] with x hx hxB
    have h4 := hx hxB
    rw [ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (hρ0 x hxB).le] at h4
    exact h4
  intro x hx
  have hc : ContinuousAt ρ x := hρ.continuousAt (hB.mem_nhds hx)
  have h2 : ∀ᶠ y in 𝓝 x, ρ x / 2 < ρ y ∧ y ∈ B :=
    (hc.eventually (lt_mem_nhds (half_lt_self (hρ0 x hx)))).and (hB.mem_nhds hx)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨r, hr, √(ρ x / 2), Real.sqrt_pos.2 (half_pos (hρ0 x hx)), ?_⟩
  filter_upwards [h1] with y hy hyr
  obtain ⟨h3, h4⟩ := hball y hyr
  rw [Real.sqrt_lt' (lt_of_le_of_ne (Γ.sqrtD_nonneg y) fun h0 => ?_), hy h4]
  · exact h3
  · have h5 := hy h4
    rw [← h0] at h5
    have := hρ0 y h4
    rw [← h5] at this
    simp at this

/-- **Vanishing of the excess** (`thm:exc_vanishing`), for bosons and fermions. Let `B ⊂ {ρ > 0}` be open and connected,
`ρ` be continuous on `B`, and assume that `w` is not almost everywhere equal to a constant on `B - B`. If `Θ_{Γ*} = 0`
almost everywhere on `B`, then there is almost surely at most one particle in `B`, and `ρ(B) ≤ 1`. -/
theorem GC.IsMinimizer.exc_vanishing (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hB : IsOpen B) (hBc : IsPreconnected B) {ρ : X d → ℝ} (hρ : ContinuousOn ρ B) (hρ0 : ∀ x ∈ B, 0 < ρ x)
    (hdens : Γ.dens.restrict B = (volume.restrict B).withDensity fun x => ENNReal.ofReal (ρ x))
    (hwB : ¬ ∃ C : ℝ≥0∞, ∀ᵐ z, z ∈ B - B → w z = C) (hθ : ∀ᵐ x, x ∈ B → Γ.theta x = 0) :
    (∀ n, ∀ᵐ z ∂(Γ n).law, numIn B z ≤ 1) ∧ Γ.dens B ≤ 1 := by
  have hk := h.kinetic_ne_top hħ
  have hd := h.dens_fin
  have hBm := hB.measurableSet
  have hlow := GC.sqrtD_lower hd hB hρ hρ0 hdens
  have hrp : ∀ᵐ x, x ∈ B → 0 < Γ.sqrtD x := by
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun x hx => ?_
    have hxO : x ∈ B := by by_contra h2; exact hx fun h3 => absurd h3 h2
    obtain ⟨r, hr, δ, hδ, h1⟩ := hlow x hxO
    refine ⟨Metric.ball x r ∩ {y | ¬ (y ∈ B → 0 < Γ.sqrtD y)}, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr))
      self_mem_nhdsWithin, ?_⟩
    refine measure_mono_null ?_ (ae_iff.1 h1)
    rintro y ⟨hy1, hy2⟩ hy3
    exact hy2 fun _ => hδ.trans (hy3 hy1)
  have hM : massR Γ.sqrtD (B.indicator 1) ≠ ∞ := by
    refine ne_top_of_le_ne_top (Γ.sqrtDens hk hd).sq ?_
    unfold massR
    refine lintegral_mono fun x => ?_
    exact mul_le_of_le_one_left zero_le (indicator_le_self' (fun _ _ => zero_le) x)
  have h1 : ∀ n, ∀ᵐ z ∂(Γ n).law, numIn B z ≤ 1 := by
    intro n
    cases n with
    | zero =>
      refine Eventually.of_forall fun z => ?_
      unfold numIn; simp
    | succ m =>
      refine (Γ (m + 1)).numIn_le_one hBm ?_
      exact h.pairsIn_eq_zero hħ hw hwe Γ.measurable_sqrtD hB (fun i => Γ.prod_structure hk hd hB hBc hlow hθ m i) hM hrp hwB
  exact ⟨h1, GC.dens_le_one h.tot_eq hBm h1⟩

end thm

end GCOT
