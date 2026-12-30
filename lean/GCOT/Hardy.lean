import GCOT.Finite

/-!
# A Hardy-type inequality

`hardy`: `∫ |u(x)|² / |x - y| dx ≤ 4 d ‖u‖ ‖∇u‖` in dimensions `d ≥ 2` (the inequality `eq:Hardy`
of the paper, with a worse constant, proved here with difference quotients). It implies that the
Coulomb potential of a density `ρ` with `√ρ ∈ H¹` is bounded.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d : ℕ}

/-- The Coulomb potential `1/|x|` (equal to `+∞` at the origin). -/
noncomputable def coul (x : X d) : ℝ≥0∞ := ‖x‖ₑ⁻¹

lemma measurable_coul : Measurable (coul (d := d)) := measurable_eNorm.inv

lemma coul_neg (x : X d) : coul (-x) = coul x := by unfold coul; rw [eNorm_neg]

lemma inner_coord (x : X d) (i : Fin d) : inner ℝ x (coord i) = x i := by
  simp [coord, EuclideanSpace.inner_single_right]

lemma norm_coord (i : Fin d) : ‖(coord i : X d)‖ = 1 := by simp [coord]

lemma norm_sq_add_coord (x : X d) (i : Fin d) (h : ℝ) :
    ‖x + h • coord i‖ ^ 2 = ‖x‖ ^ 2 + h ^ 2 + 2 * h * x i := by
  rw [norm_add_sq_real, inner_smul_right, inner_coord, norm_smul, norm_coord]
  rw [Real.norm_eq_abs, mul_one, sq_abs]; ring

/-- The second difference of `|x|` in a coordinate direction. -/
noncomputable def secDiff (h : ℝ) (i : Fin d) (x : X d) : ℝ :=
  ‖x + h • coord i‖ + ‖x + (-h) • coord i‖ - 2 * ‖x‖

lemma secDiff_nonneg (h : ℝ) (i : Fin d) (x : X d) : 0 ≤ secDiff h i x := by
  unfold secDiff
  have h1 := norm_add_le (x + h • coord i) (x + (-h) • coord i)
  have h2 : x + h • coord i + (x + (-h) • coord i) = (2 : ℝ) • x := by
    rw [neg_smul, two_smul]; abel
  rw [h2, norm_smul] at h1
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  linarith

lemma exists_coord_small (hd : 2 ≤ d) (x : X d) : ∃ i : Fin d, 2 * x i ^ 2 ≤ ‖x‖ ^ 2 := by
  by_contra hc
  push Not at hc
  have h1 : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  have h2 : x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 ≤ ∑ i, x i ^ 2 := by
    rw [← Finset.sum_pair h01 (f := fun i => x i ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _
  have h3 := hc ⟨0, by omega⟩
  have h4 := hc ⟨1, by omega⟩
  linarith

lemma le_secDiff (hd : 2 ≤ d) {h : ℝ} (hh : 0 < h) (x : X d) :
    ∃ i, h ^ 2 / (2 * ‖x‖ + h) ≤ secDiff h i x := by
  obtain ⟨i, hi⟩ := exists_coord_small hd x
  refine ⟨i, ?_⟩
  have e1 := norm_sq_add_coord x i h
  have e2 := norm_sq_add_coord x i (-h)
  have u1 : ‖x + h • coord i‖ ≤ ‖x‖ + h := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_coord, Real.norm_eq_abs, abs_of_pos hh, mul_one]
  have u2 : ‖x + (-h) • coord i‖ ≤ ‖x‖ + h := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_coord, Real.norm_eq_abs, abs_neg, abs_of_pos hh, mul_one]
  unfold secDiff
  set a := ‖x + h • coord i‖
  set b := ‖x + (-h) • coord i‖
  set r := ‖x‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hr : 0 ≤ r := norm_nonneg _
  have hab : r ^ 2 ≤ a * b := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, e1, e2]
    nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.2 hi), sq_nonneg (h ^ 2)]
  have hs : 4 * r ^ 2 + 2 * h ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  have hS : 2 * r ≤ a + b := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    nlinarith [sq_nonneg h]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hS) (by linarith : 0 ≤ 2 * r + 2 * h - (a + b))]

/-- Summation by parts. -/
lemma sum_by_parts {f E : X d → ℝ} (hfi : Integrable f) (hEm : Measurable E) {h : ℝ}
    (hEb : ∀ x, ‖E x‖ ≤ h) (e : X d) :
    Integrable (fun x => f x * (E x - E (x - e))) ∧
    ENNReal.ofReal (∫ x, f x * (E x - E (x - e)))
      ≤ ENNReal.ofReal h * ∫⁻ x, ‖f x - f (x + e)‖ₑ := by
  have hmp : MeasurePreserving (fun x : X d => x + e) volume volume :=
    measurePreserving_add_right volume _
  have hfi' : Integrable fun x => f (x + e) := hmp.integrable_comp_of_integrable hfi
  have i1 : Integrable fun x => f x * E x :=
    hfi.mul_bdd hEm.aestronglyMeasurable (Eventually.of_forall hEb)
  have hEm' : Measurable fun x => E (x - e) := hEm.comp (measurable_id.sub_const e)
  have i2 : Integrable fun x => f x * E (x - e) :=
    hfi.mul_bdd hEm'.aestronglyMeasurable (Eventually.of_forall fun x => hEb _)
  have i3 : Integrable fun x => f (x + e) * E x :=
    hfi'.mul_bdd hEm.aestronglyMeasurable (Eventually.of_forall hEb)
  have e1 : ∫ x, f x * E (x - e) = ∫ x, f (x + e) * E x := by
    have := integral_add_right_eq_self (μ := (volume : Measure (X d)))
      (fun x => f x * E (x - e)) e
    rw [← this]
    simp only [add_sub_cancel_right]
  have e2 : ∫ x, f x * (E x - E (x - e)) = ∫ x, (f x - f (x + e)) * E x := by
    simp_rw [mul_sub, sub_mul]
    rw [integral_sub i1 i2, e1, integral_sub i1 i3]
  refine ⟨by simp_rw [mul_sub]; exact i1.sub i2, ?_⟩
  rw [e2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ‖∫ x, (f x - f (x + e)) * E x‖ₑ := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ x, ‖(f x - f (x + e)) * E x‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := by
        refine lintegral_mono fun x => ?_
        rw [eNorm_mul, mul_comm]
        gcongr
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hEb x)

lemma lintegral_secDiff_aux {u : X d → ℝ} (hu : Measurable u)
    (hfin : ∫⁻ x, ‖u x‖ₑ ^ 2 ≠ ∞) (y : X d) (i : Fin d) {h : ℝ} (hh : 0 < h) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (secDiff h i (x - y))
      ≤ ENNReal.ofReal h * ∫⁻ x, ‖u x ^ 2 - u (x + h • coord i) ^ 2‖ₑ := by
  have hfe : ∀ x, ‖u x ^ 2‖ₑ = ‖u x‖ₑ ^ 2 := fun x => eNorm_pow _ _
  have hfi : Integrable fun x => u x ^ 2 := ⟨(hu.pow_const 2).aestronglyMeasurable, by
    unfold HasFiniteIntegral; simp_rw [hfe]; exact hfin.lt_top⟩
  have hEm : Measurable fun x : X d => ‖x - y + h • coord i‖ - ‖x - y‖ :=
    ((measurable_id.sub_const y).add_const _).norm.sub (measurable_id.sub_const y).norm
  have hEb : ∀ x : X d, ‖‖x - y + h • coord i‖ - ‖x - y‖‖ ≤ h := by
    intro x
    have h1 := abs_norm_sub_norm_le (x - y + h • coord i) (x - y)
    rw [add_sub_cancel_left, norm_smul, norm_coord, Real.norm_eq_abs, abs_of_pos hh,
      mul_one] at h1
    exact h1
  obtain ⟨i1, i2⟩ := sum_by_parts hfi hEm hEb (h • coord i)
  have hsd : ∀ x : X d, ‖x - y + h • coord i‖ - ‖x - y‖
      - (‖x - h • coord i - y + h • coord i‖ - ‖x - h • coord i - y‖)
      = secDiff h i (x - y) := by
    intro x
    unfold secDiff
    have h1 : x - y + -h • coord i = x - h • coord i - y := by rw [neg_smul]; abel
    have h2 : x - h • coord i - y + h • coord i = x - y := by abel
    rw [h1, h2]; ring
  simp_rw [hsd] at i1 i2
  refine le_trans (le_of_eq ?_) i2
  rw [ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun x =>
    mul_nonneg (sq_nonneg _) (secDiff_nonneg _ _ _))]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]

/-- The Cauchy-Schwarz inequality. -/
lemma lintegral_sq_sub_le {u : X d → ℝ} (hu : Measurable u) (i : Fin d) (h : ℝ) :
    ∫⁻ x, ‖u x ^ 2 - u (x + h • coord i) ^ 2‖ₑ
      ≤ (transFlow (coord i)).incr u h ^ (1 / 2 : ℝ)
        * (4 * ∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have h8 : (transFlow (coord i)).incr u h = ∫⁻ x, ‖u (x + h • coord i) - u x‖ₑ ^ 2 := rfl
  rw [h8]
  generalize h • (coord i : X d) = e
  have hmp : MeasurePreserving (fun x : X d => x + e) volume volume :=
    measurePreserving_add_right volume _
  have hm1 : Measurable fun x => ‖u (x + e) - u x‖ₑ := by fun_prop
  have hm2 : Measurable fun x => ‖u (x + e) + u x‖ₑ := by fun_prop
  have h5 : ∀ x, ‖u x ^ 2 - u (x + e) ^ 2‖ₑ = ‖u (x + e) - u x‖ₑ * ‖u (x + e) + u x‖ₑ := by
    intro x
    rw [← eNorm_mul, ← eNorm_neg]; congr 1; ring
  simp_rw [h5]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hm1.aemeasurable hm2.aemeasurable).trans ?_
  simp_rw [ENNReal.rpow_two]
  have h6 : ∫⁻ x, ‖u (x + e) + u x‖ₑ ^ 2 ≤ 4 * ∫⁻ x, ‖u x‖ₑ ^ 2 := by
    have hm3 : Measurable fun x => ‖u x‖ₑ ^ 2 := hu.eNorm.pow_const 2
    have h7 : ∫⁻ x, ‖u (x + e)‖ₑ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 := hmp.lintegral_comp hm3
    calc _ ≤ ∫⁻ x, 2 * (‖u (x + e)‖ₑ ^ 2 + ‖u x‖ₑ ^ 2) :=
          lintegral_mono fun x => Flow.enorm_add_sq_le _ _
      _ = _ := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ hm3, h7]
          rw [← two_mul, ← mul_assoc]; norm_num
  gcongr

lemma lintegral_secDiff_le {u : X d → ℝ} (hu : Measurable u)
    (hfin : ∫⁻ x, ‖u x‖ₑ ^ 2 ≠ ∞) (y : X d) (i : Fin d) {h : ℝ} (hh : 0 < h) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (secDiff h i (x - y))
      ≤ ENNReal.ofReal h * ((transFlow (coord i)).incr u h ^ (1 / 2 : ℝ)
        * (4 * ∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) :=
  (lintegral_secDiff_aux hu hfin y i hh).trans
    (mul_le_mul_right (lintegral_sq_sub_le hu i h) _)

/-- **Hardy-type inequality** (`eq:Hardy`, with the constant `4d` instead of `2/(d-1)`). -/
theorem hardy (hd : 2 ≤ d) {u : X d → ℝ} (hu : Measurable u)
    (hfin : ∫⁻ x, ‖u x‖ₑ ^ 2 ≠ ∞) (y : X d) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 * coul (x - y)
      ≤ 4 * d * ((∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * gradE u ^ (1 / 2 : ℝ)) := by
  set I := ∫⁻ x, ‖u x‖ₑ ^ 2 with hI
  have hm3 : Measurable fun x => ‖u x‖ₑ ^ 2 := hu.eNorm.pow_const 2
  -- the estimate at a fixed step
  have key : ∀ k : ℕ, ∫⁻ x, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (1 / (2 * ‖x - y‖ + step k))
      ≤ 2 * d * (I ^ (1 / 2 : ℝ) * gradE u ^ (1 / 2 : ℝ)) := by
    intro k
    have hk := step_pos k
    have h1 : ∀ i, ∫⁻ x, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (secDiff (step k) i (x - y))
        ≤ ENNReal.ofReal (step k ^ 2) * (2 * (I ^ (1 / 2 : ℝ) * gradE u ^ (1 / 2 : ℝ))) := by
      intro i
      refine (lintegral_secDiff_le hu hfin y i hk).trans ?_
      have h2 : (transFlow (coord i)).incr u (step k) ≤ ENNReal.ofReal (step k ^ 2) * gradE u := by
        have h3 : (transFlow (coord i)).quot u k ≤ gradE u :=
          ((transFlow (coord i)).quot_le_energy u k).trans
            (Finset.single_le_sum (f := fun i => (transFlow (coord i)).energy u)
              (fun _ _ => bot_le) (Finset.mem_univ i))
        have h4 : ENNReal.ofReal (step k ^ 2) * 4 ^ k = 1 := by
          have : (4 : ℝ≥0∞) ^ k = ENNReal.ofReal (4 ^ k) := by
            rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
          rw [this, ← ENNReal.ofReal_mul (by positivity), mul_comm, step_sq_mul, ENNReal.ofReal_one]
        calc _ = ENNReal.ofReal (step k ^ 2) * (transFlow (coord i)).quot u k := by
              unfold Flow.quot; rw [← mul_assoc, h4, one_mul]
          _ ≤ _ := by gcongr
      calc _ ≤ ENNReal.ofReal (step k) * ((ENNReal.ofReal (step k ^ 2) * gradE u) ^ (1 / 2 : ℝ)
            * (4 * I) ^ (1 / 2 : ℝ)) := by gcongr
        _ = _ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
            have h5 : (step k ^ 2 : ℝ) ^ (1 / 2 : ℝ) = step k := by
              rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hk.le]
            have h6 : (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 := by
              have : (4 : ℝ≥0∞) = 2 ^ (2 : ℝ) := by norm_num
              rw [this, ← ENNReal.rpow_mul]; norm_num
            rw [h5, h6, pow_two, ENNReal.ofReal_mul hk.le]
            ring
    have h7 : ∀ x, ENNReal.ofReal (step k ^ 2) * (‖u x‖ₑ ^ 2
        * ENNReal.ofReal (1 / (2 * ‖x - y‖ + step k)))
        ≤ ∑ i, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (secDiff (step k) i (x - y)) := by
      intro x
      obtain ⟨i, hi⟩ := le_secDiff hd hk (x - y)
      refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
        ‖u x‖ₑ ^ 2 * ENNReal.ofReal (secDiff (step k) i (x - y))) (fun _ _ => bot_le)
        (Finset.mem_univ i))
      rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      rwa [mul_one_div]
    have h8 := lintegral_mono (μ := (volume : Measure (X d))) h7
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ (fun i _ => by
      refine hm3.fun_mul ?_
      unfold secDiff
      fun_prop)] at h8
    have h9 := h8.trans (Finset.sum_le_sum fun i _ => h1 i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm] at h9
    have h10 : ENNReal.ofReal (step k ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have h11 := (ENNReal.mul_le_mul_iff_right h10 ENNReal.ofReal_ne_top).1 h9
    refine h11.trans (le_of_eq ?_)
    ring
  -- the limit
  have hlim : ∀ x, Tendsto (fun k => ‖u x‖ₑ ^ 2 * ENNReal.ofReal (1 / (2 * ‖x - y‖ + step k)))
      atTop (𝓝 (‖u x‖ₑ ^ 2 * (2 * ‖x - y‖ₑ)⁻¹)) := by
    intro x
    have h1 : Tendsto (fun k => ENNReal.ofReal (1 / (2 * ‖x - y‖ + step k))) atTop
        (𝓝 (2 * ‖x - y‖ₑ)⁻¹) := by
      have h2 : ∀ k, ENNReal.ofReal (1 / (2 * ‖x - y‖ + step k))
          = (ENNReal.ofReal (2 * ‖x - y‖ + step k))⁻¹ := by
        intro k
        have := step_pos k
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      simp_rw [h2]
      refine (continuous_inv.tendsto _).comp ?_
      have h3 : (2 : ℝ≥0∞) * ‖x - y‖ₑ = ENNReal.ofReal (2 * ‖x - y‖ + 0) := by
        rw [add_zero, ENNReal.ofReal_mul (by norm_num), ofReal_norm]; norm_num
      rw [h3]
      exact ENNReal.tendsto_ofReal (tendsto_step.const_add _)
    exact ENNReal.Tendsto.const_mul h1 (Or.inr (by finiteness))
  have hF : ∫⁻ x, ‖u x‖ₑ ^ 2 * (2 * ‖x - y‖ₑ)⁻¹
      ≤ 2 * d * (I ^ (1 / 2 : ℝ) * gradE u ^ (1 / 2 : ℝ)) := by
    calc _ = ∫⁻ x, liminf (fun k => ‖u x‖ₑ ^ 2
          * ENNReal.ofReal (1 / (2 * ‖x - y‖ + step k))) atTop :=
          lintegral_congr fun x => (hlim x).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ x, ‖u x‖ₑ ^ 2
          * ENNReal.ofReal (1 / (2 * ‖x - y‖ + step k))) atTop :=
          lintegral_liminf_le fun k => by
            refine hm3.fun_mul ?_
            fun_prop
      _ ≤ _ := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall key)
  have h2 : ∀ x, ‖u x‖ₑ ^ 2 * coul (x - y) = 2 * (‖u x‖ₑ ^ 2 * (2 * ‖x - y‖ₑ)⁻¹) := by
    intro x
    unfold coul
    rw [ENNReal.mul_inv (by simp) (by simp), mul_left_comm (2 : ℝ≥0∞), ← mul_assoc 2,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  simp_rw [h2]
  rw [lintegral_const_mul' _ _ (by simp)]
  calc _ ≤ 2 * (2 * d * (I ^ (1 / 2 : ℝ) * gradE u ^ (1 / 2 : ℝ))) := by gcongr
    _ = _ := by ring

/-- The supremum of the Coulomb potential `ρ * |·|⁻¹`. -/
noncomputable def coulSup (ρ : Measure (X d)) : ℝ≥0∞ := ⨆ y, ∫⁻ x, coul (x - y) ∂ρ

/-- The mutual Coulomb energy `D(ρ, ρ')`. -/
noncomputable def coulD (ρ ρ' : Measure (X d)) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, coul (x - y) ∂ρ' ∂ρ

lemma coulSup_lt_top (hd : 2 ≤ d) {ρ : Measure (X d)} [IsFiniteMeasure ρ] (h : SqrtH1 ρ) :
    coulSup ρ < ∞ := by
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := h
  have hm3 : Measurable fun x => ‖u x‖ₑ ^ 2 := hu1.eNorm.pow_const 2
  have hfin : ∫⁻ x, ‖u x‖ₑ ^ 2 ≠ ∞ := by
    have := measure_ne_top ρ Set.univ
    rwa [hu3, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at this
  refine lt_of_le_of_lt (iSup_le fun y => ?_) (b := 4 * d * ((∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
    * gradE u ^ (1 / 2 : ℝ))) ?_
  · have hc : Measurable fun x : X d => coul (x - y) :=
      measurable_coul.comp (measurable_id.sub_const y)
    rw [hu3]
    exact (lintegral_withDensity_eq_lintegral_mul _ hm3 hc).trans_le (hardy hd hu1 hfin y)
  · refine ENNReal.mul_lt_top (by finiteness) (ENNReal.mul_lt_top ?_ ?_)
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hu4.ne

lemma coulD_le (ρ ρ' : Measure (X d)) : coulD ρ ρ' ≤ ρ Set.univ * coulSup ρ' := by
  unfold coulD
  rw [mul_comm, ← lintegral_const]
  refine lintegral_mono fun x => ?_
  refine le_trans (le_of_eq ?_) (le_iSup (fun y => ∫⁻ z, coul (z - y) ∂ρ') x)
  refine lintegral_congr fun y => ?_
  rw [← coul_neg, neg_sub]

end GCOT
