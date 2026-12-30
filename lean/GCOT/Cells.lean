import GCOT.ShiftCont

/-!
# Averages over small cells

Let `b` be a basis of a finite-dimensional space `E`. The space is divided into the cells of size `2^{-j}` in the coordinates of `b`.
We show that a function `f(y,x)` with finite energy is close in `L²` to its averages over the cells (in the variable `x`), with an
error `C 4^{-j}` times the energy of `f`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (ν : Measure E) [ν.IsAddHaarMeasure] {A : Type*} [Fintype A] (b : Module.Basis A ℝ E)

/-- The index of the cell of size `2^{-j}` containing `x`. -/
noncomputable def cellOf (j : ℕ) (x : E) (a : A) : ℤ := ⌊(2 : ℝ) ^ j * b.repr x a⌋

/-- The cells. -/
def cell (j : ℕ) (P : A → ℤ) : Set E := {x | cellOf b j x = P}

omit [MeasurableSpace E] [BorelSpace E] [Fintype A] in
lemma continuous_coordB (a : A) : Continuous fun x : E => b.repr x a := by
  have : (fun x : E => b.repr x a) = fun x => b.coord a x := rfl
  rw [this]; exact LinearMap.continuous_of_finiteDimensional _

omit [Fintype A] in
lemma measurable_cellOf (j : ℕ) : Measurable (cellOf (E := E) b j) :=
  Measurable.of_eval fun a => Int.measurable_floor.comp (measurable_const.mul (continuous_coordB b a).measurable)

lemma measurableSet_cell (j : ℕ) (P : A → ℤ) : MeasurableSet (cell b j P) :=
  measurable_cellOf b j (measurableSet_singleton P)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype A] in
lemma mem_cell (j : ℕ) (x : E) : x ∈ cell b j (cellOf b j x) := rfl

/-- The volume of the cells. -/
noncomputable def cvol (j : ℕ) : ℝ≥0∞ := ν (cell b j 0)

omit [FiniteDimensional ℝ E] in
lemma measure_cell (j : ℕ) (P : A → ℤ) : ν (cell b j P) = cvol ν b j := by
  set t : E := ∑ a, ((P a : ℝ) / 2 ^ j) • b a with ht
  have hr : ∀ a, b.repr t a = (P a : ℝ) / 2 ^ j := fun a => by
    rw [ht, b.repr_sum_self]
  have e : (fun x => x + t) ⁻¹' (cell b j P) = cell b j 0 := by
    ext x
    show cellOf b j (x + t) = P ↔ cellOf b j x = 0
    have h1 : ∀ a, cellOf b j (x + t) a = cellOf b j x a + P a := fun a => by
      unfold cellOf
      rw [map_add, add_apply, hr, mul_add, mul_div_cancel₀ _ (by positivity), Int.floor_add_intCast]
    constructor
    · intro h; ext a; have := congrFun h a; rw [h1] at this; simpa using this
    · intro h; ext a; rw [h1, h]; simp
  unfold cvol
  rw [← e, measure_preimage_add_right]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma cvol_ne_top (j : ℕ) : cvol ν b j ≠ ∞ := by
  have hK : IsCompact ((fun c : A → ℝ => ∑ a, c a • b a) '' (Set.pi univ fun _ => Icc (0 : ℝ) (1 / 2 ^ j))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  refine ne_top_of_le_ne_top hK.measure_ne_top (measure_mono fun x hx => ?_)
  refine ⟨fun a => b.repr x a, fun a _ => ?_, b.sum_repr x⟩
  have h := congrFun hx a
  unfold cellOf at h
  rw [Pi.zero_apply, Int.floor_eq_zero_iff] at h
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  exact ⟨nonneg_of_mul_nonneg_right h.1 h2, by rw [le_div_iff₀ h2, mul_comm]; exact h.2.le⟩

omit [FiniteDimensional ℝ E] in
lemma cvol_ne_zero (j : ℕ) : cvol ν b j ≠ 0 := by
  intro h
  have h1 : (⋃ P, cell b j P) = univ := eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, mem_cell b j x⟩
  have h2 : ν univ = 0 := by
    rw [← h1]; exact measure_iUnion_null fun P => by rw [measure_cell, h]
  exact (Measure.measure_univ_eq_zero.1 h2 ▸ (NeZero.ne ν)) rfl

omit [FiniteDimensional ℝ E] in
lemma cvol_toReal_pos (j : ℕ) : 0 < (cvol ν b j).toReal := ENNReal.toReal_pos (cvol_ne_zero ν b j) (cvol_ne_top ν b j)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The differences between the points of a cell. -/
lemma sub_mem_cells [DecidableEq A] (j : ℕ) {x h : E} (hx : cellOf b j (x + h) = cellOf b j x) :
    (∀ a, |b.repr h a| ≤ (1 / 2 : ℝ) ^ j) ∧ h ∈ ⋃ P ∈ Fintype.piFinset fun _ : A => ({-1, 0} : Finset ℤ), cell b j P := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have h1 : ∀ a, |(2 : ℝ) ^ j * b.repr h a| < 1 := fun a => by
    have := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hx a)
    rw [map_add, add_apply, mul_add, add_sub_cancel_left] at this
    exact this
  refine ⟨fun a => ?_, ?_⟩
  · have := (h1 a).le
    rw [abs_mul, abs_of_pos h2] at this
    rw [one_div, inv_pow, ← one_div, le_div_iff₀ h2, mul_comm]; exact this
  · refine mem_iUnion₂.2 ⟨cellOf b j h, ?_, mem_cell b j h⟩
    rw [Fintype.mem_piFinset]
    intro a
    obtain ⟨h3, h4⟩ := abs_lt.1 (h1 a)
    have h5 : -1 ≤ ⌊(2 : ℝ) ^ j * b.repr h a⌋ := Int.le_floor.2 (by push_cast; linarith)
    have h6 : ⌊(2 : ℝ) ^ j * b.repr h a⌋ < 1 := Int.floor_lt.2 (by push_cast; linarith)
    have : cellOf b j h a = -1 ∨ cellOf b j h a = 0 := by unfold cellOf; omega
    simpa using this

variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]

/-- The average over the cells. -/
noncomputable def cellAvg (j : ℕ) (f : Y × E → ℂ) (z : Y × E) : ℂ :=
  ((cvol ν b j).toReal : ℂ)⁻¹ * ∫ x in cell b j (cellOf b j z.2), f (z.1, x) ∂ν

lemma sq_lintegral_le' {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {g : Z → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z ∂m) ^ 2 ≤ m univ * ∫⁻ z, g z ^ 2 ∂m := by
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq m (Real.HolderConjugate.two_two) (f := fun _ => 1) (g := g)
    measurable_const.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply, one_mul, lintegral_const, ENNReal.rpow_two, one_pow] at h2
  refine (pow_le_pow_left h2 2).trans (le_of_eq ?_)
  have e : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp
  rw [mul_pow, e, e]

/-- Jensen's inequality in a cell. -/
lemma cellAvg_sub_le (j : ℕ) {f : Y × E → ℂ} (hf : Measurable f) {y : Y} (hy : ∫⁻ x, ‖f (y, x)‖ₑ ^ 2 ∂ν ≠ ∞) (x : E) :
    ‖f (y, x) - cellAvg ν b j f (y, x)‖ₑ ^ 2
      ≤ (cvol ν b j)⁻¹ * ∫⁻ h, (if cellOf b j (x + h) = cellOf b j x then ‖f (y, x + h) - f (y, x)‖ₑ ^ 2 else 0) ∂ν := by
  set Q := cell b j (cellOf b j x) with hQ
  have hQm : MeasurableSet Q := measurableSet_cell b j _
  have hv : ν Q = cvol ν b j := measure_cell ν b j _
  have hv0 := cvol_ne_zero ν b j
  have hvt := cvol_ne_top ν b j
  have hym : Measurable fun x => f (y, x) := hf.comp measurable_prodMk_left
  have hfin : IsFiniteMeasure (ν.restrict Q) := ⟨by rw [Measure.restrict_apply_univ, hv]; exact hvt.lt_top⟩
  have hint : Integrable (fun x => f (y, x)) (ν.restrict Q) :=
    ((memLp_two_of hym hy).restrict Q).integrable (by norm_num)
  have hvR : ((cvol ν b j).toReal : ℂ) ≠ 0 := by exact_mod_cast (cvol_toReal_pos ν b j).ne'
  have e1 : f (y, x) - cellAvg ν b j f (y, x) = ((cvol ν b j).toReal : ℂ)⁻¹ * ∫ x' in Q, (f (y, x) - f (y, x')) ∂ν := by
    unfold cellAvg
    rw [integral_sub (integrable_const _) hint, integral_const, mul_sub]
    congr 1
    rw [measureReal_restrict_apply_univ, measureReal_def, hv, Complex.real_smul, ← mul_assoc, inv_mul_cancel₀ hvR, one_mul]
  have e2 : ‖((cvol ν b j).toReal : ℂ)⁻¹‖ₑ = (cvol ν b j)⁻¹ := by
    rw [eNorm_inv (by exact_mod_cast (cvol_toReal_pos ν b j).ne'), ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hvt]
  have hm : Measurable fun x' => ‖f (y, x) - f (y, x')‖ₑ := (measurable_const.sub hym).eNorm
  have e3 : ∫⁻ x' in Q, ‖f (y, x) - f (y, x')‖ₑ ^ 2 ∂ν
      = ∫⁻ h, (if cellOf b j (x + h) = cellOf b j x then ‖f (y, x + h) - f (y, x)‖ₑ ^ 2 else 0) ∂ν := by
    rw [← lintegral_indicator hQm, ← lintegral_add_left_eq_self (μ := ν) _ x]
    refine lintegral_congr fun h => ?_
    split_ifs with hh
    · rw [indicator_of_mem (show x + h ∈ Q from hh), ← eNorm_neg, neg_sub]
    · rw [indicator_of_notMem (show x + h ∉ Q from hh)]
  rw [e1, eNorm_mul, mul_pow, e2, ← e3]
  have h3 : ‖∫ x' in Q, (f (y, x) - f (y, x')) ∂ν‖ₑ ^ 2 ≤ cvol ν b j * ∫⁻ x' in Q, ‖f (y, x) - f (y, x')‖ₑ ^ 2 ∂ν := by
    refine (pow_le_pow_left (eNorm_integral_le_lintegral_eNorm _) 2).trans ?_
    refine (sq_lintegral_le' hm).trans ?_
    rw [Measure.restrict_apply_univ, hv]
  calc _ ≤ (cvol ν b j)⁻¹ ^ 2 * (cvol ν b j * ∫⁻ x' in Q, ‖f (y, x) - f (y, x')‖ₑ ^ 2 ∂ν) := by gcongr
    _ = (cvol ν b j)⁻¹ * ((cvol ν b j)⁻¹ * cvol ν b j) * ∫⁻ x' in Q, ‖f (y, x) - f (y, x')‖ₑ ^ 2 ∂ν := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hv0 hvt, mul_one]

/-- The energy in all the directions of the basis. -/
noncomputable def benergy (f : Y × E → ℂ) : ℝ≥0∞ := ∑ a, ((vecFlow ν (b a)).prodRight μ).energy f

/-- Small translations. -/
lemma shift_small (j : ℕ) {f : Y × E → ℂ} (hf : Measurable f) (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞) {h : E}
    (hh : ∀ a, |b.repr h a| ≤ (1 / 2 : ℝ) ^ j) :
    ∫⁻ z : Y × E, ‖f (z.1, z.2 + h) - f z‖ₑ ^ 2 ∂(μ.prod ν) ≤ Fintype.card A * (1 / 4) ^ j * benergy ν b μ f := by
  have hm : Measurable fun z : Y × E => f (z.1, z.2 + h) - f z :=
    (hf.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hf
  have h1 := shift_le ν μ hf hf2 Finset.univ b fun a => b.repr h a
  rw [b.sum_repr h] at h1
  rw [← Flow.eLpNorm_two_sq hm.aestronglyMeasurable]
  have e : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp
  have h2 : eLpNorm (fun z : Y × E => f (z.1, z.2 + h) - f z) 2 (μ.prod ν)
      ≤ ∑ a, (1 / 2 : ℝ≥0∞) ^ j * ((vecFlow ν (b a)).prodRight μ).energy f ^ (1 / 2 : ℝ) := by
    refine h1.trans (Finset.sum_le_sum fun a _ => ?_)
    gcongr
    rw [show (1 / 2 : ℝ≥0∞) ^ j = ENNReal.ofReal ((1 / 2) ^ j) by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
    exact ENNReal.ofReal_le_ofReal (hh a)
  refine (pow_le_pow_left h2 2).trans ?_
  have h3 := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset A)
    (fun a => (1 / 2 : ℝ≥0∞) ^ j * ((vecFlow ν (b a)).prodRight μ).energy f ^ (1 / 2 : ℝ)) (p := 2) (by norm_num)
  simp only [ENNReal.rpow_two] at h3
  refine h3.trans (le_of_eq ?_)
  unfold benergy
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, Finset.card_univ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_pow, e, ← pow_mul, mul_comm j 2, pow_mul, ← mul_assoc]
  congr 3
  rw [one_div, one_div, ← ENNReal.inv_pow]; norm_num

/-- **The Poincaré inequality in the cells.** -/
theorem cellAvg_le (j : ℕ) {f : Y × E → ℂ} (hf : Measurable f) (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞) :
    ∫⁻ z, ‖f z - cellAvg ν b j f z‖ₑ ^ 2 ∂(μ.prod ν)
      ≤ 2 ^ Fintype.card A * Fintype.card A * (1 / 4) ^ j * benergy ν b μ f := by
  classical
  have hm : Measurable fun x : Y × E => ‖f x‖ₑ ^ 2 := hf.eNorm.pow_const 2
  have hGf : ∀ᵐ y ∂μ, ∫⁻ x, ‖f (y, x)‖ₑ ^ 2 ∂ν ≠ ∞ := by
    rw [lintegral_prod _ hm.aemeasurable] at hf2
    filter_upwards [ae_lt_top hm.lintegral_prod_right' hf2] with y hy using hy.ne
  have hGf' : ∀ᵐ z ∂(μ.prod ν), ∫⁻ x, ‖f (z.1, x)‖ₑ ^ 2 ∂ν ≠ ∞ :=
    Measure.quasiMeasurePreserving_fst.ae hGf
  have hv0 := cvol_ne_zero ν b j
  have hvt := cvol_ne_top ν b j
  set D : Set E := ⋃ P ∈ Fintype.piFinset fun _ : A => ({-1, 0} : Finset ℤ), cell b j P with hD
  have hDm : MeasurableSet D := Finset.measurableSet_biUnion _ fun P _ => measurableSet_cell b j P
  have hDv : ν D ≤ 2 ^ Fintype.card A * cvol ν b j := by
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    simp only [measure_cell]
    rw [Finset.sum_const, Fintype.card_piFinset]
    simp
  set K := (Fintype.card A : ℝ≥0∞) * (1 / 4) ^ j * benergy ν b μ f with hK
  -- the function of two variables
  let F : (Y × E) × E → ℝ≥0∞ := fun p => if cellOf b j (p.1.2 + p.2) = cellOf b j p.1.2 then ‖f (p.1.1, p.1.2 + p.2) - f p.1‖ₑ ^ 2 else 0
  have hFm : Measurable F := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_eq_fun ((measurable_cellOf b j).comp ((measurable_snd.comp measurable_fst).add measurable_snd))
        ((measurable_cellOf b j).comp (measurable_snd.comp measurable_fst))
    · exact ((hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add measurable_snd))).sub
        (hf.comp measurable_fst)).eNorm.pow_const 2
  have h1 : ∀ h, ∫⁻ z, F (z, h) ∂(μ.prod ν) ≤ D.indicator (fun _ => K) h := by
    intro h
    by_cases hh : h ∈ D ∧ ∀ a, |b.repr h a| ≤ (1 / 2 : ℝ) ^ j
    · rw [indicator_of_mem hh.1]
      refine (lintegral_mono fun z => ?_).trans (shift_small ν b μ j hf hf2 hh.2)
      show (if _ then _ else _) ≤ _
      split_ifs
      · exact le_rfl
      · exact zero_le
    · have : ∀ z, F (z, h) = 0 := fun z => by
        show (if cellOf b j (z.2 + h) = cellOf b j z.2 then _ else _) = _
        rw [ite_eq_right]
        intro hz
        obtain ⟨g1, g2⟩ := sub_mem_cells b j hz
        exact hh ⟨g2, g1⟩
      simp only [this, lintegral_zero]; exact zero_le
  calc ∫⁻ z, ‖f z - cellAvg ν b j f z‖ₑ ^ 2 ∂(μ.prod ν)
      ≤ ∫⁻ z, (cvol ν b j)⁻¹ * ∫⁻ h, F (z, h) ∂ν ∂(μ.prod ν) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hGf'] with z hz
        exact cellAvg_sub_le ν b j hf hz z.2
    _ = (cvol ν b j)⁻¹ * ∫⁻ h, ∫⁻ z, F (z, h) ∂(μ.prod ν) ∂ν := by
        rw [lintegral_const_mul _ hFm.lintegral_prod_right', lintegral_lintegral_swap hFm.aemeasurable]
    _ ≤ (cvol ν b j)⁻¹ * ∫⁻ h, D.indicator (fun _ => K) h ∂ν := by gcongr with h; exact h1 h
    _ = (cvol ν b j)⁻¹ * (K * ν D) := by rw [lintegral_indicator hDm, setLIntegral_const]
    _ ≤ (cvol ν b j)⁻¹ * (K * (2 ^ Fintype.card A * cvol ν b j)) := by gcongr
    _ = ((cvol ν b j)⁻¹ * cvol ν b j) * (2 ^ Fintype.card A * K) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hv0 hvt, one_mul, hK]; ring

end GCOT
