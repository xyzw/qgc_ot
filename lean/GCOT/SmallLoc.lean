import GCOT.Localize

/-!
# Localizing a small part of a system

For finitely many bounded Lipschitz functions `uₐ` of the positions of all the particles, we use the
partition of unity `G₀ = √(1 - t ∑ uₐ²)`, `Gₐ = √t uₐ`. The kinetic energy increases by
`t ∑ₐ ∫ |∇uₐ|² |f|² + O(t²)`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### Difference quotients in a normed space -/

section quot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ}

lemma four_pow_mul_diff_le_gen {L : ℝ≥0} (hu : LipschitzWith L u) (k : ℕ) (x v : E) (hv : ‖v‖ ≤ 1) :
    (4 : ℝ≥0∞) ^ k * ‖u (x + step k • v) - u x‖ₑ ^ 2 ≤ ((L ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  have h1 := hu.norm_sub_le (x + step k • v) x
  have h2 : ‖(x + step k • v) - x‖ ≤ step k := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (step_pos k).le]
    exact mul_le_of_le_one_right (step_pos k).le hv
  have h1 : ‖u (x + step k • v) - u x‖ ≤ L * step k :=
    h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
  rw [four_pow_mul_ofReal_step, Flow.enorm_sq_eq_ofReal, norm_mul, norm_inv,
    Real.norm_of_nonneg (step_pos k).le]
  have h3 : (step k)⁻¹ * ‖u (x + step k • v) - u x‖ ≤ L := by
    rw [inv_mul_le_iff₀ (step_pos k), mul_comm (step k) (L : ℝ)]; exact h1
  calc _ ≤ ENNReal.ofReal ((L : ℝ) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ h3 2)
        have := (step_pos k).le; positivity
    _ = _ := by rw [ENNReal.ofReal_pow L.coe_nonneg, ENNReal.ofReal_coe_nnreal]; simp

lemma tendsto_diff_quot_gen {x v : E} (hx : LineDifferentiableAt ℝ u x v) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun k => (4 : ℝ≥0∞) ^ k * ‖u (x + (ε * step k) • v) - u x‖ₑ ^ 2) atTop
      (𝓝 (‖lineDeriv ℝ u x v‖ₑ ^ 2)) := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have h1 := hx.hasLineDerivAt.tendsto_slope_zero
  have h2 : Tendsto (fun k => ε * step k) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k =>
      mul_ne_zero hε0 (step_pos k).ne'⟩
    simpa using tendsto_step.const_mul ε
  have h3 := ENNReal.Tendsto.pow (n := 2) (h1.comp h2).eNorm
  refine h3.congr fun k => ?_
  rw [four_pow_mul_ofReal_step]
  simp only [Function.comp, smul_eq_mul, eNorm_mul, mul_pow]
  congr 1
  rcases hε with rfl | rfl <;> simp

end quot

/-! ### The positions of the particles -/

section pos

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

/-- The positions of the particles. -/
def pos (z : ι → Pt d q) : ι → X d := fun i => (z i).1

lemma measurable_pos : Measurable (pos (d := d) (q := q) (ι := ι)) := by unfold pos; fun_prop

@[simp] lemma pos_apply (z : ι → Pt d q) (i : ι) : pos z i = (z i).1 := rfl

lemma pos_comp {κ : Type*} (z : ι → Pt d q) (e : κ → ι) : pos z ∘ e = fun j => (z (e j)).1 := rfl

/-- The unit vector corresponding to the coordinate `c` of the particle `i`. -/
noncomputable def dirP (i : ι) (c : Fin d) : ι → X d := Pi.single i (coord c)

lemma norm_dirP (i : ι) (c : Fin d) : ‖dirP i c‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  unfold dirP
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma pos_moveOne (i : ι) (t : ℝ) (c : Fin d) (z : ι → Pt d q) :
    pos (moveOne i (t • coord c) z) = pos z + t • dirP i c := by
  ext1 j
  simp only [pos, Pi.add_apply, Pi.smul_apply, dirP]
  by_cases h : j = i
  · subst h; simp
  · simp [moveOne_of_ne h, h]

lemma ae_pos {p : (ι → X d) → Prop} (hp : ∀ᵐ x, p x) :
    ∀ᵐ z ∂(μ.prod (confMeas d q ι)), p (pos z.2) := by
  have h0 := measurePreserving_arrowProdEquivProdArrow (X d) (Fin q) ι
    (fun _ => (volume : Measure (X d))) (fun _ => Measure.count)
  have h1 : QuasiMeasurePreserving (fun z : P × (ι → Pt d q) => pos z.2)
      (μ.prod (confMeas d q ι)) volume :=
    (Measure.quasiMeasurePreserving_fst.comp h0.quasiMeasurePreserving).comp
      Measure.quasiMeasurePreserving_snd
  exact h1.ae hp

/-- The squared norm `|∇u|²` of the gradient with respect to all the particles. -/
noncomputable def gradSqP (u : (ι → X d) → ℝ) (x : ι → X d) : ℝ≥0∞ :=
  ∑ i, ∑ c, ‖lineDeriv ℝ u x (dirP i c)‖ₑ ^ 2

lemma measurable_gradSqP {u : (ι → X d) → ℝ} (hu : Continuous u) : Measurable (gradSqP u) := by
  unfold gradSqP
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun c _ =>
    (measurable_lineDeriv hu).eNorm.pow_const 2

end pos

/-! ### The partition of unity -/

section part

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type} [Fintype A]

/-- The partition of unity `√(1 - t ∑ uₐ²)`, `√t uₐ`. -/
noncomputable def smallG (u : A → (ι → X d) → ℝ) (t : ℝ) : Option A → (ι → X d) → ℝ
  | none => fun x => √(1 - t * ∑ a, u a x ^ 2)
  | some a => fun x => √t * u a x

variable {u : A → (ι → X d) → ℝ} {t M : ℝ} {L : ℝ≥0}

lemma sum_sq_le (hM : ∀ a x, |u a x| ≤ M) (x : ι → X d) :
    ∑ a, u a x ^ 2 ≤ Fintype.card A * M ^ 2 := by
  calc _ ≤ ∑ _a : A, M ^ 2 := Finset.sum_le_sum fun a _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM a x) 2
    _ = _ := by simp

lemma half_le_one_sub (hM : ∀ a x, |u a x| ≤ M) (ht : 0 ≤ t)
    (htM : t * (Fintype.card A * M ^ 2) ≤ 1 / 2) (x : ι → X d) :
    1 / 2 ≤ 1 - t * ∑ a, u a x ^ 2 := by
  have := mul_le_mul_of_nonneg_left (sum_sq_le hM x) ht
  linarith

lemma sum_smallG_sq (hM : ∀ a x, |u a x| ≤ M) (ht : 0 ≤ t)
    (htM : t * (Fintype.card A * M ^ 2) ≤ 1 / 2) (x : ι → X d) :
    ∑ a, smallG u t a x ^ 2 = 1 := by
  have h := half_le_one_sub hM ht htM x
  rw [Fintype.sum_option]
  simp only [smallG]
  rw [Real.sq_sqrt (by linarith)]
  simp_rw [mul_pow, Real.sq_sqrt ht]
  rw [← Finset.mul_sum]; ring

lemma measurable_smallG (hu : ∀ a, Continuous (u a)) (a : Option A) :
    Measurable (smallG u t a) := by
  cases a with
  | none => exact (Continuous.sqrt (by fun_prop)).measurable
  | some a => exact ((hu a).const_mul _).measurable

lemma smallG_none_sub_le (hM : ∀ a x, |u a x| ≤ M) (hM0 : 0 ≤ M) (ht : 0 ≤ t)
    (htM : t * (Fintype.card A * M ^ 2) ≤ 1 / 2) {x y : ι → X d} {δ : ℝ}
    (hL : ∀ a, |u a y - u a x| ≤ δ) :
    (smallG u t none y - smallG u t none x) ^ 2 ≤ t ^ 2 * (2 * Fintype.card A * M * δ) ^ 2 := by
  have hx := half_le_one_sub hM ht htM x
  have hy := half_le_one_sub hM ht htM y
  have h1 : |∑ a, u a y ^ 2 - ∑ a, u a x ^ 2| ≤ 2 * Fintype.card A * M * δ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _a : A, 2 * M * δ := Finset.sum_le_sum fun a _ => by
          have e : u a y ^ 2 - u a x ^ 2 = (u a y + u a x) * (u a y - u a x) := by ring
          rw [e, abs_mul]
          have e2 : |u a y + u a x| ≤ 2 * M := by
            refine (abs_add_le _ _).trans ?_
            linarith [hM a y, hM a x]
          exact mul_le_mul e2 (hL a) (abs_nonneg _) (by linarith)
      _ = _ := by simp; ring
  simp only [smallG]
  set p := 1 - t * ∑ a, u a y ^ 2
  set r := 1 - t * ∑ a, u a x ^ 2
  have hp := Real.sq_sqrt (show 0 ≤ p by linarith)
  have hr := Real.sq_sqrt (show 0 ≤ r by linarith)
  have hp0 := Real.sqrt_nonneg p
  have hr0 := Real.sqrt_nonneg r
  have h2 : (√p - √r) ^ 2 ≤ (p - r) ^ 2 := by
    have e : p - r = (√p - √r) * (√p + √r) := by linear_combination hr - hp
    rw [e, mul_pow]
    have h3 : 1 ≤ (√p + √r) ^ 2 := by nlinarith [mul_nonneg hp0 hr0]
    nlinarith [sq_nonneg (√p - √r)]
  refine h2.trans ?_
  have e : p - r = - (t * (∑ a, u a y ^ 2 - ∑ a, u a x ^ 2)) := by simp only [p, r]; ring
  rw [e, neg_sq, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

/-- The increments of the partition of unity. -/
lemma sum_enorm_smallG_le (hL : ∀ a, LipschitzWith L (u a)) (hM : ∀ a x, |u a x| ≤ M) (hM0 : 0 ≤ M)
    (ht : 0 ≤ t) (htM : t * (Fintype.card A * M ^ 2) ≤ 1 / 2) (x v : ι → X d) (hv : ‖v‖ ≤ 1)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (k : ℕ) :
    (4 : ℝ≥0∞) ^ k * ∑ a, ‖smallG u t a (x + (ε * step k) • v) - smallG u t a x‖ₑ ^ 2
      ≤ ENNReal.ofReal t * ∑ a, 4 ^ k * ‖u a (x + (ε * step k) • v) - u a x‖ₑ ^ 2
        + ENNReal.ofReal (t ^ 2) * ENNReal.ofReal ((2 * Fintype.card A * M * L) ^ 2) := by
  set y := x + (ε * step k) • v with hy
  have h1 : ∀ a, |u a y - u a x| ≤ L * step k := by
    intro a
    refine ((hL a).norm_sub_le y x).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
    rw [hy, add_sub_cancel_left, norm_smul, norm_mul, Real.norm_of_nonneg (step_pos k).le]
    have : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
    rw [this, one_mul]
    exact mul_le_of_le_one_right (step_pos k).le hv
  have h2 := smallG_none_sub_le hM hM0 ht htM h1
  rw [Fintype.sum_option, mul_add, add_comm]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [smallG]
    rw [← mul_sub, eNorm_mul, mul_pow, mul_left_comm]
    congr 1
    rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht]
  · have h4 : (4 : ℝ≥0∞) ^ k = ENNReal.ofReal ((4 : ℝ) ^ k) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs, h4, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    have := step_sq_mul k
    linear_combination (t ^ 2 * (2 * Fintype.card A * M * L) ^ 2) * this

/-- **Localization of a small part**: the kinetic energy of the pieces. -/
theorem sum_kin_smallG_le (hL : ∀ a, LipschitzWith L (u a)) (hM : ∀ a x, |u a x| ≤ M)
    (hM0 : 0 ≤ M) (ht : 0 ≤ t) (htM : t * (Fintype.card A * M ^ 2) ≤ 1 / 2)
    {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f) (hfin : mass μ f ≠ ∞) :
    ∑ a, kin μ (fun z => (smallG u t a (pos z.2) : ℂ) * f z)
      ≤ kin μ f + ENNReal.ofReal t * ∑ a, expect μ f (fun z => gradSqP (u a) (pos z))
        + ENNReal.ofReal (t ^ 2) * ((Fintype.card ι * d : ℕ)
          * ENNReal.ofReal ((2 * Fintype.card A * M * L) ^ 2) * mass μ f) := by
  classical
  have hu : ∀ a, Continuous (u a) := fun a => (hL a).continuous
  have hf2 : Measurable fun z => ‖f z‖ₑ ^ 2 := hf.eNorm.pow_const 2
  set K : ℝ≥0∞ := ENNReal.ofReal ((2 * Fintype.card A * M * L) ^ 2) with hK
  have hposm : Measurable fun z : P × (ι → Pt d q) => pos z.2 := measurable_pos.comp measurable_snd
  have hdm : ∀ a (i : ι) (c : Fin d), Measurable fun z : P × (ι → Pt d q) =>
      ‖lineDeriv ℝ (u a) (pos z.2) (dirP i c)‖ₑ ^ 2 := fun a i c =>
    ((measurable_lineDeriv (hu a)).comp hposm).eNorm.pow_const 2
  -- one direction
  have main : ∀ (i : ι) (c : Fin d), ∑ a, ((partFlow d q ι i (coord c)).prodRight μ).energy
        (fun z => (smallG u t a (pos z.2) : ℂ) * f z)
      ≤ ((partFlow d q ι i (coord c)).prodRight μ).energy f
        + (ENNReal.ofReal t * ∑ a, ∫⁻ z, ‖lineDeriv ℝ (u a) (pos z.2) (dirP i c)‖ₑ ^ 2 * ‖f z‖ₑ ^ 2
          ∂(μ.prod (confMeas d q ι)) + ENNReal.ofReal (t ^ 2) * (K * mass μ f)) := by
    intro i c
    set τ := (partFlow d q ι i (coord c)).prodRight μ with hτ
    have hact : ∀ s (z : P × (ι → Pt d q)), pos (τ.act s z).2 = pos z.2 + s • dirP i c :=
      fun s z => pos_moveOne i s c z.2
    have hdiff : ∀ᵐ z ∂(μ.prod (confMeas d q ι)), ∀ a,
        LineDifferentiableAt ℝ (u a) (pos z.2) (dirP i c) :=
      ae_all_iff.2 fun a => ae_pos μ ((hL a).ae_lineDifferentiableAt (μ := volume) (dirP i c))
    have hlim : ∀ᵐ z ∂(μ.prod (confMeas d q ι)), ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
        limsup (fun k => (4 : ℝ≥0∞) ^ k * ∑ a, ‖smallG u t a (pos z.2 + (ε * step k) • dirP i c)
          - smallG u t a (pos z.2)‖ₑ ^ 2) atTop
        ≤ ENNReal.ofReal t * ∑ a, ‖lineDeriv ℝ (u a) (pos z.2) (dirP i c)‖ₑ ^ 2
          + ENNReal.ofReal (t ^ 2) * K := by
      filter_upwards [hdiff] with z hz ε hε
      have h1 : Tendsto (fun k => ENNReal.ofReal t * ∑ a, 4 ^ k
          * ‖u a (pos z.2 + (ε * step k) • dirP i c) - u a (pos z.2)‖ₑ ^ 2
            + ENNReal.ofReal (t ^ 2) * K) atTop
          (𝓝 (ENNReal.ofReal t * ∑ a, ‖lineDeriv ℝ (u a) (pos z.2) (dirP i c)‖ₑ ^ 2
            + ENNReal.ofReal (t ^ 2) * K)) :=
        (ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun a _ =>
          tendsto_diff_quot_gen (hz a) ε hε) (Or.inr ENNReal.ofReal_ne_top)).add_const _
      refine (limsup_le_limsup (Eventually.of_forall fun k => ?_)).trans h1.limsup_eq.le
      exact sum_enorm_smallG_le hL hM hM0 ht htM (pos z.2) _ (norm_dirP i c) ε hε k
    have h := τ.sum_energy_mul_le (G := fun a z => smallG u t a (pos z.2))
      (C := (t.toNNReal * ∑ _a : A, L ^ 2) + (t ^ 2).toNNReal
        * ((2 * Fintype.card A * M * L) ^ 2).toNNReal)
      (S := fun z => ENNReal.ofReal t * ∑ a, ‖lineDeriv ℝ (u a) (pos z.2) (dirP i c)‖ₑ ^ 2
          + ENNReal.ofReal (t ^ 2) * K)
      (fun a => (measurable_smallG hu a).comp hposm) (fun z => sum_smallG_sq hM ht htM _) hf hfin
      ?_ ?_ ?_
    · refine h.trans (add_le_add le_rfl (le_of_eq ?_))
      have e1 : ∀ z : P × (ι → Pt d q), (ENNReal.ofReal t
          * ∑ a, ‖lineDeriv ℝ (u a) (pos z.2) (dirP i c)‖ₑ ^ 2 + ENNReal.ofReal (t ^ 2) * K)
            * ‖f z‖ₑ ^ 2
          = ENNReal.ofReal t * ∑ a, ‖lineDeriv ℝ (u a) (pos z.2) (dirP i c)‖ₑ ^ 2 * ‖f z‖ₑ ^ 2
            + ENNReal.ofReal (t ^ 2) * K * ‖f z‖ₑ ^ 2 := by
        intro z; rw [add_mul, mul_assoc, Finset.sum_mul]
      simp_rw [e1]
      have m1 : ∀ a, Measurable fun z : P × (ι → Pt d q) =>
          ‖lineDeriv ℝ (u a) (pos z.2) (dirP i c)‖ₑ ^ 2 * ‖f z‖ₑ ^ 2 := fun a => (hdm a i c).mul hf2
      have m2 : Measurable fun z : P × (ι → Pt d q) => ENNReal.ofReal t
          * ∑ a, ‖lineDeriv ℝ (u a) (pos z.2) (dirP i c)‖ₑ ^ 2 * ‖f z‖ₑ ^ 2 :=
        (Finset.measurable_fun_sum _ fun a _ => m1 a).const_mul _
      rw [lintegral_add_left m2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum _ fun a _ => m1 a, lintegral_const_mul _ hf2, mul_assoc]
      rfl
    · intro k z
      have h1 := sum_enorm_smallG_le hL hM hM0 ht htM (pos z.2) _ (norm_dirP i c) 1 (Or.inl rfl) k
      rw [one_mul] at h1
      simp only [hact]
      refine h1.trans ?_
      push_cast
      refine add_le_add (mul_le_mul_right (Finset.sum_le_sum fun a _ => ?_) _) le_rfl
      have := four_pow_mul_diff_le_gen (hL a) k (pos z.2) _ (norm_dirP i c)
      simpa using this
    · filter_upwards [hlim] with z hz
      have := hz 1 (Or.inl rfl)
      simpa only [hact, one_mul] using this
    · filter_upwards [hlim] with z hz
      have := hz (-1) (Or.inr rfl)
      simp only [hact]
      simp_rw [neg_one_mul] at this
      refine le_trans (le_of_eq ?_) this
      congr 1; ext1 k; congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [eNorm_sub_rev]
  -- the sum over the directions
  unfold kin kinOne
  have e0 : ∀ {B : Type} [Fintype B] (F : B → ι → Fin d → ℝ≥0∞),
      ∑ a, ∑ i, ∑ c, F a i c = ∑ i, ∑ c, ∑ a, F a i c := by
    intro B _ F
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [e0]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => main i c).trans (le_of_eq ?_)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_assoc]
  congr 2
  · congr 1
    have e1 : ∀ a, expect μ f (fun z => gradSqP (u a) (pos z))
        = ∑ i, ∑ c, ∫⁻ z, ‖lineDeriv ℝ (u a) (pos z.2) (dirP i c)‖ₑ ^ 2 * ‖f z‖ₑ ^ 2
          ∂(μ.prod (confMeas d q ι)) := by
      intro a
      unfold expect gradSqP
      simp_rw [Finset.sum_mul]
      have m1 : ∀ (i : ι) (c : Fin d), Measurable fun z : P × (ι → Pt d q) =>
          ‖lineDeriv ℝ (u a) (pos z.2) (dirP i c)‖ₑ ^ 2 * ‖f z‖ₑ ^ 2 :=
        fun i c => (hdm a i c).mul hf2
      rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun c _ => m1 i c]
      exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun c _ => m1 i c
    simp_rw [e1]
    exact (e0 _).symm
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    ring

end part
end GCOT
