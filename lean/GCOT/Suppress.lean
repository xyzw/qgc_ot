import GCOT.DiagBound

/-!
# Exponential suppression of close pairs

`cor:exponential_diagonal` of the paper: the weighted diagonal estimate is applied with
`Gᵢ = exp(c (2a - dᵢ)₊)`, where `dᵢ` is the distance of the particle `i` to the other ones.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### Exponentials of bounded Lipschitz functions -/

lemma BL.exp {E : Type*} [PseudoMetricSpace E] {f : E → ℝ} (hf : BL f) :
    BL fun x => Real.exp (f x) := by
  obtain ⟨⟨L, hL⟩, M, hM⟩ := hf
  have hle : ∀ x, f x ≤ M := fun x => (le_abs_self _).trans (hM x)
  have main : ∀ x y, Real.exp (f x) - Real.exp (f y) ≤ Real.exp M * (L * dist x y) := by
    intro x y
    have h1 := Real.add_one_le_exp (f y - f x)
    have h2 : Real.exp (f y) = Real.exp (f x) * Real.exp (f y - f x) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 := hL.dist_le_mul x y
    rw [Real.dist_eq] at h3
    calc Real.exp (f x) - Real.exp (f y) ≤ Real.exp (f x) * (f x - f y) := by
          rw [h2]; nlinarith [Real.exp_pos (f x)]
      _ ≤ Real.exp (f x) * (L * dist x y) := by
          gcongr; exact (le_abs_self _).trans h3
      _ ≤ _ := by gcongr; exact hle x
  refine ⟨⟨(Real.exp M * L).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, Real.exp M,
    fun x => ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, abs_le, mul_assoc]
    have h1 := main x y
    have h2 := main y x
    rw [dist_comm] at h2
    constructor <;> linarith
  · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (hle x)

variable {d : ℕ} {N : ℕ}

/-- `c (2a - dᵢ(X))₊` where `dᵢ(X)` is the distance of `xᵢ` to the other particles. -/
noncomputable def clo (c a : ℝ) (i : Fin N) (x : Fin N → X d) : ℝ :=
  ((Finset.univ.erase i).sup fun j => (c * (2 * a - ‖x i - x j‖)).toNNReal : ℝ≥0)

variable {c a : ℝ}

lemma clo_nonneg (i : Fin N) (x : Fin N → X d) : 0 ≤ clo c a i x := NNReal.coe_nonneg _

lemma clo_le {i : Fin N} {x : Fin N → X d} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, j ≠ i → c * (2 * a - ‖x i - x j‖) ≤ b) : clo c a i x ≤ b := by
  have : ((Finset.univ.erase i).sup fun j => (c * (2 * a - ‖x i - x j‖)).toNNReal) ≤ ⟨b, hb⟩ :=
    Finset.sup_le fun j hj => Real.toNNReal_le_iff_le_coe.2 (h j (Finset.ne_of_mem_erase hj))
  exact this

lemma le_clo {i j : Fin N} (hj : j ≠ i) (x : Fin N → X d) :
    c * (2 * a - ‖x i - x j‖) ≤ clo c a i x := by
  have h : (c * (2 * a - ‖x i - x j‖)).toNNReal
      ≤ (Finset.univ.erase i).sup fun j => (c * (2 * a - ‖x i - x j‖)).toNNReal :=
    Finset.le_sup (f := fun j => (c * (2 * a - ‖x i - x j‖)).toNNReal)
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  exact Real.toNNReal_le_iff_le_coe.1 h

lemma clo_le_max (hc : 0 ≤ c) (ha : 0 ≤ a) (i : Fin N) (x : Fin N → X d) :
    clo c a i x ≤ c * (2 * a) :=
  clo_le (by positivity) fun j _ => by gcongr; linarith [norm_nonneg (x i - x j)]

/-- If `clo > 0` there is another particle at a distance less than `2a`. -/
lemma exists_of_clo_pos (hc : 0 ≤ c) {i : Fin N} {x : Fin N → X d} (h : 0 < clo c a i x) :
    ∃ j, j ≠ i ∧ ‖x i - x j‖ < 2 * a := by
  by_contra hcon
  push Not at hcon
  have : clo c a i x ≤ 0 := clo_le le_rfl fun j hj =>
    mul_nonpos_of_nonneg_of_nonpos hc (by linarith [hcon j hj])
  linarith

lemma clo_sub_le (hc : 0 ≤ c) {i : Fin N} {x x' : Fin N → X d} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ j, j ≠ i → ‖x i - x j‖ - ‖x' i - x' j‖ ≤ η) : clo c a i x' - clo c a i x ≤ c * η := by
  rw [sub_le_iff_le_add]
  refine clo_le (add_nonneg (by positivity) (clo_nonneg _ _)) fun j hj => ?_
  have h1 := le_clo (c := c) (a := a) hj x
  have h2 := mul_le_mul_of_nonneg_left (h j hj) hc
  linarith

lemma norm_pair_sub (x x' : Fin N → X d) (i j : Fin N) :
    ‖x i - x j‖ - ‖x' i - x' j‖ ≤ ‖x i - x' i‖ + ‖x j - x' j‖ := by
  refine (norm_sub_norm_le _ _).trans ?_
  rw [show x i - x j - (x' i - x' j) = (x i - x' i) - (x j - x' j) by abel]
  exact norm_sub_le _ _

lemma bl_clo (hc : 0 ≤ c) (ha : 0 ≤ a) (i : Fin N) : BL (clo (d := d) c a i) := by
  have main : ∀ x x' : Fin N → X d, clo c a i x' - clo c a i x ≤ c * (2 * dist x x') := by
    intro x x'
    refine clo_sub_le hc (by positivity) fun j _ => (norm_pair_sub x x' i j).trans ?_
    have h1 := dist_le_pi_dist x x' i
    have h2 := dist_le_pi_dist x x' j
    rw [dist_eq_norm] at h1 h2
    linarith
  refine ⟨⟨(2 * c).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, c * (2 * a), fun x => ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, abs_le]
    have h1 := main x y
    have h2 := main y x
    rw [dist_comm] at h2
    constructor <;> linarith
  · rw [abs_of_nonneg (clo_nonneg _ _)]; exact clo_le_max hc ha i x

lemma clo_perm (π : Equiv.Perm (Fin N)) (i : Fin N) (x : Fin N → X d) :
    clo c a i (x ∘ π) = clo c a (π i) x := by
  unfold clo
  congr 1
  refine le_antisymm (Finset.sup_le fun j hj => ?_) (Finset.sup_le fun j hj => ?_)
  · exact Finset.le_sup (f := fun j => (c * (2 * a - ‖x (π i) - x j‖)).toNNReal)
      (Finset.mem_erase.2 ⟨fun h => Finset.ne_of_mem_erase hj (π.injective h), Finset.mem_univ _⟩)
  · have h1 : π.symm j ≠ i := fun h => Finset.ne_of_mem_erase hj (by rw [← h]; simp)
    have := Finset.le_sup (f := fun j => (c * (2 * a - ‖(x ∘ π) i - (x ∘ π) j‖)).toNNReal)
      (Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩)
    simpa using this

/-- The gradient of `c (2a - dᵢ)₊` is at most `√2 c`. -/
lemma sum_sq_clo_le (hc : 0 ≤ c) {i : Fin N} {x : Fin N → X d}
    (hx : DifferentiableAt ℝ (clo c a i) x) :
    ∑ b : Fin N × Fin d, (lineDeriv ℝ (clo c a i) x (dirP b.1 b.2)) ^ 2 ≤ 2 * c ^ 2 := by
  have h2 : (c * √2) ^ 2 = 2 * c ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [← h2]
  refine sum_sq_lineDeriv_le hx (fun b : Fin N × Fin d => dirP b.1 b.2) fun r t ht => ?_
  set v : Fin N → X d := fun k => ∑ e, r (k, e) • coord e with hv
  have e1 : ∑ b : Fin N × Fin d, r b • (dirP b.1 b.2 : Fin N → X d) = v := by
    ext1 k
    rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
    · simp [dirP, hv]
    · intro k' _ hk'; simp [dirP, hk'.symm]
    · simp
  have hnorm : ∀ k, ‖v k‖ ^ 2 = ∑ e, r (k, e) ^ 2 := by
    intro k
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    rw [hv, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single e]
    · simp
    · intro b _ hb; simp [hb.symm]
    · simp
  rw [e1]
  have h3 : clo c a i (x + t • v) - clo c a i x ≤ c * (t * (√2 * √(∑ b, r b ^ 2))) := by
    refine clo_sub_le hc (by positivity) fun j hj => (norm_pair_sub _ _ i j).trans ?_
    simp only [Pi.add_apply, Pi.smul_apply, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le]
    rw [← mul_add, ← Real.sqrt_mul (by norm_num)]
    gcongr
    refine Real.le_sqrt_of_sq_le ?_
    have h4 : ‖v i‖ ^ 2 + ‖v j‖ ^ 2 ≤ ∑ b, r b ^ 2 := by
      rw [hnorm, hnorm, Fintype.sum_prod_type]
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => ∑ e, r (k, e) ^ 2)
        (Finset.subset_univ ({i, j} : Finset (Fin N))) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
      rwa [Finset.sum_pair hj.symm] at this
    nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
  linarith

lemma gradSqP_eq_ofReal {u : (Fin N → X d) → ℝ} (x : Fin N → X d) :
    gradSqP u x = ENNReal.ofReal (∑ b : Fin N × Fin d, (lineDeriv ℝ u x (dirP b.1 b.2)) ^ 2) := by
  unfold gradSqP
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
  rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]

/-- The gradient of `Gᵢ = exp(c (2a - dᵢ)₊)`. -/
lemma gradSqP_exp_clo (hc : 0 ≤ c) {i : Fin N} {x : Fin N → X d}
    (hx : DifferentiableAt ℝ (clo c a i) x) :
    gradSqP (fun x => Real.exp (clo c a i x)) x
      ≤ if 0 < clo c a i x then ENNReal.ofReal (Real.exp (clo c a i x) ^ 2 * (2 * c ^ 2)) else 0 := by
  have e : ∀ b : Fin N × Fin d, lineDeriv ℝ (fun x => Real.exp (clo c a i x)) x (dirP b.1 b.2)
      = Real.exp (clo c a i x) * lineDeriv ℝ (clo c a i) x (dirP b.1 b.2) := by
    intro b
    have h1 := (hx.lineDifferentiableAt (v := dirP b.1 b.2)).hasLineDerivAt
    unfold HasLineDerivAt at h1
    have h2 := h1.exp
    simp only [zero_smul, add_zero] at h2
    exact h2.deriv
  rw [gradSqP_eq_ofReal]
  simp_rw [e, mul_pow, ← Finset.mul_sum]
  split_ifs with h
  · refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact sum_sq_clo_le hc hx
  · have h0 : clo c a i x = 0 := le_antisymm (not_lt.1 h) (clo_nonneg _ _)
    have h1 : ∀ b : Fin N × Fin d, lineDeriv ℝ (clo c a i) x (dirP b.1 b.2) = 0 := by
      intro b
      have h3 := (hx.lineDifferentiableAt (v := dirP b.1 b.2)).hasLineDerivAt
      have h4 : IsLocalMin (fun t : ℝ => clo c a i (x + t • dirP b.1 b.2)) 0 := by
        refine Eventually.of_forall fun t => ?_
        simp only [zero_smul, add_zero]
        rw [h0]; exact clo_nonneg _ _
      exact h4.hasDerivAt_eq_zero h3
    simp [h1]

/-! ### The suppression of close pairs -/

/-- The configurations with a pair of particles at a distance at most `a`. -/
def closeSet (d N : ℕ) (a : ℝ) : Set (Fin N → X d) := {x | ∃ i j, i ≠ j ∧ ‖x i - x j‖ ≤ a}

lemma measurableSet_closeSet (a : ℝ) : MeasurableSet (closeSet d N a) := by
  have : closeSet d N a = ⋃ i, ⋃ j, {x : Fin N → X d | i ≠ j ∧ ‖x i - x j‖ ≤ a} := by
    ext x; simp [closeSet]
  rw [this]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  by_cases h : i = j
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, true_and]
    exact measurableSet_le (by fun_prop) measurable_const

variable {q : ℕ} {s : Stat} {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞} {B : ℝ≥0∞}

/-- Weighted diagonal bounds imply exponential suppression on every smaller strip.
The outer radius and the width of the inner strip are independent. -/
theorem GC.DiagBound.suppression_strip (h : Γ.DiagBound ħ w B) (hħ : 0 < ħ) (hB : B ≠ ∞)
    {v t δ : ℝ} (hv0 : 0 < v) (hvt : v < t) (hδ : 0 < δ)
    (hm : B + ENNReal.ofReal δ ≤ infW w t) (N : ℕ) :
    ENNReal.ofReal δ * (Γ N).plaw (closeSet d N v)
      ≤ N * (Γ N).trace * B * ENNReal.ofReal (Real.exp (-((t - v) * √δ / ħ))) := by
  let a := t / 2
  have ea : 2 * a = t := by unfold a; ring
  have ha : 0 < a := by linarith
  have hgap := sub_pos.2 hvt
  set c : ℝ := √δ / (2 * ħ) with hcd
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have hc : 0 < c := by positivity
  have hcc : ħ ^ 2 * (2 * c ^ 2) = δ / 2 := by
    rw [hcd, div_pow, Real.sq_sqrt hδ.le]; field_simp
  set G : Fin N → (Fin N → X d) → ℝ := fun i x => Real.exp (clo c a i x) with hG
  have hGbl : ∀ i, BL (G i) := fun i => (bl_clo hc.le ha.le i).exp
  have hGe : EquivG G := fun π i x => by simp only [hG]; rw [clo_perm]
  have key := h N G hGbl hGe
  set μ := (Γ N).plaw with hμ
  set u : Fin N → (Fin N → X d) → ℝ≥0∞ := fun i x => ENNReal.ofReal (G i x ^ 2) with hu
  have hum : ∀ i, Measurable (u i) := fun i =>
    ((hGbl i).continuous.measurable.pow_const 2).ennreal_ofReal
  have hcm : ∀ i : Fin N, Measurable (clo (d := d) c a i) := fun i =>
    (bl_clo hc.le ha.le i).continuous.measurable
  set A : Fin N → Set (Fin N → X d) := fun i => {x | 0 < clo c a i x} with hA
  have hAm : ∀ i, MeasurableSet (A i) := fun i => measurableSet_lt measurable_const (hcm i)
  set δ₂ : ℝ≥0∞ := ENNReal.ofReal (δ / 2) with hδ₂
  have hδ2 : ENNReal.ofReal δ = δ₂ + δ₂ := by
    rw [hδ₂, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  -- lower bound
  have low : ∀ i x, (A i).indicator (fun x => u i x * (B + δ₂)) x + (A i).indicator
      (fun x => u i x * δ₂) x ≤ u i x * selfP w i x := by
    intro i x
    by_cases hx : x ∈ A i
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← mul_add, add_assoc, ← hδ2]
      gcongr
      obtain ⟨j, hj, hxj⟩ := exists_of_clo_pos hc.le hx
      calc _ ≤ infW w (2 * a) := by rw [ea]; exact hm
        _ ≤ w (x i - x j) := infW_le w hxj.le
        _ ≤ selfP w i x := Finset.single_le_sum (f := fun j => w (x i - x j))
            (fun _ _ => bot_le) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
  -- upper bound
  have i1 : (volume : Measure (Fin N → X d)).IsAddHaarMeasure := by
    rw [volume_pi]; infer_instance
  have up : ∀ i, ∀ᵐ x ∂μ, u i x * B + ENNReal.ofReal (ħ ^ 2) * gradSqP (G i) x
      ≤ (A i).indicator (fun x => u i x * (B + δ₂)) x + B := by
    intro i
    have hd : ∀ᵐ x : Fin N → X d, DifferentiableAt ℝ (clo c a i) x :=
      (bl_clo hc.le ha.le i).1.choose_spec.ae_differentiableAt
    filter_upwards [(Γ N).plaw_ac.ae_le hd] with x hx
    have h1 := gradSqP_exp_clo hc.le hx
    by_cases hxA : x ∈ A i
    · rw [ite_eq_left (show 0 < clo c a i x from hxA)] at h1
      rw [Set.indicator_of_mem hxA]
      have h2 : ENNReal.ofReal (ħ ^ 2) * gradSqP (G i) x ≤ u i x * δ₂ := by
        calc _ ≤ ENNReal.ofReal (ħ ^ 2)
              * ENNReal.ofReal (Real.exp (clo c a i x) ^ 2 * (2 * c ^ 2)) := by gcongr
          _ = _ := by
              rw [hu, hδ₂, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← hcc]
              congr 1; ring
      calc _ ≤ u i x * B + u i x * δ₂ := by gcongr
        _ = u i x * (B + δ₂) := by ring
        _ ≤ _ := le_self_add
    · rw [ite_eq_right (show ¬ 0 < clo c a i x from hxA)] at h1
      have h0 : clo c a i x = 0 := le_antisymm (not_lt.1 hxA) (clo_nonneg _ _)
      have h2 : u i x = 1 := by simp [hu, hG, h0]
      have h3 : gradSqP (G i) x = 0 := le_antisymm h1 bot_le
      rw [Set.indicator_of_notMem hxA, h2, h3]; simp
  -- the common part is finite
  set Q := ∑ i, ∫⁻ x, (A i).indicator (fun x => u i x * (B + δ₂)) x ∂μ with hQ
  have hQt : Q ≠ ∞ := by
    refine ENNReal.sum_ne_top.2 fun i _ => ?_
    obtain ⟨M, hM⟩ := (hGbl i).2
    have h1 : ∫⁻ x, (A i).indicator (fun x => u i x * (B + δ₂)) x ∂μ
        ≤ ∫⁻ _x, ENNReal.ofReal (M ^ 2) * (B + δ₂) ∂μ := by
      refine lintegral_mono fun x => (Set.indicator_le_self _ _ x).trans ?_
      simp only [hu]
      gcongr
      exact (le_abs_self _).trans (hM x)
    refine ne_top_of_le_ne_top ?_ h1
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hB, ENNReal.ofReal_ne_top⟩)) (measure_ne_top _ _)
  have h1 : Q + ∑ i, ∫⁻ x, (A i).indicator (fun x => u i x * δ₂) x ∂μ
      ≤ Q + N * ((Γ N).trace * B) := by
    calc _ = ∑ i, ∫⁻ x, (A i).indicator (fun x => u i x * (B + δ₂)) x + (A i).indicator
            (fun x => u i x * δ₂) x ∂μ := by
          rw [hQ, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_add_left (((hum i).mul_const _).indicator (hAm i))]
      _ ≤ _ := Finset.sum_le_sum fun i _ => lintegral_mono fun x => low i x
      _ ≤ _ := key
      _ ≤ ∑ i, ∫⁻ x, (A i).indicator (fun x => u i x * (B + δ₂)) x + B ∂μ :=
          Finset.sum_le_sum fun i _ => lintegral_mono_ae (up i)
      _ = _ := by
          simp_rw [lintegral_add_right _ measurable_const, lintegral_const]
          rw [Finset.sum_add_distrib, ← hQ, hμ, Comp.plaw_univ]
          simp [mul_comm]
  have h2 := (ENNReal.add_le_add_iff_left hQt).1 h1
  -- the close pairs
  have h3 : 2 * (ENNReal.ofReal (Real.exp ((t - v) * √δ / ħ)) * δ₂) * μ (closeSet d N v)
      ≤ ∑ i, ∫⁻ x, (A i).indicator (fun x => u i x * δ₂) x ∂μ := by
    rw [← lintegral_finsetSum _ fun i _ => ((hum i).mul_const _).indicator (hAm i),
      ← setLIntegral_const, ← lintegral_indicator (measurableSet_closeSet v)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ closeSet d N v
    · rw [Set.indicator_of_mem hx]
      obtain ⟨i, j, hij, hxij⟩ := hx
      have hb : ∀ k l : Fin N, l ≠ k → ‖x k - x l‖ ≤ v →
          ENNReal.ofReal (Real.exp ((t - v) * √δ / ħ)) * δ₂ ≤ (A k).indicator (fun x => u k x * δ₂) x := by
        intro k l hkl hxkl
        have h4 : c * (t - v) ≤ clo c a k x :=
          le_trans (mul_le_mul_of_nonneg_left (by linarith) hc.le) (le_clo hkl x)
        have h5 : x ∈ A k := lt_of_lt_of_le (by positivity) h4
        rw [Set.indicator_of_mem h5]
        gcongr
        simp only [hu, hG]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        calc (t - v) * √δ / ħ = (2 : ℕ) * (c * (t - v)) := by rw [hcd]; push_cast; field_simp
          _ ≤ _ := by gcongr
      calc _ = ENNReal.ofReal (Real.exp ((t - v) * √δ / ħ)) * δ₂
            + ENNReal.ofReal (Real.exp ((t - v) * √δ / ħ)) * δ₂ := by rw [mul_comm, mul_two]
        _ ≤ (A i).indicator (fun x => u i x * δ₂) x + (A j).indicator (fun x => u j x * δ₂) x :=
            add_le_add (hb i j hij.symm hxij) (hb j i hij (by rwa [norm_sub_rev]))
        _ = ∑ k ∈ ({i, j} : Finset (Fin N)), (A k).indicator (fun x => u k x * δ₂) x :=
            by rw [Finset.sum_pair hij]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · rw [Set.indicator_of_notMem hx]; exact bot_le
  have h4 := h3.trans h2
  have h5 : ENNReal.ofReal (Real.exp (-((t - v) * √δ / ħ))) * ENNReal.ofReal (Real.exp ((t - v) * √δ / ħ)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  calc ENNReal.ofReal δ * μ (closeSet d N v)
      = ENNReal.ofReal (Real.exp (-((t - v) * √δ / ħ))) *
          (2 * (ENNReal.ofReal (Real.exp ((t - v) * √δ / ħ)) * δ₂) * μ (closeSet d N v)) := by
        rw [hδ2]
        calc _ = 1 * (2 * δ₂ * μ (closeSet d N v)) := by ring
          _ = _ := by rw [← h5]; ring
    _ ≤ ENNReal.ofReal (Real.exp (-((t - v) * √δ / ħ))) * (N * ((Γ N).trace * B)) := by gcongr
    _ = _ := by ring

/-- **Exponential suppression of close pairs** (`cor:exponential_diagonal`), in one sector: if
`m(2a) ≥ B + δ`, then `δ P_N(Dₐ) ≤ N B exp(-a √δ / ħ)`. -/
theorem GC.DiagBound.suppression (h : Γ.DiagBound ħ w B) (hħ : 0 < ħ) (hB : B ≠ ∞) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hm : B + ENNReal.ofReal δ ≤ infW w (2 * a))
    (N : ℕ) :
    ENNReal.ofReal δ * (Γ N).plaw (closeSet d N a)
      ≤ N * (Γ N).trace * B * ENNReal.ofReal (Real.exp (-(a * √δ / ħ))) := by
  have h₁ := h.suppression_strip hħ hB ha (show a < 2 * a by linarith) hδ hm N
  rwa [show 2 * a - a = a by ring] at h₁

/-- **Exponential suppression of close pairs** (`cor:exponential_diagonal`) for the whole state:
`P_Γ(Dₐ) ≤ ρ(ℝ^d) B/δ · exp(-a √δ / ħ)`. -/
theorem GC.DiagBound.suppression_total (h : Γ.DiagBound ħ w B) (hħ : 0 < ħ) (hB : B ≠ ∞) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hm : B + ENNReal.ofReal δ ≤ infW w (2 * a)) :
    Γ.glaw {c | c.2 ∈ closeSet d c.1 a}
      ≤ Γ.dens Set.univ * B / ENNReal.ofReal δ * ENNReal.ofReal (Real.exp (-(a * √δ / ħ))) := by
  have hδ0 : ENNReal.ofReal δ ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hδ
  have hset : MeasurableSet {c : Cfg d | c.2 ∈ closeSet d c.1 a} := by
    have : Measurable fun c : Cfg d => c.2 ∈ closeSet d c.1 a :=
      measurable_of_mk fun K => (measurableSet_closeSet a).mem
    exact measurableSet_setOfPred.2 this
  have h1 : Γ.glaw {c | c.2 ∈ closeSet d c.1 a} = ∑' N, (Γ N).plaw (closeSet d N a) := by
    unfold GC.glaw
    rw [Measure.sum_apply _ hset]
    exact tsum_congr fun K => Measure.map_apply (measurable_mk K) hset
  rw [h1, ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.mul_le_iff_le_inv hδ0 ENNReal.ofReal_ne_top,
    ← ENNReal.tsum_mul_left, Γ.dens_univ, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun N => h.suppression hħ hB ha hδ hm N

end GCOT
