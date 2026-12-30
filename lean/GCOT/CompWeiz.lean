import GCOT.CompLim
import GCOT.Coherent

/-!
# The von Weizsäcker energy of the connected components

If `f ∈ H¹(ℝ^d)` is continuous and nonnegative, and if it vanishes on the boundaries of the disjoint open sets `U_l`, then
`∑_l ∫ |∇(1_{U_l} f)|² ≤ ∫ |∇f|²` (`weiz_components`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

variable {d : ℕ}

/-- The cutoff at the scale `n + 1`. -/
noncomputable def etaC (n : ℕ) (x : X d) : ℝ := max 0 (min 1 (2 - ‖x‖ / (n + 1)))

lemma etaC_nonneg (n : ℕ) (x : X d) : 0 ≤ etaC n x := le_max_left _ _

lemma etaC_le (n : ℕ) (x : X d) : etaC n x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma continuous_etaC (n : ℕ) : Continuous (etaC (d := d) n) := by unfold etaC; fun_prop

lemma etaC_eq_one {n : ℕ} {x : X d} (hx : ‖x‖ ≤ n + 1) : etaC n x = 1 := by
  have h1 : ‖x‖ / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hx (by positivity)
  unfold etaC
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma etaC_eq_zero {n : ℕ} {x : X d} (hx : 2 * ((n : ℝ) + 1) ≤ ‖x‖) : etaC n x = 0 := by
  have h1 : 2 ≤ ‖x‖ / ((n : ℝ) + 1) := by rw [le_div_iff₀ (by positivity)]; exact hx
  unfold etaC
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

lemma etaC_lip (n : ℕ) (x y : X d) : |etaC n x - etaC n y| ≤ ‖x - y‖ / (n + 1) := by
  unfold etaC
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  have e : 2 - ‖x‖ / ((n : ℝ) + 1) - (2 - ‖y‖ / (n + 1)) = (‖y‖ - ‖x‖) / (n + 1) := by ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  gcongr
  rw [abs_sub_comm]
  exact abs_norm_sub_norm_le x y

lemma tendsto_etaC (x : X d) : Tendsto (fun n => etaC n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (etaC_eq_one ?_).symm
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

section

variable {f : X d → ℝ} (hfc : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {ι : Type*} [Fintype ι] {U : ι → Set (X d)}
  (hUo : ∀ l, IsOpen (U l)) (hUd : Pairwise fun l m => Disjoint (U l) (U m)) (h0 : ∀ l, ∀ y ∈ frontier (U l), f y = 0)

/-- The truncated function. -/
noncomputable def cutC (f : X d → ℝ) (n : ℕ) (x : X d) : ℝ := max (f x * etaC n x - 1 / (n + 1)) 0

include hfc in
lemma continuous_cutC (n : ℕ) : Continuous (cutC f n) := by
  have := continuous_etaC (d := d) n
  unfold cutC; fun_prop

include hfc in
lemma cutF_unif (n : ℕ) : UniformContinuous fun x => f x * etaC n x := by
  refine HasCompactSupport.uniformContinuous_of_continuous ?_ (hfc.mul (continuous_etaC n))
  refine HasCompactSupport.intro (isCompact_closedBall (0 : X d) (2 * ((n : ℝ) + 1))) fun x hx => ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  rw [etaC_eq_zero hx.le, mul_zero]

lemma step_coord (k : ℕ) (c : Fin d) : ‖step k • coord c‖ = step k := by
  rw [norm_smul, Real.norm_of_nonneg (step_pos k).le]
  unfold coord; simp

omit [Fintype ι] in
include hf0 h0 hUo in
/-- The function is small where the boundary is crossed. -/
lemma cross_small (n : ℕ) {δ : ℝ} (hδ : ∀ x y : X d, dist x y < δ → dist (f x * etaC n x) (f y * etaC n y) < 1 / (n + 1))
    (l : ι) {x h : X d} (hh : ‖h‖ < δ) (hx : ¬ (x ∈ U l ↔ x + h ∈ U l)) : cutC f n x = 0 ∧ cutC f n (x + h) = 0 := by
  have hne : (segment ℝ x (x + h) ∩ frontier (U l)).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have h2 : segment ℝ x (x + h) ⊆ U l ∪ (closure (U l))ᶜ := by
      intro y hy
      by_cases h3 : y ∈ closure (U l)
      · left
        by_contra h4
        have : y ∈ segment ℝ x (x + h) ∩ frontier (U l) := ⟨hy, by rw [(hUo l).frontier_eq]; exact ⟨h3, h4⟩⟩
        rw [hcon] at this; exact this
      · exact Or.inr h3
    have h3 : (segment ℝ x (x + h) ∩ U l).Nonempty := by
      by_cases h1 : x ∈ U l
      · exact ⟨x, left_mem_segment _ _ _, h1⟩
      · exact ⟨x + h, right_mem_segment _ _ _, by tauto⟩
    have h4 := IsPreconnected.subset_left_of_subset_union (hUo l) isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) h2 h3 (convex_segment x (x + h)).isPreconnected
    exact hx ⟨fun _ => h4 (right_mem_segment _ _ _), fun _ => h4 (left_mem_segment _ _ _)⟩
  obtain ⟨y, hy, hyU⟩ := hne
  have hfy := h0 l y hyU
  have hd1 : dist x y < δ := by
    have := (segment_subset_closedBall_left (E := X d) x (x + h)) hy
    rw [Metric.mem_closedBall, dist_comm] at this
    refine this.trans_lt ?_
    rw [dist_eq_norm]; simpa using hh
  have hd2 : dist (x + h) y < δ := by
    have := (segment_subset_closedBall_right (E := X d) x (x + h)) hy
    rw [Metric.mem_closedBall, dist_comm] at this
    refine this.trans_lt ?_
    rw [dist_eq_norm]; simpa using hh
  have key : ∀ z, dist z y < δ → cutC f n z = 0 := fun z hz => by
    have h1 := hδ z y hz
    rw [hfy, zero_mul, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hf0 z) (etaC_nonneg n z))] at h1
    unfold cutC
    exact max_eq_right (by linarith)
  exact ⟨key x hd1, key _ hd2⟩

include hf0 h0 hUd hUo in
/-- The increments of the truncated functions. -/
lemma sum_incr_le (n : ℕ) {δ : ℝ} (hδ : ∀ x y : X d, dist x y < δ → dist (f x * etaC n x) (f y * etaC n y) < 1 / (n + 1))
    {x h : X d} (hh : ‖h‖ < δ) :
    ∑ l, ‖(U l).indicator (cutC f n) (x + h) - (U l).indicator (cutC f n) x‖ₑ ^ 2 ≤ ‖f (x + h) * etaC n (x + h) - f x * etaC n x‖ₑ ^ 2 := by
  classical
  have h1 : ∀ l, ¬ (x ∈ U l ∧ x + h ∈ U l) → ‖(U l).indicator (cutC f n) (x + h) - (U l).indicator (cutC f n) x‖ₑ ^ 2 = 0 := by
    intro l hl
    have h2 : (U l).indicator (cutC f n) (x + h) = 0 ∧ (U l).indicator (cutC f n) x = 0 := by
      by_cases h3 : x ∈ U l ↔ x + h ∈ U l
      · have h4 : x ∉ U l := fun h5 => hl ⟨h5, h3.1 h5⟩
        exact ⟨indicator_of_notMem (fun h5 => h4 (h3.2 h5)) _, indicator_of_notMem h4 _⟩
      · obtain ⟨a, b⟩ := cross_small hf0 hUo h0 n hδ l hh h3
        constructor
        · by_cases h5 : x + h ∈ U l
          · rw [indicator_of_mem h5, b]
          · exact indicator_of_notMem h5 _
        · by_cases h5 : x ∈ U l
          · rw [indicator_of_mem h5, a]
          · exact indicator_of_notMem h5 _
    rw [h2.1, h2.2]; simp
  by_cases h2 : ∃ l, x ∈ U l ∧ x + h ∈ U l
  · obtain ⟨l, hl1, hl2⟩ := h2
    rw [Finset.sum_eq_single l (fun m _ hm => h1 m fun hm' => (hUd hm).le_bot ⟨hm'.1, hl1⟩) (by simp)]
    rw [indicator_of_mem hl1, indicator_of_mem hl2]
    have h3 : |cutC f n (x + h) - cutC f n x| ≤ |f (x + h) * etaC n (x + h) - f x * etaC n x| := by
      unfold cutC
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (le_of_eq ?_) (by simp))
      congr 1; ring
    rw [Flow.enorm_real_sq, Flow.enorm_real_sq]
    exact ENNReal.ofReal_le_ofReal (sq_le_sq.2 h3)
  · push Not at h2
    rw [Finset.sum_eq_zero fun l _ => h1 l fun h3 => h2 l h3.1 h3.2]
    exact zero_le

include hfc hf0 hUo hUd h0 in
/-- The energies of the truncated functions. -/
lemma sum_energy_cut (n : ℕ) (c : Fin d) :
    ∑ l, (trFlow d (coord c)).energy ((U l).indicator (cutC f n)) ≤ (trFlow d (coord c)).energy fun x => f x * etaC n x := by
  have hmc := (continuous_cutC hfc n).measurable
  have h1 : Tendsto (fun k => ∑ l, (trFlow d (coord c)).quot ((U l).indicator (cutC f n)) k) atTop
      (𝓝 (∑ l, (trFlow d (coord c)).energy ((U l).indicator (cutC f n)))) :=
    tendsto_finsetSum _ fun l _ => (trFlow d (coord c)).tendsto_quot (hmc.indicator (hUo l).measurableSet)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.1 (cutF_unif hfc n) (1 / (n + 1)) (by positivity)
  refine le_of_tendsto h1 ?_
  filter_upwards [(tendsto_order.1 tendsto_step).2 δ hδ0] with k hk
  refine le_trans ?_ ((trFlow d (coord c)).quot_le_energy _ k)
  unfold Flow.quot Flow.incr
  rw [← Finset.mul_sum]
  gcongr
  rw [← lintegral_finsetSum _ fun l _ => ?_]
  · refine lintegral_mono fun x => ?_
    exact sum_incr_le hf0 hUo hUd h0 n (fun x y h => hδ h) (by rw [step_coord]; exact hk)
  · have hi := hmc.indicator (hUo l).measurableSet
    exact ((hi.comp ((trFlow d (coord c)).mp _).measurable).sub hi).eNorm.pow_const 2

/-- Young's inequality. -/
lemma young_sq (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have h1 : 0 ≤ (√δ * a - √δ⁻¹ * b) ^ 2 := sq_nonneg _
  have h2 : √δ * √δ⁻¹ = 1 := by rw [← Real.sqrt_mul hδ.le, mul_inv_cancel₀ hδ.ne', Real.sqrt_one]
  have h3 : √δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have h4 : √δ⁻¹ ^ 2 = δ⁻¹ := Real.sq_sqrt (inv_nonneg.2 hδ.le)
  have h5 : (√δ * a - √δ⁻¹ * b) ^ 2 = √δ ^ 2 * a ^ 2 + √δ⁻¹ ^ 2 * b ^ 2 - 2 * (√δ * √δ⁻¹) * (a * b) := by ring
  rw [h5, h2, h3, h4] at h1
  nlinarith

include hfc in
/-- The energy of the function with a cutoff. -/
lemma energy_cutF (n : ℕ) (c : Fin d) : (trFlow d (coord c)).energy (fun x => f x * etaC n x)
    ≤ ENNReal.ofReal (1 + 1 / (n + 1)) * (trFlow d (coord c)).energy f + ENNReal.ofReal ((1 + (n + 1)) * (1 / (n + 1)) ^ 2) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  refine iSup_le fun k => ?_
  have hm1 : Measurable fun x => ‖f ((trFlow d (coord c)).act (step k) x) - f x‖ₑ ^ 2 :=
    ((hfc.measurable.comp ((trFlow d (coord c)).mp _).measurable).sub hfc.measurable).eNorm.pow_const 2
  have hm2 : Measurable fun x => ‖f x‖ₑ ^ 2 := hfc.measurable.eNorm.pow_const 2
  have h1 : ∀ x, 4 ^ k * ‖f ((trFlow d (coord c)).act (step k) x) * etaC n ((trFlow d (coord c)).act (step k) x) - f x * etaC n x‖ₑ ^ 2
      ≤ ENNReal.ofReal (1 + 1 / (n + 1)) * (4 ^ k * ‖f ((trFlow d (coord c)).act (step k) x) - f x‖ₑ ^ 2)
        + ENNReal.ofReal ((1 + (n + 1)) * (1 / (n + 1)) ^ 2) * ‖f x‖ₑ ^ 2 := by
    intro x
    set y := (trFlow d (coord c)).act (step k) x with hy
    have hxy : ‖y - x‖ = step k := by
      have : y - x = step k • coord c := by rw [hy]; show x + step k • coord c - x = _; simp
      rw [this, step_coord]
    have e4 : (4 : ℝ≥0∞) ^ k = ENNReal.ofReal (4 ^ k) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    simp only [Flow.enorm_real_sq]
    rw [e4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := young_sq ((f y - f x) * etaC n y) (f x * (etaC n y - etaC n x)) (δ := 1 / ((n : ℝ) + 1)) (by positivity)
    have h3 : (f y - f x) * etaC n y + f x * (etaC n y - etaC n x) = f y * etaC n y - f x * etaC n x := by ring
    rw [h3, one_div, inv_inv] at h2
    have h4 : ((f y - f x) * etaC n y) ^ 2 ≤ (f y - f x) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (etaC_nonneg _ _) (etaC_le _ _))
    have h5 : 4 ^ k * (etaC n y - etaC n x) ^ 2 ≤ (1 / ((n : ℝ) + 1)) ^ 2 := by
      have a1 := etaC_lip n y x
      rw [hxy] at a1
      have a2 : (etaC n y - etaC n x) ^ 2 ≤ (step k / (n + 1)) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 a1).1]) (abs_le.1 a1).2
      calc 4 ^ k * (etaC n y - etaC n x) ^ 2 ≤ 4 ^ k * (step k / (n + 1)) ^ 2 := by gcongr
        _ = (4 ^ k * step k ^ 2) * (1 / ((n : ℝ) + 1)) ^ 2 := by ring
        _ = _ := by rw [step_sq_mul, one_mul]
    rw [one_div]
    calc 4 ^ k * (f y * etaC n y - f x * etaC n x) ^ 2
        ≤ 4 ^ k * ((1 + ((n : ℝ) + 1)⁻¹) * ((f y - f x) * etaC n y) ^ 2 + (1 + ((n : ℝ) + 1)) * (f x * (etaC n y - etaC n x)) ^ 2) := by gcongr
      _ = (1 + ((n : ℝ) + 1)⁻¹) * (4 ^ k * ((f y - f x) * etaC n y) ^ 2)
          + (1 + ((n : ℝ) + 1)) * (4 ^ k * (etaC n y - etaC n x) ^ 2) * f x ^ 2 := by ring
      _ ≤ (1 + ((n : ℝ) + 1)⁻¹) * (4 ^ k * (f y - f x) ^ 2) + (1 + ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) ^ 2 * f x ^ 2 := by gcongr
      _ = _ := by rw [one_div]
  unfold Flow.quot Flow.incr
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num))]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left ((hm1.const_mul _).const_mul _), lintegral_const_mul _ (hm1.const_mul _), lintegral_const_mul _ hm1,
    lintegral_const_mul _ hm2]
  gcongr
  exact (trFlow d (coord c)).quot_le_energy f k

include hfc hf0 hUo hUd h0 in
/-- **Cutting along the zeros does not increase the energy.** -/
theorem sum_energy_components (hf2 : ∫⁻ x, ‖f x‖ₑ ^ 2 ≠ ∞) (c : Fin d) :
    ∑ l, (trFlow d (coord c)).energy ((U l).indicator f) ≤ (trFlow d (coord c)).energy f := by
  by_cases hfin : (trFlow d (coord c)).energy f = ∞
  · rw [hfin]; exact le_top
  have hmc := fun n => (continuous_cutC hfc n).measurable
  have hcut : ∀ n x, 0 ≤ cutC f n x ∧ cutC f n x ≤ f x := fun n x => by
    refine ⟨le_max_right _ _, max_le ?_ (hf0 x)⟩
    have : f x * etaC n x ≤ f x := mul_le_of_le_one_right (hf0 x) (etaC_le n x)
    have h2 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  -- convergence in L²
  have hL : ∀ l, Tendsto (fun n => ∫⁻ x, ‖(((U l).indicator (cutC f n) x : ℝ) : ℂ) - (((U l).indicator f x : ℝ) : ℂ)‖ₑ ^ 2) atTop (𝓝 0) := by
    intro l
    have h1 : Tendsto (fun n => ∫⁻ x, ‖(((U l).indicator (cutC f n) x : ℝ) : ℂ) - (((U l).indicator f x : ℝ) : ℂ)‖ₑ ^ 2) atTop
        (𝓝 (∫⁻ _ : X d, 0)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun x => ‖f x‖ₑ ^ 2) (fun n => ?_) (fun n => ae_of_all _ fun x => ?_) hf2
        (ae_of_all _ fun x => ?_)
      · exact ((Complex.measurable_ofReal.comp ((hmc n).indicator (hUo l).measurableSet)).sub
          (Complex.measurable_ofReal.comp (hfc.measurable.indicator (hUo l).measurableSet))).eNorm.pow_const 2
      · dsimp only
        rw [← Complex.ofReal_sub, enorm_ofReal_sq, Flow.enorm_real_sq, Flow.enorm_real_sq]
        refine ENNReal.ofReal_le_ofReal (sq_le_sq.2 ?_)
        by_cases hx : x ∈ U l
        · rw [indicator_of_mem hx, indicator_of_mem hx]
          obtain ⟨a1, a2⟩ := hcut n x
          rw [abs_of_nonneg (hf0 x), abs_le]
          constructor <;> linarith [hf0 x]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
      · have h2 : Tendsto (fun n => cutC f n x) atTop (𝓝 (f x)) := by
          have a1 : Tendsto (fun n : ℕ => f x * etaC n x - 1 / ((n : ℝ) + 1)) atTop (𝓝 (f x * 1 - 0)) :=
            ((tendsto_etaC x).const_mul _).sub tendsto_one_div_add_atTop_nhds_zero_nat
          have a2 := a1.max (tendsto_const_nhds (x := (0 : ℝ)))
          rw [mul_one, sub_zero, max_eq_left (hf0 x)] at a2
          exact a2
        have h3 : Tendsto (fun n => (U l).indicator (cutC f n) x) atTop (𝓝 ((U l).indicator f x)) := by
          by_cases hx : x ∈ U l
          · simp only [indicator_of_mem hx]; exact h2
          · simp only [indicator_of_notMem hx]; exact tendsto_const_nhds
        have h4 : Tendsto (fun n => ENNReal.ofReal (((U l).indicator (cutC f n) x - (U l).indicator f x) ^ 2)) atTop (𝓝 (ENNReal.ofReal 0)) := by
          refine ENNReal.tendsto_ofReal ?_
          have := (h3.sub_const ((U l).indicator f x)).pow 2
          simpa using this
        rw [ENNReal.ofReal_zero] at h4
        refine h4.congr fun n => ?_
        rw [← Complex.ofReal_sub, enorm_ofReal_sq, Flow.enorm_real_sq]
    simpa using h1
  have hlow : ∀ l, (trFlow d (coord c)).energy ((U l).indicator f) ≤ liminf (fun n => (trFlow d (coord c)).energy ((U l).indicator (cutC f n))) atTop := by
    intro l
    have h1 := energy_le_liminf (trFlow d (coord c)) (u := fun n x => (((U l).indicator (cutC f n) x : ℝ) : ℂ)) (v := fun x => (((U l).indicator f x : ℝ) : ℂ))
      (fun n => Complex.measurable_ofReal.comp ((hmc n).indicator (hUo l).measurableSet))
      (Complex.measurable_ofReal.comp (hfc.measurable.indicator (hUo l).measurableSet)) (hL l)
    simpa only [Flow.energy_ofReal] using h1
  have hup : Tendsto (fun n : ℕ => ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) * (trFlow d (coord c)).energy f
      + ENNReal.ofReal ((1 + ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) ^ 2) * ∫⁻ x, ‖f x‖ₑ ^ 2) atTop (𝓝 ((trFlow d (coord c)).energy f)) := by
    have b1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have b2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have := ENNReal.tendsto_ofReal (b1.const_add 1)
      simpa using this
    have b3 : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 + ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 0) := by
      have c1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 ^ 2 + 0)) := (b1.pow 2).add b1
      have c2 := ENNReal.tendsto_ofReal c1
      rw [zero_pow two_ne_zero, zero_add, ENNReal.ofReal_zero] at c2
      refine c2.congr fun n => ?_
      congr 1
      field_simp
    have b4 := (ENNReal.Tendsto.mul_const b2 (Or.inl one_ne_zero) (b := (trFlow d (coord c)).energy f)).add
      (ENNReal.Tendsto.mul_const b3 (Or.inr hf2))
    simpa using b4
  classical
  have hsum : ∀ (S : Finset ι) (a : ι → ℕ → ℝ≥0∞), ∑ i ∈ S, liminf (a i) atTop ≤ liminf (fun k => ∑ i ∈ S, a i k) atTop := by
    intro S a
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      refine (add_le_add_right ih _).trans ?_
      refine (ENNReal.le_liminf_add _ _).trans (le_of_eq ?_)
      congr 1; ext1 k; rw [Finset.sum_insert hi]; rfl
  calc ∑ l, (trFlow d (coord c)).energy ((U l).indicator f)
      ≤ ∑ l, liminf (fun n => (trFlow d (coord c)).energy ((U l).indicator (cutC f n))) atTop := Finset.sum_le_sum fun l _ => hlow l
    _ ≤ liminf (fun n => ∑ l, (trFlow d (coord c)).energy ((U l).indicator (cutC f n))) atTop := hsum _ _
    _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) * (trFlow d (coord c)).energy f
      + ENNReal.ofReal ((1 + ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) ^ 2) * ∫⁻ x, ‖f x‖ₑ ^ 2) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => (sum_energy_cut hfc hf0 hUo hUd h0 n c).trans (energy_cutF hfc n c))
    _ = _ := hup.liminf_eq

include hfc hf0 hUo hUd h0 in
/-- The von Weizsäcker energy of the components. -/
theorem weiz_components (hf2 : ∫⁻ x, ‖f x‖ₑ ^ 2 ≠ ∞) : ∑ l, weiz ((U l).indicator f) ≤ weiz f := by
  unfold weiz
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun c _ => sum_energy_components hfc hf0 hUo hUd h0 hf2 c

end

end GCOT
