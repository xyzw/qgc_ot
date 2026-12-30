import GCOT.Deriv
import GCOT.Pauli
import GCOT.LocalLap

/-!
# Lower bounds by supersolutions

Let `B ≥ 0` be twice differentiable along flows `τ_c`, and let `u` be a function which vanishes where `B` does. Then
`∑_c ∫ |∂_c u|² + ∫ (∑_c ∂_c² B) / B |u|² ≥ 0`. The proof is a discrete version of the substitution `u = B g`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

namespace Flow

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} (τ : Flow Z ν)

/-- The second difference. -/
noncomputable def sdiff (B : Z → ℝ) (k : ℕ) (z : Z) : ℝ := 4 ^ k * (B (τ.act (step k) z) + B (τ.act (-step k) z) - 2 * B z)

lemma measurable_sdiff {B : Z → ℝ} (hB : Measurable B) (k : ℕ) : Measurable (τ.sdiff B k) :=
  (((hB.comp (τ.mp _).measurable).add (hB.comp (τ.mp _).measurable)).sub (hB.const_mul _)).const_mul _

lemma integrable_sq {u : Z → ℂ} (hu : Measurable u) (hu2 : ∫⁻ z, ‖u z‖ₑ ^ 2 ∂ν ≠ ∞) : Integrable (fun z => ‖u z‖ ^ 2) ν := by
  refine ⟨(hu.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hu2.lt_top
  rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma integral_act {f : Z → ℝ} (hf : Measurable f) (t : ℝ) : ∫ z, f (τ.act t z) ∂ν = ∫ z, f z ∂ν := by
  conv_rhs => rw [← (τ.mp t).map_eq]
  rw [integral_map (τ.mp t).measurable.aemeasurable hf.aestronglyMeasurable]

/-- The elementary inequality. -/
lemma elem_ineq (u u' : ℂ) {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b') :
    ‖u'‖ ^ 2 * (1 - b / b') + ‖u‖ ^ 2 * (1 - b' / b) ≤ ‖u' - u‖ ^ 2 := by
  have h1 : (‖u'‖ - ‖u‖) ^ 2 ≤ ‖u' - u‖ ^ 2 := by
    rw [← sq_abs (‖u'‖ - ‖u‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  refine le_trans ?_ h1
  have h2 : 0 ≤ (b * ‖u'‖ - b' * ‖u‖) ^ 2 / (b * b') := by positivity
  have h3 : (b * ‖u'‖ - b' * ‖u‖) ^ 2 / (b * b') = ‖u'‖ ^ 2 * (b / b') + ‖u‖ ^ 2 * (b' / b) - 2 * (‖u'‖ * ‖u‖) := by
    field_simp; ring
  rw [h3] at h2
  nlinarith

variable {u : Z → ℂ} (hu : Measurable u) (hu2 : ∫⁻ z, ‖u z‖ₑ ^ 2 ∂ν ≠ ∞) {B : Z → ℝ} (hB : Measurable B) (hB0 : ∀ z, 0 ≤ B z) {M : ℝ}
  (hM : ∀ z, B z ≤ M)
include hu hu2 hB hB0 hM

lemma barta_quot (hE : τ.energy u ≠ ∞) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    - ∫ z, τ.sdiff B k z / (B z + ε) * ‖u z‖ ^ 2 ∂ν ≤ (τ.energy u).toReal := by
  set h := step k with hh
  have hb : ∀ z, 0 < B z + ε := fun z => by linarith [hB0 z]
  have hI := integrable_sq hu hu2
  have hact : ∀ t, Measurable (τ.act t) := fun t => (τ.mp t).measurable
  have hm1 : ∀ t, Measurable fun z => (B z + ε) / (B (τ.act t z) + ε) := fun t => (hB.add_const _).div ((hB.comp (hact t)).add_const _)
  have hm1' : ∀ t, Measurable fun z => (B (τ.act t z) + ε) / (B z + ε) := fun t => ((hB.comp (hact t)).add_const _).div (hB.add_const _)
  have hr : ∀ x y, (B x + ε) / (B y + ε) ≤ (M + ε) / ε := fun x y => by
    gcongr
    · exact add_nonneg ((hB0 x).trans (hM x)) hε.le
    · exact hM x
    · linarith [hB0 y]
  have hr0 : ∀ x y, 0 ≤ (B x + ε) / (B y + ε) := fun x y => div_nonneg (hb x).le (hb y).le
  have hbd : ∀ x y, ‖1 - (B x + ε) / (B y + ε)‖ ≤ 1 + (M + ε) / ε := fun x y => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr x y, hr0 x y]
  -- integrability
  have i1 : ∀ t, Integrable (fun z => ‖u z‖ ^ 2 * (1 - (B (τ.act t z) + ε) / (B z + ε))) ν := fun t =>
    hI.mul_bdd (c := 1 + (M + ε) / ε) (measurable_const.sub (hm1' t)).aestronglyMeasurable (ae_of_all _ fun z => hbd _ _)
  have hshift : (fun z => ‖u (τ.act h z)‖ ^ 2 * (1 - (B z + ε) / (B (τ.act h z) + ε)))
      = fun z => (fun y => ‖u y‖ ^ 2 * (1 - (B (τ.act (-h) y) + ε) / (B y + ε))) (τ.act h z) := by
    ext1 z; dsimp only; rw [τ.act_neg_act]
  have i2 : Integrable (fun z => ‖u (τ.act h z)‖ ^ 2 * (1 - (B z + ε) / (B (τ.act h z) + ε))) ν := by
    rw [hshift]; exact (τ.mp h).integrable_comp_of_integrable (i1 (-h))
  have hd : Measurable fun z => u (τ.act h z) - u z := (hu.comp (hact h)).sub hu
  have hq : τ.quot u k ≠ ∞ := ne_top_of_le_ne_top hE (τ.quot_le_energy u k)
  have hinc : ∫⁻ z, ‖u (τ.act h z) - u z‖ₑ ^ 2 ∂ν ≠ ∞ := by
    intro h0
    apply hq
    unfold quot incr
    rw [h0]; exact ENNReal.mul_top (by positivity)
  have i3 := integrable_sq hd hinc
  -- the discrete identity
  have e1 : ∫ z, (‖u (τ.act h z)‖ ^ 2 * (1 - (B z + ε) / (B (τ.act h z) + ε)) + ‖u z‖ ^ 2 * (1 - (B (τ.act h z) + ε) / (B z + ε))) ∂ν
      ≤ ∫ z, ‖u (τ.act h z) - u z‖ ^ 2 ∂ν :=
    integral_mono (i2.add (i1 h)) i3 fun z => elem_ineq (u z) (u (τ.act h z)) (hb z) (hb _)
  have e2 : ∫ z, (‖u (τ.act h z)‖ ^ 2 * (1 - (B z + ε) / (B (τ.act h z) + ε)) + ‖u z‖ ^ 2 * (1 - (B (τ.act h z) + ε) / (B z + ε))) ∂ν
      = - ((1 / 4) ^ k * ∫ z, τ.sdiff B k z / (B z + ε) * ‖u z‖ ^ 2 ∂ν) := by
    have hmf : Measurable fun y => ‖u y‖ ^ 2 * (1 - (B (τ.act (-h) y) + ε) / (B y + ε)) :=
      (hu.norm.pow_const 2).mul (measurable_const.sub (hm1' (-h)))
    rw [integral_add i2 (i1 h), hshift, τ.integral_act hmf h, ← integral_add (i1 (-h)) (i1 h),
      ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    have h4 : ((1 : ℝ) / 4) ^ k * 4 ^ k = 1 := by rw [← mul_pow]; norm_num
    have hbz := (hb z).ne'
    unfold sdiff
    rw [← hh]
    have : (1 / 4 : ℝ) ^ k * (4 ^ k * (B (τ.act h z) + B (τ.act (-h) z) - 2 * B z) / (B z + ε) * ‖u z‖ ^ 2)
        = ((1 / 4 : ℝ) ^ k * 4 ^ k) * ((B (τ.act h z) + B (τ.act (-h) z) - 2 * B z) / (B z + ε) * ‖u z‖ ^ 2) := by ring
    rw [this, h4, one_mul]
    field_simp; ring
  have e3 : (τ.quot u k).toReal = 4 ^ k * ∫ z, ‖u (τ.act h z) - u z‖ ^ 2 ∂ν := by
    unfold quot incr
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (hd.norm.pow_const 2).aestronglyMeasurable]
    congr 2
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine le_trans ?_ (ENNReal.toReal_mono hE (τ.quot_le_energy u k))
  rw [e3]
  have h4 : (4 : ℝ) ^ k * (1 / 4) ^ k = 1 := by rw [← mul_pow]; norm_num
  have e4 := e2 ▸ e1
  have := mul_le_mul_of_nonneg_left e4 (by positivity : (0 : ℝ) ≤ 4 ^ k)
  refine le_trans (le_of_eq ?_) this
  rw [mul_neg, ← mul_assoc, h4, one_mul]

/-- The limit of small steps. -/
lemma barta_eps (hE : τ.energy u ≠ ∞) {C : ℝ} {D : Z → ℝ} (hC : ∀ k z, |τ.sdiff B k z| ≤ C) (hD : ∀ z, Tendsto (fun k => τ.sdiff B k z) atTop (𝓝 (D z)))
    {ε : ℝ} (hε : 0 < ε) : - ∫ z, D z / (B z + ε) * ‖u z‖ ^ 2 ∂ν ≤ (τ.energy u).toReal := by
  have hb : ∀ z, 0 < B z + ε := fun z => by linarith [hB0 z]
  have hI := integrable_sq hu hu2
  have h1 : Tendsto (fun k => ∫ z, τ.sdiff B k z / (B z + ε) * ‖u z‖ ^ 2 ∂ν) atTop (𝓝 (∫ z, D z / (B z + ε) * ‖u z‖ ^ 2 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => C / ε * ‖u z‖ ^ 2) (fun k => ?_) (hI.const_mul _) (fun k => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ((hD z).div_const _).mul_const _)
    · exact (((τ.measurable_sdiff hB k).div (hB.add_const _)).mul (hu.norm.pow_const 2)).aestronglyMeasurable
    · rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), abs_of_pos (hb z)]
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC k z)
      gcongr
      · exact hC k z
      · linarith [hB0 z]
  exact le_of_tendsto h1.neg (Eventually.of_forall fun k => τ.barta_quot hu hu2 hB hB0 hM hE hε k)

end Flow

/-- **Lower bounds by supersolutions.** -/
theorem barta {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {A : Type*} [Fintype A] (τ : A → Flow Z ν) {u : Z → ℂ} (hu : Measurable u)
    (hu2 : ∫⁻ z, ‖u z‖ₑ ^ 2 ∂ν ≠ ∞) (hE : ∑ c, (τ c).energy u ≠ ∞) {B : Z → ℝ} (hB : Measurable B) (hB0 : ∀ z, 0 ≤ B z) {M C : ℝ} (hM : ∀ z, B z ≤ M)
    {D : A → Z → ℝ} (hC : ∀ c k z, |(τ c).sdiff B k z| ≤ C) (hD : ∀ c z, Tendsto (fun k => (τ c).sdiff B k z) atTop (𝓝 (D c z)))
    (h0 : ∀ᵐ z ∂ν, u z ≠ 0 → B z ≠ 0) (hF : ∫⁻ z, ENNReal.ofReal ((∑ c, D c z) / B z) * ‖u z‖ₑ ^ 2 ∂ν ≠ ∞) :
    Integrable (fun z => (∑ c, D c z) / B z * ‖u z‖ ^ 2) ν ∧
      0 ≤ (∑ c, (τ c).energy u).toReal + ∫ z, (∑ c, D c z) / B z * ‖u z‖ ^ 2 ∂ν := by
  have hI := Flow.integrable_sq hu hu2
  have hDm : ∀ c, Measurable (D c) := fun c => measurable_of_tendsto_metrizable (fun k => (τ c).measurable_sdiff hB k) (tendsto_pi_nhds.2 (hD c))
  set S : Z → ℝ := fun z => ∑ c, D c z with hS
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun c _ => hDm c
  have hC' : ∀ c z, |D c z| ≤ C := fun c z => le_of_tendsto (hD c z).abs (Eventually.of_forall fun k => hC c k z)
  set E := (∑ c, (τ c).energy u).toReal with hEdef
  have hEc : ∀ c, (τ c).energy u ≠ ∞ := fun c => ne_top_of_le_ne_top hE (Finset.single_le_sum (f := fun c => (τ c).energy u) (fun _ _ => zero_le) (Finset.mem_univ c))
  have hm : ∀ ε : ℝ, Measurable fun z => S z / (B z + ε) * ‖u z‖ ^ 2 := fun ε => (hSm.div (hB.add_const _)).mul (hu.norm.pow_const 2)
  -- the sum of the inequalities
  have key : ∀ ε : ℝ, 0 < ε → Integrable (fun z => S z / (B z + ε) * ‖u z‖ ^ 2) ν ∧ - ∫ z, S z / (B z + ε) * ‖u z‖ ^ 2 ∂ν ≤ E := fun ε hε => by
    have hi : ∀ c, Integrable (fun z => D c z / (B z + ε) * ‖u z‖ ^ 2) ν := fun c => by
      refine (hI.const_mul (C / ε)).mono' (((hDm c).div (hB.add_const _)).mul (hu.norm.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      have hbz : 0 < B z + ε := by linarith [hB0 z]
      rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), abs_of_pos hbz]
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC' c z)
      gcongr
      · exact hC' c z
      · linarith [hB0 z]
    have e : (fun z => S z / (B z + ε) * ‖u z‖ ^ 2) = fun z => ∑ c, D c z / (B z + ε) * ‖u z‖ ^ 2 := by
      ext1 z; rw [hS]; dsimp only; rw [Finset.sum_div, Finset.sum_mul]
    rw [e]
    refine ⟨integrable_finsetSum _ fun c _ => hi c, ?_⟩
    rw [integral_finsetSum _ fun c _ => hi c, ← Finset.sum_neg_distrib, hEdef, ENNReal.toReal_sum fun c _ => hEc c]
    exact Finset.sum_le_sum fun c _ => (τ c).barta_eps hu hu2 hB hB0 hM (hEc c) (hC c) (hD c) hε
  -- the negative part
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have he0 : ∀ n, 0 < e n := fun n => by rw [he]; positivity
  have hel : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : ∀ z, (u z ≠ 0 → B z ≠ 0) → Tendsto (fun n => S z / (B z + e n) * ‖u z‖ ^ 2) atTop (𝓝 (S z / B z * ‖u z‖ ^ 2)) := fun z hz => by
    by_cases huz : u z = 0
    · simp [huz]
    · have h1 : Tendsto (fun n => B z + e n) atTop (𝓝 (B z)) := by simpa using hel.const_add (B z)
      exact (tendsto_const_nhds.div h1 (hz huz)).mul_const _
  have hdom : ∀ n z, |S z / (B z + e n) * ‖u z‖ ^ 2| ≤ |S z / B z * ‖u z‖ ^ 2| ∨ B z = 0 := fun n z => by
    by_cases hz : B z = 0
    · exact Or.inr hz
    · left
      have hbz : 0 < B z := lt_of_le_of_ne (hB0 z) (Ne.symm hz)
      rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hbz, abs_of_pos (add_pos hbz (he0 n))]
      gcongr
      linarith [he0 n]
  have hFm : Measurable fun z => S z / B z * ‖u z‖ ^ 2 := (hSm.div hB).mul (hu.norm.pow_const 2)
  have hpos : ∫⁻ z, ENNReal.ofReal (S z / B z * ‖u z‖ ^ 2) ∂ν ≠ ∞ := by
    refine ne_of_eq_of_ne (lintegral_congr fun z => ?_) hF
    rw [ENNReal.ofReal_mul' (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hneg : ∫⁻ z, ENNReal.ofReal (-(S z / B z * ‖u z‖ ^ 2)) ∂ν ≤ ENNReal.ofReal E + ∫⁻ z, ENNReal.ofReal (S z / B z * ‖u z‖ ^ 2) ∂ν := by
    have hn : ∀ n, ∫⁻ z, ENNReal.ofReal (-(S z / (B z + e n) * ‖u z‖ ^ 2)) ∂ν ≤ ENNReal.ofReal E + ∫⁻ z, ENNReal.ofReal (S z / B z * ‖u z‖ ^ 2) ∂ν := fun n => by
      obtain ⟨k1, k2⟩ := key (e n) (he0 n)
      have a1 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part k1
      have p1 : ∫⁻ z, ENNReal.ofReal (S z / (B z + e n) * ‖u z‖ ^ 2) ∂ν ≤ ∫⁻ z, ENNReal.ofReal (S z / B z * ‖u z‖ ^ 2) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [h0] with z hz
        by_cases huz : u z = 0
        · simp [huz]
        have hbz : 0 < B z := lt_of_le_of_ne (hB0 z) (Ne.symm (hz huz))
        by_cases hs : 0 ≤ S z
        · refine ENNReal.ofReal_le_ofReal ?_
          gcongr
          linarith [he0 n]
        · rw [ENNReal.ofReal_of_nonpos]
          · exact zero_le
          · exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (not_le.1 hs).le (by linarith [he0 n])) (sq_nonneg _)
      have f1 : ∫⁻ z, ENNReal.ofReal (S z / (B z + e n) * ‖u z‖ ^ 2) ∂ν ≠ ∞ := ne_top_of_le_ne_top hpos p1
      have f2 : ∫⁻ z, ENNReal.ofReal (-(S z / (B z + e n) * ‖u z‖ ^ 2)) ∂ν ≠ ∞ := (Integrable.lintegral_lt_top k1.neg).ne
      have a2 : (∫⁻ z, ENNReal.ofReal (-(S z / (B z + e n) * ‖u z‖ ^ 2)) ∂ν).toReal
          ≤ E + (∫⁻ z, ENNReal.ofReal (S z / (B z + e n) * ‖u z‖ ^ 2) ∂ν).toReal := by linarith
      calc _ = ENNReal.ofReal (∫⁻ z, ENNReal.ofReal (-(S z / (B z + e n) * ‖u z‖ ^ 2)) ∂ν).toReal := (ENNReal.ofReal_toReal f2).symm
        _ ≤ ENNReal.ofReal (E + (∫⁻ z, ENNReal.ofReal (S z / (B z + e n) * ‖u z‖ ^ 2) ∂ν).toReal) := ENNReal.ofReal_le_ofReal a2
        _ ≤ _ := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal f1]
          gcongr
    have hfat : ∫⁻ z, ENNReal.ofReal (-(S z / B z * ‖u z‖ ^ 2)) ∂ν ≤ liminf (fun n => ∫⁻ z, ENNReal.ofReal (-(S z / (B z + e n) * ‖u z‖ ^ 2)) ∂ν) atTop := by
      refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le fun n => (hm (e n)).neg.ennreal_ofReal)
      filter_upwards [h0] with z hz
      exact (ENNReal.tendsto_ofReal (hlim z hz).neg).liminf_eq.ge
    exact hfat.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨n, hn'⟩ := hb.exists
      exact hn'.trans (hn n))
  have hint : Integrable (fun z => S z / B z * ‖u z‖ ^ 2) ν := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : ∀ z, ‖S z / B z * ‖u z‖ ^ 2‖ₑ = ENNReal.ofReal (S z / B z * ‖u z‖ ^ 2) + ENNReal.ofReal (-(S z / B z * ‖u z‖ ^ 2)) := fun z => by
      rcases le_total 0 (S z / B z * ‖u z‖ ^ 2) with h | h
      · rw [Real.eNorm_eq_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero]
      · rw [← eNorm_neg, Real.eNorm_eq_ofReal (neg_nonneg.2 h), ENNReal.ofReal_of_nonpos h, zero_add]
    simp_rw [this]
    rw [lintegral_add_left hFm.ennreal_ofReal]
    exact ENNReal.add_lt_top.2 ⟨hpos.lt_top, hneg.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hpos.lt_top⟩)⟩
  refine ⟨hint, ?_⟩
  have hl : Tendsto (fun n => ∫ z, S z / (B z + e n) * ‖u z‖ ^ 2 ∂ν) atTop (𝓝 (∫ z, S z / B z * ‖u z‖ ^ 2 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |S z / B z * ‖u z‖ ^ 2|) (fun n => (hm _).aestronglyMeasurable) hint.abs
      (fun n => ?_) ?_
    · filter_upwards [h0] with z hz
      rcases hdom n z with h | h
      · exact h
      · have : u z = 0 := by by_contra hc; exact hz hc h
        simp [this]
    · filter_upwards [h0] with z hz using hlim z hz
  have := le_of_tendsto hl.neg (Eventually.of_forall fun n => (key (e n) (he0 n)).2)
  linarith

end GCOT
