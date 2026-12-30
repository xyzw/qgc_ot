import GCOT.QuasiFree
import GCOT.Hardy
import GCOT.PosType
import Mathlib.Probability.CDF

/-!
# Orbitals with a prescribed density

For `√ρ ∈ H¹(ℝ^d)`, the functions `√(ρ/N) exp(2πi a F(x₁))`, where `F` is the distribution function of the first coordinate, are orthogonal and have a
finite kinetic energy. This gives a fermionic state of density `ρ` and of finite energy.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### The distribution function -/

section cdf

variable (P : Measure ℝ) [IsProbabilityMeasure P] (hc : Continuous (cdf P))
include hc

/-- The distribution function maps the law to the uniform measure. -/
lemma map_cdf : P.map (cdf P) = volume.restrict (Icc (0 : ℝ) 1) := by
  have hm : Measurable (cdf P) := hc.measurable
  refine Measure.ext_of_Iic _ _ fun u => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  by_cases hu0 : u < 0
  · have e1 : cdf P ⁻¹' Iic u = ∅ := by
      ext s; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]; exact hu0.trans_le (cdf_nonneg P s)
    have e2 : Iic u ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, -⟩; linarith
    rw [e1, e2]; simp
  by_cases hu1 : 1 ≤ u
  · have e1 : cdf P ⁻¹' Iic u = univ := by
      ext s; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]; exact (cdf_le_one P s).trans hu1
    have e2 : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 1 := inter_eq_right.2 fun s hs => hs.2.trans hu1
    rw [e1, e2, measure_univ]; simp
  push Not at hu0 hu1
  have e2 : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 u := by
    ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [e2, Real.volume_Icc, sub_zero]
  set A := cdf P ⁻¹' Iic u with hA
  rcases A.eq_empty_or_nonempty with h0 | h0
  · have h1 : u ≤ 0 := by
      refine ge_of_tendsto (tendsto_cdf_atBot P) (Eventually.of_forall fun s => ?_)
      by_contra h
      have : s ∈ A := (not_le.1 h).le
      rw [h0] at this; exact this
    rw [h0, measure_empty, ENNReal.ofReal_of_nonpos h1]
  · have hcl : IsClosed A := isClosed_Iic.preimage hc
    have hbd : BddAbove A := by
      obtain ⟨s, hs⟩ := ((tendsto_order.1 (tendsto_cdf_atTop P)).1 u hu1).exists
      refine ⟨s, fun r hr => ?_⟩
      by_contra h
      have h1 : cdf P s ≤ cdf P r := monotone_cdf P (not_le.1 h).le
      have h2 : cdf P r ≤ u := hr
      linarith
    set s₀ := sSup A with hs₀
    have hs : s₀ ∈ A := hcl.csSup_mem h0 hbd
    have e3 : A = Iic s₀ := by
      ext r; constructor
      · exact fun hr => le_csSup hbd hr
      · exact fun hr => (monotone_cdf P hr).trans hs
    have e4 : cdf P s₀ = u := by
      refine le_antisymm hs ?_
      by_contra h
      have h1 := hc.continuousAt (x := s₀) |>.eventually_lt_const (not_le.1 h)
      obtain ⟨r, hr1, hr2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] s₀, cdf P r < u ∧ r ∈ Ioi s₀).exists
      exact absurd (le_csSup hbd (show r ∈ A from le_of_lt hr1)) (not_le.2 hr2)
    rw [e3, ← ofReal_cdf, e4]

/-- The orthogonality of the phases. -/
lemma integral_phase {m : ℤ} (hm : m ≠ 0) : ∫ s, Complex.exp (2 * Real.pi * m * Complex.I * (cdf P s : ℝ)) ∂P = 0 := by
  have hf : Continuous fun u : ℝ => Complex.exp (2 * Real.pi * m * Complex.I * (u : ℂ)) := by fun_prop
  have h1 : ∫ s, Complex.exp (2 * Real.pi * m * Complex.I * (cdf P s : ℝ)) ∂P
      = ∫ u, Complex.exp (2 * Real.pi * m * Complex.I * (u : ℂ)) ∂(P.map (cdf P)) :=
    (integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable).symm
  have hc0 : (2 * Real.pi * m * Complex.I : ℂ) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, h2]
  rw [h1, map_cdf P hc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_exp_mul_complex hc0]
  have h3 : Complex.exp (2 * Real.pi * m * Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_one, mul_one, Complex.exp_eq_one_iff]
    exact ⟨m, by ring⟩
  rw [h3]; simp

end cdf

variable {d : ℕ} [NeZero d]

/-- The mass in a strip. -/
lemma strip_le {f : X d → ℝ} (hf : Measurable f) (hfin : ∫⁻ x, ‖f x‖ₑ ^ 2 ≠ ∞) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ x in {x : X d | a < x 0 ∧ x 0 < b}, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (b - a) * (2 * ((∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * gradE f ^ (1 / 2 : ℝ))) := by
  set I := ∫⁻ x, ‖f x‖ₑ ^ 2 with hI
  have hm3 : Measurable fun x => ‖f x‖ₑ ^ 2 := hf.eNorm.pow_const 2
  have hfe : ∀ x, ‖f x ^ 2‖ₑ = ‖f x‖ₑ ^ 2 := fun x => eNorm_pow _ _
  have hfi : Integrable fun x => f x ^ 2 := ⟨(hf.pow_const 2).aestronglyMeasurable, by
    unfold HasFiniteIntegral; simp_rw [hfe]; exact hfin.lt_top⟩
  have hx0 : Measurable fun x : X d => x 0 := by fun_prop
  -- the estimate at a fixed step
  have key : ∀ k : ℕ, ∫⁻ x in {x : X d | a < x 0 ∧ x 0 ≤ b - step k}, ‖f x‖ₑ ^ 2
      ≤ ENNReal.ofReal (b - a) * (2 * (I ^ (1 / 2 : ℝ) * gradE f ^ (1 / 2 : ℝ))) := fun k => by
    have hk := step_pos k
    set e : X d := step k • coord 0 with he
    have he0 : ∀ x : X d, (x + e) 0 = x 0 + step k := fun x => by rw [he]; simp
    set z : X d → ℝ := fun x => max 0 (min (x 0 - a) (b - a)) with hz
    have hzm : Measurable z := measurable_const.max ((hx0.sub_const a).min measurable_const)
    have hzb : ∀ x, ‖z (x + e)‖ ≤ b - a := fun x => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le (by linarith) (min_le_right _ _)
    obtain ⟨i1, i2⟩ := sum_by_parts hfi (E := fun x => z (x + e)) (hzm.comp (measurable_id.add_const e)) hzb e
    have hsub : ∀ x : X d, x - e + e = x := fun x => sub_add_cancel x e
    simp only [hsub] at i1 i2
    have hmono : ∀ x, 0 ≤ z (x + e) - z x := fun x => by
      rw [hz]; simp only [he0]
      exact sub_nonneg.2 (max_le_max le_rfl (min_le_min (by linarith) le_rfl))
    have hin : ∀ x : X d, a < x 0 → x 0 ≤ b - step k → z (x + e) - z x = step k := fun x h1 h2 => by
      rw [hz]; simp only [he0]
      rw [min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    have h1 : ENNReal.ofReal (step k) * ∫⁻ x in {x : X d | a < x 0 ∧ x 0 ≤ b - step k}, ‖f x‖ₑ ^ 2
        ≤ ENNReal.ofReal (∫ x, f x ^ 2 * (z (x + e) - z x)) := by
      have hS : MeasurableSet {x : X d | a < x 0 ∧ x 0 ≤ b - step k} :=
        (measurableSet_lt measurable_const hx0).inter (measurableSet_le hx0 measurable_const)
      rw [ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hmono x)), ← lintegral_const_mul _ hm3,
        ← lintegral_indicator hS]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ {x : X d | a < x 0 ∧ x 0 ≤ b - step k}
      · rw [indicator_of_mem hx, hin x hx.1 hx.2, ENNReal.ofReal_mul (sq_nonneg _), Flow.enorm_real_sq, mul_comm]
      · rw [indicator_of_notMem hx]; exact zero_le
    have h2 := (h1.trans i2).trans (mul_le_mul_right (lintegral_sq_sub_le hf 0 (step k)) _)
    have h3 : (transFlow (coord (0 : Fin d))).incr f (step k) ≤ ENNReal.ofReal (step k ^ 2) * gradE f := by
      have h3 : (transFlow (coord (0 : Fin d))).quot f k ≤ gradE f :=
        ((transFlow (coord 0)).quot_le_energy f k).trans
          (Finset.single_le_sum (f := fun i => (transFlow (coord i)).energy f) (fun _ _ => bot_le) (Finset.mem_univ 0))
      have h4 : ENNReal.ofReal (step k ^ 2) * 4 ^ k = 1 := by
        have : (4 : ℝ≥0∞) ^ k = ENNReal.ofReal (4 ^ k) := by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
        rw [this, ← ENNReal.ofReal_mul (by positivity), mul_comm, step_sq_mul, ENNReal.ofReal_one]
      calc _ = ENNReal.ofReal (step k ^ 2) * (transFlow (coord (0 : Fin d))).quot f k := by unfold Flow.quot; rw [← mul_assoc, h4, one_mul]
        _ ≤ _ := by gcongr
    have h5 : (transFlow (coord (0 : Fin d))).incr f (step k) ^ (1 / 2 : ℝ) * (4 * I) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (step k) * (2 * (I ^ (1 / 2 : ℝ) * gradE f ^ (1 / 2 : ℝ))) := by
      calc _ ≤ (ENNReal.ofReal (step k ^ 2) * gradE f) ^ (1 / 2 : ℝ) * (4 * I) ^ (1 / 2 : ℝ) := by gcongr
        _ = _ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
            have h5 : (step k ^ 2 : ℝ) ^ (1 / 2 : ℝ) = step k := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hk.le]
            have h6 : (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 := by
              have : (4 : ℝ≥0∞) = 2 ^ (2 : ℝ) := by norm_num
              rw [this, ← ENNReal.rpow_mul]; norm_num
            rw [h5, h6]; ring
    have h6 := h2.trans (mul_le_mul_right h5 _)
    rw [mul_left_comm] at h6
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top).1 h6
  -- the limit
  have hU : {x : X d | a < x 0 ∧ x 0 < b} = ⋃ k : ℕ, {x : X d | a < x 0 ∧ x 0 ≤ b - step k} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨k, hk⟩ := ((tendsto_order.1 tendsto_step).2 (b - x 0) (by linarith)).exists
      exact ⟨k, h1, by linarith⟩
    · rintro ⟨k, h1, h2⟩
      exact ⟨h1, by linarith [step_pos k]⟩
  have hmo : Monotone fun k : ℕ => {x : X d | a < x 0 ∧ x 0 ≤ b - step k} := fun k l hkl x hx =>
    ⟨hx.1, hx.2.trans (by
      have : step l ≤ step k := by unfold step; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkl
      linarith)⟩
  rw [hU, setLIntegral_iUnion_of_directed _ hmo.directed_le]
  exact iSup_le key

/-- The distribution function of the first coordinate is Lipschitz. -/
lemma exists_cdf {f : X d → ℝ} (hf : Measurable f) (hfin : ∫⁻ x, ‖f x‖ₑ ^ 2 ≠ ∞) (h0 : ∫⁻ x, ‖f x‖ₑ ^ 2 ≠ 0) (hg : gradE f ≠ ∞) :
    ∃ (F : ℝ → ℝ) (K : ℝ≥0), LipschitzWith K F ∧
      ∀ m : ℤ, m ≠ 0 → ∫ x, ((f x ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * m * Complex.I * (F (x 0) : ℝ)) = 0 := by
  set I := ∫⁻ x, ‖f x‖ₑ ^ 2 with hI
  have hx0 : Measurable fun x : X d => x 0 := by fun_prop
  have hm3 : Measurable fun x => ‖f x‖ₑ ^ 2 := hf.eNorm.pow_const 2
  set ρ : Measure (X d) := volume.withDensity fun x => ‖f x‖ₑ ^ 2 with hρ
  set P : Measure ℝ := I⁻¹ • ρ.map fun x => x 0 with hP
  have hρA : ∀ A : Set ℝ, MeasurableSet A → P A = I⁻¹ * ∫⁻ x in {x : X d | x 0 ∈ A}, ‖f x‖ₑ ^ 2 := fun A hA => by
    rw [hP, smul_apply, smul_eq_mul, Measure.map_apply hx0 hA, hρ, withDensity_apply _ (hx0 hA)]; rfl
  have : IsProbabilityMeasure P := ⟨by
    rw [hρA univ MeasurableSet.univ]; simp only [mem_univ, ofPred_true]
    rw [Measure.restrict_univ, ENNReal.inv_mul_cancel h0 hfin]⟩
  set C : ℝ≥0∞ := I⁻¹ * (2 * (I ^ (1 / 2 : ℝ) * gradE f ^ (1 / 2 : ℝ))) with hC
  have hCt : C ≠ ∞ := by
    have h1 : I⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
    have h2 : I ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
    have h3 : gradE f ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hg
    finiteness
  have hst : ∀ a b : ℝ, a ≤ b → P (Ioo a b) ≤ ENNReal.ofReal (b - a) * C := fun a b hab => by
    rw [hρA _ measurableSet_Ioo, hC, mul_left_comm]
    exact mul_le_mul_right (strip_le hf hfin hab) _
  have hst2 : ∀ a b : ℝ, a ≤ b → P (Ioc a b) ≤ ENNReal.ofReal (b - a) * C := fun a b hab => by
    have hl : Tendsto (fun k : ℕ => ENNReal.ofReal (b + step k - a) * C) atTop (𝓝 (ENNReal.ofReal (b - a) * C)) := by
      refine ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp ?_) (Or.inr hCt)
      have := (tendsto_step.const_add b).sub_const a
      rwa [add_zero] at this
    refine ge_of_tendsto hl (Eventually.of_forall fun k => ?_)
    have hk := step_pos k
    exact (measure_mono (show Ioc a b ⊆ Ioo a (b + step k) from fun s hs => ⟨hs.1, by linarith [hs.2]⟩)).trans (hst a (b + step k) (by linarith))
  have hLip : LipschitzWith C.toNNReal (cdf P) := by
    refine LipschitzWith.of_le_add_mul _ fun a b => ?_
    rcases le_total a b with h | h
    · have : cdf P a ≤ cdf P b := monotone_cdf P h
      have := mul_nonneg (NNReal.coe_nonneg C.toNNReal) (dist_nonneg (x := a) (y := b))
      linarith
    · have h1 : ENNReal.ofReal (cdf P a) ≤ ENNReal.ofReal (cdf P b) + ENNReal.ofReal (a - b) * C := by
        rw [ofReal_cdf, ofReal_cdf]
        calc P (Iic a) ≤ P (Iic b ∪ Ioc b a) := measure_mono fun s hs => by
              by_cases hb : s ≤ b
              · exact Or.inl hb
              · exact Or.inr ⟨not_le.1 hb, hs⟩
          _ ≤ P (Iic b) + P (Ioc b a) := measure_union_le _ _
          _ ≤ _ := by gcongr; exact hst2 b a h
      have h2 : ENNReal.ofReal (a - b) * C = ENNReal.ofReal (C.toNNReal * (a - b)) := by
        rw [mul_comm, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hCt]
      have h3 : 0 ≤ (C.toNNReal : ℝ) * (a - b) := mul_nonneg (NNReal.coe_nonneg _) (by linarith)
      rw [h2, ← ENNReal.ofReal_add (cdf_nonneg P b) h3, ENNReal.ofReal_le_ofReal_iff (add_nonneg (cdf_nonneg P b) h3)] at h1
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; exact h1
  refine ⟨cdf P, C.toNNReal, hLip, fun m hm => ?_⟩
  have h1 := integral_phase P hLip.continuous hm
  have hgc : Continuous fun s : ℝ => Complex.exp (2 * Real.pi * m * Complex.I * (cdf P s : ℝ)) := by
    have := hLip.continuous; fun_prop
  rw [hP] at h1
  simp only [integral_smul_measure] at h1
  rw [← hP, integral_map hx0.aemeasurable hgc.aestronglyMeasurable] at h1
  have h2 : (I⁻¹).toReal ≠ 0 := (ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hfin) (ENNReal.inv_ne_top.2 h0)).ne'
  have h3 := (smul_eq_zero.1 h1).resolve_left h2
  rw [hρ, integral_withDensity_eq_integral_toReal_smul hm3 (ae_of_all _ fun x => by finiteness)] at h3
  rw [← h3]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [Flow.enorm_real_sq, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]

variable {q : ℕ} {ρ : Measure (X d)} {f : X d → ℝ}

lemma lintegral_spin (σ₀ : Fin q) {g : X d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, (if p.2 = σ₀ then g p.1 else 0) ∂(ptMeas d q) = ∫⁻ x, g x := by
  have hm : Measurable fun p : Pt d q => if p.2 = σ₀ then g p.1 else 0 :=
    Measurable.ite (measurable_snd (measurableSet_singleton σ₀)) (hg.comp measurable_fst) measurable_const
  rw [lintegral_ptMeas hm]
  exact lintegral_congr fun x => by simp

lemma integral_spin (σ₀ : Fin q) {g : X d → ℂ} (hg : Integrable g) : ∫ p, (if p.2 = σ₀ then g p.1 else 0) ∂(ptMeas d q) = ∫ x, g x := by
  have hm : AEStronglyMeasurable (fun p : Pt d q => if p.2 = σ₀ then g p.1 else 0) (ptMeas d q) := by
    have h1 : AEStronglyMeasurable (fun p : Pt d q => g p.1) (ptMeas d q) := hg.aestronglyMeasurable.comp_fst
    have h2 := h1.indicator (measurable_snd (measurableSet_singleton σ₀))
    refine h2.congr (ae_of_all _ fun p => ?_)
    dsimp only
    by_cases h : p.2 = σ₀
    · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' {σ₀} from h), ite_eq_left h]
    · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' {σ₀} from h), ite_eq_right h]
  have hi : Integrable (fun p : Pt d q => if p.2 = σ₀ then g p.1 else 0) (ptMeas d q) := by
    unfold ptMeas at hm ⊢
    rw [integrable_prod_iff' hm]
    refine ⟨ae_of_all _ fun s => ?_, Integrable.of_finite⟩
    by_cases h : s = σ₀
    · simpa [h] using hg
    · simp [h]
  unfold ptMeas at hi ⊢
  rw [integral_prod_symm _ hi, integral_fintype Integrable.of_finite, Finset.sum_eq_single σ₀]
  · simp
  · intro s _ hs; simp [hs]
  · simp

lemma integrable_phase {f : X d → ℝ} (hf : Measurable f) (h2 : ∫⁻ x, ‖f x‖ₑ ^ 2 ≠ ∞) {F : ℝ → ℝ} (hF : Measurable F) (m : ℤ) :
    Integrable fun x : X d => ((f x ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * m * Complex.I * (F (x 0) : ℝ)) := by
  have h3 : ∀ x, ‖f x ^ 2‖ₑ = ‖f x‖ₑ ^ 2 := fun x => by
    rw [← ofReal_norm, ← ofReal_norm, norm_pow, ENNReal.ofReal_pow (norm_nonneg _)]
  have hfi : HasFiniteIntegral (fun x => f x ^ 2) volume := by
    unfold HasFiniteIntegral
    rw [lintegral_congr h3]
    exact lt_top_iff_ne_top.2 h2
  have h4 : Integrable (fun x => f x ^ 2) volume := ⟨(hf.pow_const 2).aestronglyMeasurable, hfi⟩
  have h5 : Integrable (fun x => ((f x ^ 2 : ℝ) : ℂ)) volume := h4.ofReal
  refine h5.mul_bdd (c := 1) ?_ (ae_of_all _ fun x => ?_)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · rw [Complex.norm_exp]; simp

set_option maxHeartbeats 1000000 in
/-- **A fermionic state with a given density and a finite energy.** -/
theorem exists_fermion (h : SqrtDens f ρ) (σ₀ : Fin q) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w ρ ρ ≠ ∞) :
    ∃ Γ : GC d q .fermion, Γ.tot = 1 ∧ Γ.dens = ρ ∧ Γ.kinetic ≠ ∞ ∧ Γ.cost w ≤ dirD w ρ ρ := by
  have hf := h.meas
  have hden : ∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂ρ = ∫⁻ x, φ x * ‖f x‖ₑ ^ 2 := fun φ hφ => by
    rw [h.dens, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hφ]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, Flow.enorm_real_sq]; rw [mul_comm]
  by_cases h0 : ∫⁻ x, ‖f x‖ₑ ^ 2 = 0
  · -- the vacuum
    obtain ⟨Γ, a1, a2, a3, a4⟩ := exists_quasiFree' (d := d) (q := q) (k := 0) (v := fun a _ => a.elim0) (fun a => a.elim0) (fun a => a.elim0)
      (fun a => a.elim0) hw hwe fun a => a.elim0
    refine ⟨Γ, a1, Comp.measure_ext_lintegral fun φ hφ => ?_, ne_top_of_le_ne_top ENNReal.zero_ne_top (by simpa using a3), a4.trans (by simp)⟩
    rw [a2 φ hφ, hden φ hφ, Finset.univ_eq_empty, Finset.sum_empty]
    rw [lintegral_eq_zero_iff (hf.eNorm.pow_const 2)] at h0
    refine ((lintegral_congr_ae ?_).trans lintegral_zero).symm
    filter_upwards [h0] with x hx
    have hx' : ‖f x‖ₑ ^ 2 = 0 := hx
    rw [hx', mul_zero]
  have hg : gradE f ≠ ∞ := ENNReal.sum_ne_top.2 fun c _ => (h.reg c).en
  obtain ⟨F, K, hF, hph⟩ := exists_cdf hf h.sq h0 hg
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt h.sq
  have hN0 : (N : ℝ≥0∞) ≠ 0 := (zero_le.trans_lt hN).ne'
  have hNr : (0 : ℝ) < N := by
    have : N ≠ 0 := by exact_mod_cast hN0
    exact_mod_cast Nat.pos_of_ne_zero this
  -- the orbitals
  set θ : ℕ → X d → ℝ := fun a x => 2 * Real.pi * a * F (x 0) with hθ
  set u : ℕ → X d → ℂ := fun a x => ((f x * (√N)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ a x : ℝ)) with hu
  set v : Fin N → Pt d q → ℂ := fun a p => if p.2 = σ₀ then u a p.1 else 0 with hv
  have hθm : ∀ a, Measurable (θ a) := fun a => by have := hF.continuous.measurable; rw [hθ]; fun_prop
  have hum : ∀ a, Measurable (u a) := fun a => by have := hθm a; rw [hu]; fun_prop
  have hvm : ∀ a, Measurable (v a) := fun a =>
    Measurable.ite (measurable_snd (measurableSet_singleton σ₀)) ((hum a).comp measurable_fst) measurable_const
  have hex : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℝ))‖ₑ = 1 := fun r => by
    rw [← ofReal_norm, Complex.norm_exp]; simp
  have hNi : ‖((√N)⁻¹ : ℝ)‖ₑ ^ 2 = (N : ℝ≥0∞)⁻¹ := by
    rw [Flow.enorm_real_sq, inv_pow, Real.sq_sqrt hNr.le, ENNReal.ofReal_inv_of_pos hNr, ENNReal.ofReal_natCast]
  have hu2 : ∀ a x, ‖u a x‖ₑ ^ 2 = (N : ℝ≥0∞)⁻¹ * ‖f x‖ₑ ^ 2 := fun a x => by
    rw [hu]; simp only
    rw [eNorm_mul, hex, mul_one, enorm_ofReal', eNorm_mul, mul_pow, hNi, mul_comm]
  have hv2 : ∀ a p, ‖v a p‖ₑ ^ 2 = if p.2 = σ₀ then (N : ℝ≥0∞)⁻¹ * ‖f p.1‖ₑ ^ 2 else 0 := fun a p => by
    rw [hv]; simp only
    split_ifs
    · exact hu2 _ _
    · simp
  have hm2 : Measurable fun x => ‖f x‖ₑ ^ 2 := hf.eNorm.pow_const 2
  have hvint : ∀ a (g : X d → ℝ≥0∞), Measurable g → ∫⁻ p, g p.1 * ‖v a p‖ₑ ^ 2 ∂(ptMeas d q) = (N : ℝ≥0∞)⁻¹ * ∫⁻ x, g x ∂ρ := fun a g hgm => by
    have e : ∀ p : Pt d q, g p.1 * ‖v a p‖ₑ ^ 2 = if p.2 = σ₀ then (N : ℝ≥0∞)⁻¹ * (g p.1 * ‖f p.1‖ₑ ^ 2) else 0 := fun p => by
      rw [hv2]; split_ifs <;> ring
    simp_rw [e]
    rw [lintegral_spin σ₀ (g := fun x => (N : ℝ≥0∞)⁻¹ * (g x * ‖f x‖ₑ ^ 2)) ((hgm.fun_mul hm2).const_mul _), lintegral_const_mul _ (hgm.fun_mul hm2), hden g hgm]
  have hNN : ∀ c : ℝ≥0∞, ∑ _a : Fin N, (N : ℝ≥0∞)⁻¹ * c = c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top _), one_mul]
  -- the interaction
  have hpair : ∀ a b, pairE w (v a) (v b) = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞)⁻¹ * dirD w ρ ρ) := fun a b => by
    have hsf : SFinite ρ := by rw [h.dens]; infer_instance
    have hmo : Measurable fun x => ∫⁻ y, w (x - y) ∂ρ := Measurable.lintegral_prod_right' (f := fun p : X d × X d => w (p.1 - p.2)) (by fun_prop)
    have e1 : ∀ x : Pt d q, ∫⁻ y, w (x.1 - y.1) * (‖v a x‖ₑ ^ 2 * ‖v b y‖ₑ ^ 2) ∂(ptMeas d q) = ((N : ℝ≥0∞)⁻¹ * ∫⁻ y, w (x.1 - y) ∂ρ) * ‖v a x‖ₑ ^ 2 := fun x => by
      have e2 : ∀ y : Pt d q, w (x.1 - y.1) * (‖v a x‖ₑ ^ 2 * ‖v b y‖ₑ ^ 2) = (w (x.1 - y.1) * ‖v b y‖ₑ ^ 2) * ‖v a x‖ₑ ^ 2 := fun y => by ring
      have hm : Measurable fun y : Pt d q => w (x.1 - y.1) * ‖v b y‖ₑ ^ 2 := (hw.comp (by fun_prop)).fun_mul ((hvm b).eNorm.pow_const 2)
      simp_rw [e2]
      rw [lintegral_mul_const _ hm, hvint b (fun y => w (x.1 - y)) (by fun_prop)]
    unfold pairE
    simp_rw [e1]
    rw [hvint a (fun x => (N : ℝ≥0∞)⁻¹ * ∫⁻ y, w (x - y) ∂ρ) (hmo.const_mul _), lintegral_const_mul _ hmo]; rfl
  have h1' : ∀ a, ∫⁻ p, ‖v a p‖ₑ ^ 2 ∂(ptMeas d q) ≤ 1 := fun a => by
    have := hvint a 1 measurable_one
    simp only [Pi.one_apply, one_mul] at this
    rw [this, MeasureTheory.lintegral_one, show ρ univ = ∫⁻ x, ‖f x‖ₑ ^ 2 by
      have := hden 1 measurable_one
      simpa only [Pi.one_apply, MeasureTheory.lintegral_one, one_mul] using this, mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hN.le)
  have h0' : ∀ a b, a ≠ b → ∫ p, conj (v a p) * v b p ∂(ptMeas d q) = 0 := fun a b hab => by
    have hm1 : ((b : ℤ) - a) ≠ 0 := fun h => hab (Fin.ext (by omega))
    have h1 := hph _ hm1
    set G : X d → ℂ := fun x => ((f x ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * ((b : ℤ) - a : ℤ) * Complex.I * (F (x 0) : ℝ)) with hG
    have e : ∀ p : Pt d q, conj (v a p) * v b p = if p.2 = σ₀ then ((N : ℝ)⁻¹ : ℝ) * G p.1 else 0 := fun p => by
      rw [hv]; simp only
      split_ifs
      · rw [hu, hG]; simp only
        have h2 : conj (Complex.exp (Complex.I * (θ a p.1 : ℝ))) = Complex.exp (-(Complex.I * (θ a p.1 : ℝ))) := by
          rw [← Complex.exp_conj]; simp
        have h3 : Complex.exp (2 * Real.pi * ((b : ℤ) - a : ℤ) * Complex.I * (F (p.1 0) : ℝ))
            = Complex.exp (-(Complex.I * (θ a p.1 : ℝ))) * Complex.exp (Complex.I * (θ b p.1 : ℝ)) := by
          rw [← Complex.exp_add, hθ]; congr 1; push_cast; ring
        have h4 : (((√N)⁻¹ : ℝ) : ℂ) * (((√N)⁻¹ : ℝ) : ℂ) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hNr.le]
        rw [map_mul, Complex.conj_ofReal, h2, h3, ← h4]; push_cast; ring
      · simp
    simp_rw [e]
    have hGi : Integrable G := integrable_phase hf h.sq hF.continuous.measurable _
    rw [integral_spin σ₀ (g := fun x => (((N : ℝ)⁻¹ : ℝ) : ℂ) * G x) (hGi.const_mul _), integral_const_mul, h1, mul_zero]
  obtain ⟨Γ, a1, a2, a3, a4⟩ := exists_quasiFree' hvm h1' h0' hw hwe fun a b => by
    rw [hpair]; have := ENNReal.inv_ne_top.2 hN0; finiteness
  refine ⟨Γ, a1, Comp.measure_ext_lintegral fun φ hφ => ?_, ne_top_of_le_ne_top ?_ a3, a4.trans (le_of_eq ?_)⟩
  · rw [a2 φ hφ]
    simp_rw [hvint _ φ hφ]
    exact hNN _
  · refine ENNReal.sum_ne_top.2 fun a _ => ENNReal.sum_ne_top.2 fun c _ => ?_
    set L : ℝ := 2 * Real.pi * a * K with hL
    have hL0 : 0 ≤ L := by have := Real.pi_pos; positivity
    have hk2 : ∀ k x, ‖u a (x + step k • coord c) - u a x‖ₑ ^ 2
        ≤ 2 * (‖f (x + step k • coord c) - f x‖ₑ ^ 2 + ENNReal.ofReal (L ^ 2 * step k ^ 2) * ‖f x‖ₑ ^ 2) := fun k x => by
      have hk := step_pos k
      set y := x + step k • (coord c : X d) with hy
      have hθL : |θ a y - θ a x| ≤ L * step k := by
        have h1 := hF.dist_le_mul (y 0) (x 0)
        have h2 : dist (y 0) (x 0) ≤ step k := by
          rw [Real.dist_eq, hy]
          have : (x + step k • (coord c : X d)) 0 - x 0 = step k * (coord c : X d) 0 := by simp
          rw [this, abs_mul, abs_of_pos hk]
          have h3 : |(coord c : X d) 0| ≤ 1 := by
            have := PiLp.norm_apply_le (coord c : X d) 0
            rwa [norm_coord, Real.norm_eq_abs] at this
          exact mul_le_of_le_one_right hk.le h3
        have h4 : θ a y - θ a x = 2 * Real.pi * a * (F (y 0) - F (x 0)) := by rw [hθ]; ring
        have h5 : 0 ≤ 2 * Real.pi * (a : ℝ) := by have := Real.pi_pos; positivity
        rw [Real.dist_eq] at h1
        rw [h4, abs_mul, abs_of_nonneg h5, hL]
        calc 2 * Real.pi * (a : ℝ) * |F (y 0) - F (x 0)| ≤ 2 * Real.pi * (a : ℝ) * (K * step k) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _))) h5
          _ = _ := by ring
      have he : ‖Complex.exp (Complex.I * (θ a y : ℝ)) - Complex.exp (Complex.I * (θ a x : ℝ))‖ ≤ L * step k := by
        have h1 : Complex.exp (Complex.I * (θ a y : ℝ)) - Complex.exp (Complex.I * (θ a x : ℝ))
            = Complex.exp (Complex.I * (θ a x : ℝ)) * (Complex.exp (Complex.I * ((θ a y - θ a x : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [h1, norm_mul]
        have h2 : ‖Complex.exp (Complex.I * (θ a x : ℝ))‖ = 1 := by rw [Complex.norm_exp]; simp
        rw [h2, one_mul]
        exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (by rw [Real.norm_eq_abs]; exact hθL)
      have hNi1 : ‖(((√N)⁻¹ : ℝ) : ℂ)‖ₑ ^ 2 ≤ 1 := by
        rw [enorm_ofReal', hNi]
        refine ENNReal.inv_le_one.2 ?_
        have : 1 ≤ N := by
          have : N ≠ 0 := by exact_mod_cast hN0
          omega
        exact_mod_cast this
      have hdec : u a y - u a x = (((√N)⁻¹ : ℝ) : ℂ) * (((f y - f x : ℝ) : ℂ) * Complex.exp (Complex.I * (θ a y : ℝ))
          + (f x : ℂ) * (Complex.exp (Complex.I * (θ a y : ℝ)) - Complex.exp (Complex.I * (θ a x : ℝ)))) := by
        rw [hu]; push_cast; ring
      rw [hdec, eNorm_mul, mul_pow]
      refine (mul_le_of_le_one_left zero_le hNi1).trans ((Flow.enorm_add_sq_le _ _).trans ?_)
      refine mul_le_mul_right (add_le_add (le_of_eq ?_) ?_) _
      · rw [eNorm_mul, hex, mul_one, enorm_ofReal']
      · rw [eNorm_mul, mul_pow, enorm_ofReal', mul_comm]
        refine mul_le_mul_left ?_ _
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) he 2)
    have hE := (h.reg c).en
    refine ne_top_of_le_ne_top (b := 2 * ((trFlow d (coord c)).energy f + ENNReal.ofReal (L ^ 2) * ∫⁻ x, ‖f x‖ₑ ^ 2)) (by have := h.sq; finiteness) ?_
    refine iSup_le fun k => ?_
    have hk := step_pos k
    have hfs : Measurable fun x => ‖f (x + step k • coord c) - f x‖ₑ ^ 2 := ((hf.comp (measurable_id.add_const _)).sub hf).eNorm.pow_const 2
    have e1 : (ptFlow d q (coord c)).incr (v a) (step k) = ∫⁻ x, ‖u a (x + step k • coord c) - u a x‖ₑ ^ 2 := by
      have hm : Measurable fun x => ‖u a (x + step k • coord c) - u a x‖ₑ ^ 2 :=
        (((hum a).comp (measurable_id.add_const _)).sub (hum a)).eNorm.pow_const 2
      rw [← lintegral_spin σ₀ hm]
      refine lintegral_congr fun p => ?_
      show ‖(if p.2 = σ₀ then u a (p.1 + step k • coord c) else 0) - (if p.2 = σ₀ then u a p.1 else 0)‖ₑ ^ 2 = _
      split_ifs
      · rfl
      · simp
    have h4 : 4 ^ k * ENNReal.ofReal (L ^ 2 * step k ^ 2) = ENNReal.ofReal (L ^ 2) := by
      have : (4 : ℝ≥0∞) ^ k = ENNReal.ofReal (4 ^ k) := by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
      rw [this, ← ENNReal.ofReal_mul (by positivity), mul_left_comm, step_sq_mul, mul_one]
    unfold Flow.quot
    rw [e1]
    calc 4 ^ k * ∫⁻ x, ‖u a (x + step k • coord c) - u a x‖ₑ ^ 2
        ≤ 4 ^ k * ∫⁻ x, 2 * (‖f (x + step k • coord c) - f x‖ₑ ^ 2 + ENNReal.ofReal (L ^ 2 * step k ^ 2) * ‖f x‖ₑ ^ 2) :=
          mul_le_mul_right (lintegral_mono fun x => hk2 k x) _
      _ = 2 * (4 ^ k * (∫⁻ x, ‖f (x + step k • coord c) - f x‖ₑ ^ 2) + (4 ^ k * ENNReal.ofReal (L ^ 2 * step k ^ 2)) * ∫⁻ x, ‖f x‖ₑ ^ 2) := by
          rw [lintegral_const_mul _ (hfs.fun_add (hm2.const_mul _)), lintegral_add_left hfs, lintegral_const_mul _ hm2]; ring
      _ ≤ _ := by
          rw [h4]
          gcongr
          exact (trFlow d (coord c)).quot_le_energy f k
  · simp_rw [hpair, hNN]

end GCOT
