import GCOT.PaperHardy

/-!
# The Coulomb potential estimate in three dimensions

For the regularized radial vector field `G = (x-y)/√(δ + |x-y|²)` the
divergence is at least `2/√(δ + |x-y|²)` and the norm is at most one.
Integrate by parts and apply Cauchy–Schwarz, then let `δ` decrease to zero.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT
namespace CoulombHardy

private noncomputable def G (δ : ℝ) (y : X 3) (i : Fin 3) (x : X 3) : ℝ :=
  (x - y) i / √(δ + ‖x - y‖ ^ 2)

private lemma norm_G {δ : ℝ} (hδ : 0 < δ) (y x : X 3) :
    ∑ i, G δ y i x ^ 2 ≤ 1 := by
  have he : ‖x - y‖ ^ 2 = ∑ i, ((x - y) i) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
  simp only [G, div_pow, ← Finset.sum_div]
  rw [← he, Real.sq_sqrt (by positivity), div_le_one (by positivity)]
  exact le_add_of_nonneg_left hδ.le

private lemma deriv_G {δ : ℝ} (hδ : 0 < δ) (y : X 3) (i : Fin 3) (x : X 3) (t : ℝ) :
    HasDerivAt (fun r => G δ y i (x + r • coord i))
      ((1 - G δ y i (x + t • coord i) ^ 2) / √(δ + ‖x + t • coord i - y‖ ^ 2)) t := by
  have e : (fun r : ℝ => δ + ‖x + r • coord i - y‖ ^ 2) =
      fun r => δ + (‖x - y‖ ^ 2 + r ^ 2 + 2 * r * (x - y) i) := by
    ext r
    rw [show x + r • coord i - y = x - y + r • coord i by abel, norm_sq_add_coord]
  have e' : (fun r : ℝ => (x + r • coord i - y) i) = fun r => (x - y) i + r := by
    ext r
    simp [coord]
    ring
  have ht := hasDerivAt_id' t
  have h1 : HasDerivAt (fun r : ℝ => (x + r • coord i - y) i) 1 t := by
    rw [e']
    exact ht.const_add _
  have h2 : HasDerivAt (fun r : ℝ => δ + ‖x + r • coord i - y‖ ^ 2)
      (2 * (x + t • coord i - y) i) t := by
    rw [e, congrFun e' t]
    convert (((ht.pow 2).const_add (‖x - y‖ ^ 2)).add
      ((ht.const_mul 2).mul_const ((x - y) i))).const_add δ using 1
    simp
    ring
  convert h1.div (h2.sqrt (by positivity)) (by positivity) using 1
  · rfl
  unfold G
  field_simp

private lemma reg_G {δ : ℝ} (hδ : 0 < δ) (y : X 3) (i : Fin 3) {u : X 3 → ℝ}
    (hu : (transFlow (coord i)).Reg u) :
    (transFlow (coord i)).Reg (fun x => G δ y i x * u x) := by
  have hi : ∀ x, G δ y i x ^ 2 ≤ 1 := fun x =>
    (Finset.single_le_sum (f := fun j => G δ y j x ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans (norm_G hδ y x)
  let L : ℝ≥0 := ⟨1 / √δ, by positivity⟩
  refine hu.smul_bl (G := G δ y i) (L := L) (M := 1) (by unfold G; fun_prop) ?_ ?_
  · intro x
    simpa using Real.abs_le_sqrt (hi x)
  intro t x
  have hl : LipschitzWith L (fun r : ℝ => G δ y i (x + r • coord i)) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun r => (deriv_G hδ y i x r).differentiableAt) fun r => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (deriv_G hδ y i x r).deriv,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hi _)) (by positivity))]
    change _ ≤ 1 / √δ
    gcongr
    · exact sub_le_self _ (sq_nonneg _)
    · exact le_add_of_nonneg_right (sq_nonneg _)
  change |G δ y i (x + t • coord i) - G δ y i x| ≤ _
  simpa only [Real.norm_eq_abs, sub_zero, zero_smul, add_zero] using hl.norm_sub_le t 0

private lemma ibp {τ : Flow (X 3) volume} {u v : X 3 → ℝ} (hu : τ.Reg u) (hv : τ.Reg v) :
    Integrable (fun x => v x * τ.deriv u x) ∧ Integrable (fun x => τ.deriv v x * u x) ∧
    (∫ z, v z * τ.deriv u z) = - ∫ z, τ.deriv v z * u z := by
  have h1 := Flow.memLp_two hu.meas hu.sq
  have h2 := Flow.memLp_two hv.meas hv.sq
  have h3 : MemLp (τ.deriv u) 2 volume :=
    Flow.memLp_two (Flow.measurable_deriv _) (by rw [hu.lintegral_deriv]; exact hu.en)
  have h4 : MemLp (τ.deriv v) 2 volume :=
    Flow.memLp_two (Flow.measurable_deriv _) (by rw [hv.lintegral_deriv]; exact hv.en)
  refine ⟨h2.integrable_mul h3, h4.integrable_mul h1, ?_⟩
  obtain ⟨hu', hd⟩ := deriv_ofReal hu
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, ← integral_complex_ofReal, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  rw [← hu'.ibp hv]
  refine integral_congr_ae ?_
  filter_upwards [hd] with z hz
  rw [hz]

private lemma prepared {δ : ℝ} (hδ : 0 < δ) (y : X 3) {u : X 3 → ℝ}
    (hr : ∀ i : Fin 3, (transFlow (coord i)).Reg u) :
    ∫⁻ x, ENNReal.ofReal (u x ^ 2 / √(δ + ‖x - y‖ ^ 2)) ≤
      ∫⁻ x, ‖u x‖ₑ * ‖√(∑ i, (transFlow (coord i)).deriv u x ^ 2)‖ₑ := by
  let T := fun i : Fin 3 => transFlow (coord i)
  let v := fun i x => G δ y i x * u x
  let F := fun i x => v i x * (T i).deriv u x
  let H := fun i x => (T i).deriv (v i) x * u x
  have hv : ∀ i, (T i).Reg (v i) := fun i => reg_G hδ y i (hr i)
  have hi := fun i => ibp (hr i) (hv i)
  have hd : ∀ᵐ x, ∀ i, (T i).deriv (v i) x =
      (1 - G δ y i x ^ 2) / √(δ + ‖x - y‖ ^ 2) * u x + G δ y i x * (T i).deriv u x := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [(hr i).deriv_smul (G := G δ y i) (hv i)] with x hx
    have hh := deriv_G hδ y i x 0
    simp only [zero_smul, add_zero] at hh
    exact hx _ hh
  have hpt : ∀ᵐ x, u x ^ 2 / √(δ + ‖x - y‖ ^ 2) ≤
      ((∑ i, H i x) - ∑ i, F i x) / 2 := by
    filter_upwards [hd] with x hx
    have he : (∑ i, H i x) - ∑ i, F i x =
        (∑ i, (1 - G δ y i x ^ 2)) * (u x ^ 2 / √(δ + ‖x - y‖ ^ 2)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold H F
      rw [hx]
      unfold v
      ring
    rw [he, Finset.sum_sub_distrib, Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    linarith [mul_le_mul_of_nonneg_right (norm_G hδ y x)
      (by positivity : 0 ≤ u x ^ 2 / √(δ + ‖x - y‖ ^ 2))]
  have hiF : Integrable (fun x => ∑ i, F i x) := integrable_finsetSum _ fun i _ => (hi i).1
  have hiH : Integrable (fun x => ∑ i, H i x) := integrable_finsetSum _ fun i _ => (hi i).2.1
  have he : (∫ x, ∑ i, F i x) = -(∫ x, ∑ i, H i x) := by
    rw [integral_finsetSum _ fun i _ => (hi i).1, integral_finsetSum _ fun i _ => (hi i).2.1,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (hi i).2.2
  have hnn : 0 ≤ᵐ[volume] (fun x => ((∑ i, H i x) - ∑ i, F i x) / 2) := by
    filter_upwards [hpt] with x hx using le_trans (by positivity) hx
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (((∑ i, H i x) - ∑ i, F i x) / 2) :=
      lintegral_mono_ae (hpt.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
    _ = ENNReal.ofReal (-(∫ x, ∑ i, F i x)) := by
      have hi' : Integrable (fun x => ((∑ i, H i x) - ∑ i, F i x) / 2) := (hiH.sub hiF).div_const 2
      rw [← ofReal_integral_eq_lintegral_ofReal hi' hnn, integral_div, integral_sub hiH hiF, he]
      congr 1
      ring
    _ ≤ ‖∫ x, ∑ i, F i x‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    _ ≤ ∫⁻ x, ‖∑ i, F i x‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := by
      refine lintegral_mono fun x => ?_
      rw [← eNorm_mul, ← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sq_le_sq, mul_pow, Real.sq_sqrt (by positivity)]
      refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => v i x)
        (fun i => (T i).deriv u x)).trans ?_
      simp only [v, mul_pow, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (sq_nonneg _) (norm_G hδ y x)) (by positivity)

private lemma regularized {δ : ℝ} (hδ : 0 < δ) (y : X 3) {u : X 3 → ℝ}
    (hr : ∀ i : Fin 3, (transFlow (coord i)).Reg u) :
    ∫⁻ x, ENNReal.ofReal (u x ^ 2 / √(δ + ‖x - y‖ ^ 2)) ≤
      (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * gradE u ^ (1 / 2 : ℝ) := by
  let T := fun i : Fin 3 => transFlow (coord i)
  let b := fun x => √(∑ i, (T i).deriv u x ^ 2)
  have hb : Measurable b :=
    (Finset.measurable_fun_sum _ fun i _ => (Flow.measurable_deriv (τ := T i) u).pow_const 2).sqrt
  have he : ∫⁻ x, ‖b x‖ₑ ^ 2 = gradE u := by
    have hm : ∀ i, Measurable fun x => ‖(T i).deriv u x‖ₑ ^ 2 :=
      fun i => (Flow.measurable_deriv _).eNorm.pow_const 2
    have he' : ∀ x, ‖b x‖ₑ ^ 2 = ∑ i, ‖(T i).deriv u x‖ₑ ^ 2 := by
      intro x
      simp only [b, Flow.enorm_real_sq]
      rw [Real.sq_sqrt (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp_rw [he']
    rw [lintegral_finsetSum _ fun i _ => hm i]
    exact Finset.sum_congr rfl fun i _ => (hr i).lintegral_deriv
  refine (prepared hδ y hr).trans ?_
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (hr 0).meas.eNorm.aemeasurable hb.eNorm.aemeasurable
  simp_rw [ENNReal.rpow_two, he] at h
  exact h

end CoulombHardy

/-- The sharp first-power inequality in `eq:Hardy`, uniform in the center. -/
theorem HardyThree.coulomb {u : X 3 → ℝ} (hu : Measurable u)
    (h2 : ∫⁻ x, ‖u x‖ₑ ^ 2 ≠ ∞) (hg : gradE u ≠ ∞) :
    (⨆ y, ∫⁻ x, ‖u x‖ₑ ^ 2 * coul (x - y)) ≤
      (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * gradE u ^ (1 / 2 : ℝ) := by
  have hr : ∀ i : Fin 3, (transFlow (coord i)).Reg u := fun i =>
    ⟨hu, h2, ENNReal.sum_ne_top.1 hg i (Finset.mem_univ _)⟩
  refine iSup_le fun y => ?_
  let F := fun k (x : X 3) => ENNReal.ofReal (u x ^ 2 / √(step k + ‖x - y‖ ^ 2))
  have hm : ∀ k, Measurable (F k) := fun k => by unfold F; fun_prop
  have hlim : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (‖u x‖ₑ ^ 2 * coul (x - y))) := by
    intro x
    have he : ∀ k, F k x =
        ‖u x‖ₑ ^ 2 * (ENNReal.ofReal √(step k + ‖x - y‖ ^ 2))⁻¹ := by
      intro k
      have hk := step_pos k
      rw [Flow.enorm_real_sq, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (by positivity)]
    simp_rw [he]
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by finiteness))
    have hs := ENNReal.tendsto_ofReal (tendsto_step.add_const (‖x - y‖ ^ 2)).sqrt
    rw [zero_add, Real.sqrt_sq (norm_nonneg _), ofReal_norm] at hs
    exact (continuous_inv.tendsto _).comp hs
  calc
    _ = ∫⁻ x, liminf (fun k => F k x) atTop :=
      lintegral_congr fun x => (hlim x).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ x, F k x) atTop := lintegral_liminf_le hm
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun k =>
      CoulombHardy.regularized (step_pos k) y hr)

end GCOT
