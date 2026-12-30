import GCOT.Nec1D
import GCOT.NecState

/-!
# Products of functions of one variable

The functions on the tubes are products of functions of the coordinates.
-/

open MeasureTheory Filter Topology Set Laplacian
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d : ℕ}

/-- The product of functions of the coordinates. -/
noncomputable def prodF (G : Fin d → ℝ → ℝ) (y : X d) : ℝ := ∏ k, G k (y k)

lemma contDiff_prodF {n : WithTop ℕ∞} {G : Fin d → ℝ → ℝ} (hG : ∀ k, ContDiff ℝ n (G k)) : ContDiff ℝ n (prodF G) := by
  unfold prodF
  exact contDiff_prod fun k _ => (hG k).comp (by fun_prop)

lemma prodF_split (G : Fin d → ℝ → ℝ) (c : Fin d) (y : X d) : prodF G y = G c (y c) * ∏ k ∈ Finset.univ.erase c, G k (y k) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ c)).symm

lemma lineDeriv_prodF {G : Fin d → ℝ → ℝ} (c : Fin d) (y : X d) (hG : DifferentiableAt ℝ (G c) (y c)) :
    lineDeriv ℝ (prodF G) y (coord c) = prodF (Function.update G c (deriv (G c))) y := by
  have e : (fun t : ℝ => prodF G (y + t • coord c)) = fun t : ℝ => G c (y c + t) * ∏ k ∈ Finset.univ.erase c, G k (y k) := by
    ext1 t
    rw [prodF_split G c]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun k hk => ?_
      have : k ≠ c := Finset.ne_of_mem_erase hk
      simp [this]
  unfold lineDeriv
  rw [e, prodF_split _ c, Function.update_self]
  have h1 : HasDerivAt (fun t : ℝ => G c (y c + t)) (deriv (G c) (y c)) 0 := by
    have h2 : HasDerivAt (G c) (deriv (G c) (y c)) (y c + 0) := by rw [add_zero]; exact hG.hasDerivAt
    exact h2.comp_const_add (y c) 0
  rw [(h1.mul_const _).deriv]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

lemma dd_prodF {G : Fin d → ℝ → ℝ} (hG : ∀ k, ContDiff ℝ 2 (G k)) (c : Fin d) (y : X d) :
    dd (prodF G) (coord c) y = deriv (deriv (G c)) (y c) * ∏ k ∈ Finset.univ.erase c, G k (y k) := by
  unfold dd
  have h1 : (fun y : X d => lineDeriv ℝ (prodF G) y (coord c)) = prodF (Function.update G c (deriv (G c))) := by
    ext1 x; exact lineDeriv_prodF c x ((hG c).differentiable (by norm_num) _)
  rw [h1, lineDeriv_prodF c y, prodF_split _ c]
  · simp only [Function.update_self, Function.update_idem]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · rw [Function.update_self]
    exact (contDiffAt_deriv (hG c).contDiffAt).differentiableAt (by norm_num)

/-- The quotient of the Laplacian of a product. -/
lemma quot_prodF {G : Fin d → ℝ → ℝ} (hG : ∀ k, ContDiff ℝ 2 (G k)) {y : X d} (hy : prodF G y ≠ 0) :
    Δ (prodF G) y / prodF G y = ∑ c, deriv (deriv (G c)) (y c) / G c (y c) := by
  rw [laplacian_eq_dd (contDiff_prodF hG), Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [dd_prodF hG]
  have h1 := hy
  rw [prodF_split G c] at h1 ⊢
  exact mul_div_mul_right _ _ (right_ne_zero_of_mul h1)

/-! ### Integrals -/

lemma lintegral_prod_ofReal {f : Fin d → ℝ → ℝ} (hf : ∀ k, Integrable (f k)) (h0 : ∀ k x, 0 ≤ f k x) :
    ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (∏ k, f k (y k)) = ∏ k, ENNReal.ofReal (∫ x, f k x) := by
  have h1 : Integrable (fun y : Fin d → ℝ => ∏ k, f k (y k)) := Integrable.fintype_prod hf
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun y => Finset.prod_nonneg fun k _ => h0 k _),
    integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg fun k _ => integral_nonneg (h0 k)]

/-- The law of a product is a product measure. -/
lemma withDensity_prod {f : Fin d → ℝ → ℝ} (hf : ∀ k, Integrable (f k)) (h0 : ∀ k x, 0 ≤ f k x) :
    (volume : Measure (Fin d → ℝ)).withDensity (fun y => ENNReal.ofReal (∏ k, f k (y k)))
      = Measure.pi fun k => volume.withDensity fun x => ENNReal.ofReal (f k x) := by
  have hfin : ∀ k, IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (f k x)) := fun k =>
    isFiniteMeasure_withDensity (hf k).lintegral_lt_top.ne
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : ∀ y : Fin d → ℝ, (univ.pi s).indicator (fun y => ENNReal.ofReal (∏ k, f k (y k))) y = ENNReal.ofReal (∏ k, (s k).indicator (f k) (y k)) := fun y => by
    by_cases hy : y ∈ univ.pi s
    · rw [indicator_of_mem hy]
      congr 1
      exact Finset.prod_congr rfl fun k _ => by rw [indicator_of_mem (hy k (mem_univ k))]
    · rw [indicator_of_notMem hy]
      have : ∃ k, y k ∉ s k := by simpa [Set.mem_pi] using hy
      obtain ⟨k, hk⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [indicator_of_notMem hk]), ENNReal.ofReal_zero]
  simp_rw [e]
  rw [lintegral_prod_ofReal (fun k => (hf k).indicator (hs k)) fun k x => indicator_nonneg (fun _ _ => h0 k _) x]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [withDensity_apply _ (hs k), integral_indicator (hs k), ofReal_integral_eq_lintegral_ofReal (hf k).integrableOn (ae_of_all _ (h0 k))]

/-- The marginal of a product. -/
lemma lintegral_marg_prod {G : Fin d → ℝ → ℝ} (hG : ∀ k, Continuous (G k)) (hGc : ∀ k, HasCompactSupport (G k)) (c : Fin d) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ y : X d, F (y c) * ENNReal.ofReal (prodF G y ^ 2)
      = (∏ k ∈ Finset.univ.erase c, ∫⁻ x, ENNReal.ofReal (G k x ^ 2)) * ∫⁻ x, F x * ENNReal.ofReal (G c x ^ 2) := by
  have hf : ∀ k, Integrable (fun x => G k x ^ 2) := fun k => ((hG k).pow 2).integrable_of_hasCompactSupport (by simp_rw [sq]; exact (hGc k).mul_right)
  have hm : ∀ k, Measurable (fun x => G k x ^ 2) := fun k => ((hG k).pow 2).measurable
  have hfin : ∀ k, IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (G k x ^ 2)) := fun k =>
    isFiniteMeasure_withDensity (hf k).lintegral_lt_top.ne
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have h1 : ∫⁻ y : X d, F (y c) * ENNReal.ofReal (prodF G y ^ 2) = ∫⁻ y : Fin d → ℝ, F (y c) * ENNReal.ofReal (∏ k, G k (y k) ^ 2) := by
    rw [← hmp.lintegral_comp (f := fun y : Fin d → ℝ => F (y c) * ENNReal.ofReal (∏ k, G k (y k) ^ 2)) (by fun_prop)]
    refine lintegral_congr fun y => ?_
    unfold prodF; rw [Finset.prod_pow]
  have h2 : ∫⁻ y : Fin d → ℝ, F (y c) * ENNReal.ofReal (∏ k, G k (y k) ^ 2)
      = ∫⁻ y, F (y c) ∂((volume : Measure (Fin d → ℝ)).withDensity fun y => ENNReal.ofReal (∏ k, G k (y k) ^ 2)) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]; rw [mul_comm]
  rw [h1, h2, withDensity_prod (f := fun k x => G k x ^ 2) hf (fun k x => sq_nonneg _)]
  have h3 := lintegral_map (μ := Measure.pi fun k => volume.withDensity fun x => ENNReal.ofReal (G k x ^ 2)) (f := F) hF (measurable_pi_apply c)
  rw [← h3, Measure.pi_map_eval, lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ (hm c).ennreal_ofReal hF]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  · refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]; rw [mul_comm]

end GCOT
