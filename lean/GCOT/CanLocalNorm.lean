import GCOT.CanSwapGeom
import GCOT.Mult
import GCOT.Slice

/-!
# Continuous localization of an arbitrary wave function

A continuous partition of unity acting on a single marked particle preserves
all position expectations. Integration in the center cancels the mixed terms
in the kinetic energy, even for a complex-valued wave function.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option maxHeartbeats 900000

namespace GCOT.CanLocal

variable {d q : ℕ} {r : ℝ} {b : ℝ≥0∞} {Φ : X d → X d → ℝ}

lemma norm_center (h : LocFam (fun _ => r) b Φ) (x : X d) :
    ∫⁻ z, ‖Φ x z‖ₑ ^ 2 = 1 := by simp_rw [enorm_real_sq]; exact h.norm _

noncomputable def D (Φ : X d → X d → ℝ) (c : Fin d) (x z : X d) :=
  lineDeriv ℝ (fun x => Φ x z) x (coord c)

lemma meas_D (h : LocFam (fun _ => r) b Φ) (c : Fin d) :
    Measurable fun p : X d × X d => D Φ c p.1 p.2 := by
  have hm := measurable_lineDeriv (𝕜 := ℝ) (v := (coord c, (0 : X d))) h.bl.continuous
  have he : (fun p : X d × X d => D Φ c p.1 p.2) =
      (lineDeriv ℝ (fun p : X d × X d => Φ p.1 p.2) · (coord c, 0)) := by
    ext1 p; simp [D, lineDeriv]
  rw [he]; exact hm

lemma local_real (h : LocFam (fun _ => r) b Φ) {c : Fin d} {x : X d}
    (hx : ∀ᵐ z, LineDifferentiableAt ℝ (fun x => Φ x z) x (coord c)) (A B : ℝ) :
    ∫⁻ z, ‖A * Φ x z + B * D Φ c x z‖ₑ ^ 2 =
      ‖A‖ₑ ^ 2 + ‖B‖ₑ ^ 2 * ∫⁻ z, ‖D Φ c x z‖ₑ ^ 2 := by
  obtain ⟨L, hL⟩ := h.bl.1
  obtain ⟨M, hM⟩ := h.bl.2
  have hΦm : ∀ x, Measurable (Φ x) := fun x =>
    h.bl.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hone := norm_center h x
  -- the normalized family
  set φ : ℝ → X d → ℝ := fun t z => Φ (x + t • coord c) z with hφ
  set φ' : X d → ℝ := fun z => lineDeriv ℝ (fun x => Φ x z) (x) (coord c) with hφ'
  have hφ0 : φ 0 = Φ (x) := by ext1 z; simp [hφ]
  obtain ⟨R, hR⟩ := h.supp (x)
  set G : X d → ℝ := (Metric.closedBall (x) R).indicator fun _ => (L : ℝ) with hG
  have hdist : ∀ t : ℝ, |t| ≤ 1 → dist (x + t • coord c) (x) ≤ 1 := by
    intro t ht
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]; simpa using ht
  have hGm : MemLp G 2 volume :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _
      (Or.inr measure_closedBall_lt_top.ne)
  have hzero : ∀ t : ℝ, |t| ≤ 1 → ∀ z, z ∉ Metric.closedBall (x) R → φ t z = 0 := by
    intro t ht z hz
    by_contra hcon
    exact hz (Metric.mem_closedBall.2 (hR _ z (hdist t ht) hcon))
  have hL2 : MemLp (φ 0) 2 volume := by
    have : MemLp ((Metric.closedBall (x) R).indicator fun _ => M) 2 (volume : Measure (X d)) :=
      memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _
        (Or.inr measure_closedBall_lt_top.ne)
    refine this.mono' (hΦm _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Metric.closedBall (x) R
    · rw [Set.indicator_of_mem hz]; exact hM (_, z)
    · rw [Set.indicator_of_notMem hz, hzero 0 (by simp) z hz]; simp
  have key := lintegral_sq_normalized (κ := (volume : Measure (X d))) (φ := φ) (φ' := φ')
    (G := G) (fun t => (hΦm _).aemeasurable) hL2 hGm
    (fun t ht => Eventually.of_forall fun z => by
      by_cases hz : z ∈ Metric.closedBall (x) R
      · rw [hG, Set.indicator_of_mem hz, hφ]
        have := hL.norm_sub_le (x + t • coord c, z) (x + (0 : ℝ) • coord c, z)
        refine this.trans (le_of_eq ?_)
        rw [Prod.norm_def]
        simp [norm_smul, mul_comm]
      · rw [hzero t ht z hz, hzero 0 (by simp) z hz]
        simp [hG, hz])
    (by
      filter_upwards [hx] with z hz using hz.hasLineDerivAt)
    (fun t _ => by simp only [hφ]; rw [h.norm, h.norm])
    A B
  have hone' : ∫⁻ z, ‖φ 0 z‖ₑ ^ 2 = 1 := by rw [hφ0]; exact hone
  rw [hone', mul_one] at key
  rw [hφ0] at key
  exact key

lemma enorm_sq_complex (a : ℂ) : ‖a‖ₑ ^ 2 = ‖a.re‖ₑ ^ 2 + ‖a.im‖ₑ ^ 2 := by
  rw [Flow.enorm_sq_eq_ofReal, Complex.sq_norm, Complex.normSq_apply, enorm_real_sq,
    enorm_real_sq, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), sq, sq]

lemma local_complex (h : LocFam (fun _ => r) b Φ) {c : Fin d} {x : X d}
    (hx : ∀ᵐ z, LineDifferentiableAt ℝ (fun x => Φ x z) x (coord c)) (A B : ℂ) :
    ∫⁻ z, ‖D Φ c x z • B + Φ x z • A‖ₑ ^ 2 =
      ‖A‖ₑ ^ 2 + ‖B‖ₑ ^ 2 * ∫⁻ z, ‖D Φ c x z‖ₑ ^ 2 := by
  have hm : Measurable (Φ x) :=
    h.bl.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hD : Measurable (D Φ c x) := (meas_D h c).comp measurable_prodMk_left
  have e : ∀ z, ‖D Φ c x z • B + Φ x z • A‖ₑ ^ 2 =
      ‖A.re * Φ x z + B.re * D Φ c x z‖ₑ ^ 2 + ‖A.im * Φ x z + B.im * D Φ c x z‖ₑ ^ 2 := by
    intro z
    rw [enorm_sq_complex]
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    congr 3 <;> ring
  simp_rw [e]
  have hmeas : Measurable fun z => ‖A.re * Φ x z + B.re * D Φ c x z‖ₑ ^ 2 :=
    (((hm.const_mul _).add (hD.const_mul _)).eNorm.pow_const 2)
  rw [lintegral_add_left hmeas,
    local_real h hx, local_real h hx, enorm_sq_complex A, enorm_sq_complex B]
  ring

end GCOT.CanLocal

