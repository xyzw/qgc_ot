import GCOT.Harriman
import GCOT.Strong
import GCOT.Coulomb2
import GCOT.PotMin

/-!
# Finiteness of the universal functional, for bosons and fermions

The state of `Harriman.lean` shows that `F^ħ(ρ) < ∞` if and only if `√ρ ∈ H¹(ℝ^d)` when the cost is bounded (first part of
`thm:support_bounded_quantum`), or when it is the Coulomb cost in dimension `d ≥ 2`. It also shows that `𝒯₀(ρ) < ∞` for fermions.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

variable {d q : ℕ} {ρ : Measure (X d)} {f : X d → ℝ} {s : Stat}

/-- The two definitions of `√ρ ∈ H¹(ℝ^d)`. -/
lemma SqrtH1.sqrtDens [IsFiniteMeasure ρ] (h : SqrtH1 ρ) : ∃ f, SqrtDens f ρ := by
  obtain ⟨u, h1, h2, h3, h4⟩ := h
  have hsq : ∫⁻ x, ‖u x‖ₑ ^ 2 ≠ ∞ := by
    have := measure_ne_top ρ univ
    rwa [h3, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at this
  refine ⟨u, h2, fun c => ⟨h1, hsq, ?_⟩, ?_, h1, hsq⟩
  · exact ne_top_of_le_ne_top h4.ne (Finset.single_le_sum (f := fun c => (transFlow (coord c)).energy u) (fun _ _ => zero_le) (Finset.mem_univ c))
  · rw [h3]; congr 1; ext1 x; exact Flow.enorm_real_sq _

lemma SqrtDens.sqrtH1 (h : SqrtDens f ρ) : SqrtH1 ρ := by
  refine ⟨f, h.meas, h.nonneg, ?_, lt_top_iff_ne_top.2 (ENNReal.sum_ne_top.2 fun c _ => (h.reg c).en)⟩
  rw [h.dens]; congr 1; ext1 x; exact (Flow.enorm_real_sq _).symm

lemma SqrtDens.fin (h : SqrtDens f ρ) : ρ univ ≠ ∞ := by
  rw [h.dens, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simpa only [Flow.enorm_real_sq] using h.sq

/-- The vacuum. -/
lemma exists_vacuum (d q : ℕ) (s : Stat) : ∃ Γ : GC d q s, Γ.tot = 1 ∧ Γ.dens = 0 ∧ Γ.kinetic = 0 ∧ ∀ w : X d → ℝ≥0∞, Γ.cost w = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := GC.smul_single (vacC d q s) 1 (fun _ => 0)
  have hd : (vacC d q s).dens = 0 := by
    rw [← Measure.measure_univ_eq_zero, Comp.dens_univ]; simp
  have hk : (vacC d q s).kinetic = 0 := by unfold Comp.kinetic kin; simp
  refine ⟨(GC.single 0 (vacC d q s)).smul fun _ => 1, by rw [h1, vacC_trace]; simp, by rw [h2, hd, smul_zero], by rw [h3, hk, mul_zero], fun w => ?_⟩
  rw [(GC.smul_single (vacC d q s) 1 w).2.2.2]
  unfold Comp.cost Comp.ex expect
  simp

/-- A state with a given density and a finite energy, for both statistics. -/
theorem exists_state [NeZero d] [NeZero q] (s : Stat) (h : SqrtDens f ρ) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w ρ ρ ≠ ∞) :
    ∃ Γ : GC d q s, Γ.tot = 1 ∧ Γ.dens = ρ ∧ Γ.kinetic ≠ ∞ ∧ Γ.cost w ≤ dirD w ρ ρ := by
  cases s with
  | fermion => exact exists_fermion h 0 hw hwe hD
  | boson =>
    by_cases h0 : ρ univ = 0
    · obtain ⟨Γ, h1, h2, h3, h4⟩ := exists_vacuum d q .boson
      exact ⟨Γ, h1, by rw [h2]; exact (Measure.measure_univ_eq_zero.1 h0).symm, by rw [h3]; exact ENNReal.zero_ne_top, by rw [h4]; exact zero_le⟩
    · obtain ⟨G, hG⟩ := exists_coherent (q := q) h h0
      refine ⟨G, hG.tot, hG.dens, by rw [hG.kinetic]; exact ENNReal.sum_ne_top.2 fun c _ => (h.reg c).en, ?_⟩
      rw [← hG.cost hw hwe]
      exact le_mul_of_one_le_left' (by norm_num)

/-- The smallest kinetic energy is finite. -/
theorem T0_ne_top [NeZero d] [NeZero q] (s : Stat) (h : SqrtDens f ρ) : T0 d q s ρ ≠ ∞ := by
  obtain ⟨Γ, h1, h2, h3, -⟩ := exists_state (q := q) s h (w := fun _ => 0) measurable_const (fun _ => rfl) (by simp [dirD])
  exact ne_top_of_le_ne_top h3 (T0_le h1 h2)

/-- `F^ħ(ρ) < ∞` if `√ρ ∈ H¹(ℝ^d)` and `D_w(ρ, ρ) < ∞`. -/
theorem universalF_lt_top_of_dirD [NeZero d] [NeZero q] [IsFiniteMeasure ρ] (ħ : ℝ) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (h : SqrtH1 ρ) (hD : dirD w ρ ρ ≠ ∞) : GC.universalF d q s ħ w ρ < ∞ := by
  obtain ⟨f, hf⟩ := h.sqrtDens
  obtain ⟨Γ, h1, h2, h3, h4⟩ := exists_state (q := q) s hf hw hwe hD
  refine lt_of_le_of_lt (iInf_le_of_le Γ (iInf_le_of_le h1 (iInf_le_of_le h2 le_rfl))) ?_
  show ENNReal.ofReal (ħ ^ 2) * Γ.kinetic + Γ.cost w < ∞
  have := ne_top_of_le_ne_top hD h4
  exact lt_top_iff_ne_top.2 (by finiteness)

/-- **Finiteness of `F^ħ(ρ)`** (first part of `thm:support_bounded_quantum`), for bosons and fermions: for a bounded cost, `F^ħ(ρ) < ∞` if and
only if `√ρ ∈ H¹(ℝ^d)`. -/
theorem universalF_lt_top_iff [NeZero d] [NeZero q] [IsFiniteMeasure ρ] {ħ : ℝ} (hħ : 0 < ħ) {w : X d → ℝ≥0∞} {M : ℝ} (hwM : ∀ x, w x ≤ ENNReal.ofReal M) :
    GC.universalF d q s ħ w ρ < ∞ ↔ SqrtH1 ρ := by
  refine ⟨sqrtH1_of_universalF_lt_top hħ, fun h => ?_⟩
  refine lt_of_le_of_lt ?_ (universalF_lt_top_of_dirD (q := q) (s := s) (ρ := ρ) ħ (w := fun _ => ENNReal.ofReal M) measurable_const (fun _ => rfl) h ?_)
  · refine iInf_mono fun Γ => iInf_mono fun _ => iInf_mono fun _ => ?_
    show _ * Γ.kinetic + Γ.cost w ≤ _ * Γ.kinetic + Γ.cost _
    gcongr
    refine tsum_le_tsum fun n => lintegral_mono fun z => ?_
    gcongr
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hwM _
  · unfold dirD
    simp only [lintegral_const]
    finiteness

/-- `F^ħ(ρ) < ∞` if and only if `√ρ ∈ H¹(ℝ^d)`, for the Coulomb cost in dimension `d ≥ 2`. -/
theorem universalF_coul_lt_top_iff [NeZero q] [IsFiniteMeasure ρ] (hd : 2 ≤ d) {ħ : ℝ} (hħ : 0 < ħ) :
    GC.universalF d q s ħ coul ρ < ∞ ↔ SqrtH1 ρ := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨sqrtH1_of_universalF_lt_top hħ, fun h => universalF_lt_top_of_dirD ħ measurable_coul coul_neg h ?_⟩
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (coulSup_lt_top hd h).ne) (coulD_le ρ ρ)

end GCOT
