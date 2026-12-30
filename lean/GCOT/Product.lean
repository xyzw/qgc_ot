import GCOT.Stability

/-!
# Product wave functions

For `F₁, ..., Fₙ` functions of one particle we compute the mass and the kinetic energy of `F₁ ⊗ ... ⊗ Fₙ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {n : ℕ}

/-- The translations of one particle with spin. -/
noncomputable def ptFlow (d q : ℕ) (v : X d) : Flow (Pt d q) (ptMeas d q) where
  act t := Pt.shift (t • v)
  act_zero z := by simp [Pt.shift]
  act_add s t z := by simp [Pt.shift, add_smul, add_comm, add_left_comm]
  mp t := Pt.measurePreserving_shift _

/-- The translations of `ℝ^d`. -/
noncomputable def trFlow (d : ℕ) (v : X d) : Flow (X d) volume where
  act t x := x + t • v
  act_zero z := by simp
  act_add s t z := by simp only [add_smul]; abel
  mp t := measurePreserving_add_right volume _

/-- The product wave function. -/
noncomputable def prodW (F : Fin n → Pt d q → ℝ) (z : Fin n → Pt d q) : ℝ := ∏ j, F j (z j)

/-- Integrals of products. -/
lemma lintegral_pi_prod {α : Type*} [MeasurableSpace α] : ∀ {n : ℕ} (μ : Fin n → Measure α)
    [∀ i, SigmaFinite (μ i)] {f : Fin n → α → ℝ≥0∞}, (∀ j, Measurable (f j)) →
    ∫⁻ z, ∏ j, f j (z j) ∂(Measure.pi μ) = ∏ j, ∫⁻ x, f j x ∂(μ j)
  | 0, μ, _, f, _ => by simp
  | n + 1, μ, _, f, hf => by
    have hmp := measurePreserving_piFinSuccAbove μ 0
    have hm : Measurable fun y : α × (Fin n → α) => f 0 y.1 * ∏ j : Fin n, f j.succ (y.2 j) :=
      ((hf 0).comp measurable_fst).mul (Finset.measurable_fun_prod _ fun j _ =>
        (hf _).comp ((measurable_pi_apply j).comp measurable_snd))
    have h1 := hmp.lintegral_comp hm
    have h2 : ∫⁻ z, ∏ j, f j (z j) ∂(Measure.pi μ)
        = ∫⁻ z, (fun y : α × (Fin n → α) => f 0 y.1 * ∏ j : Fin n, f j.succ (y.2 j))
          (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0 z) ∂(Measure.pi μ) := by
      refine lintegral_congr fun z => ?_
      rw [Fin.prod_univ_succ]; rfl
    have h3 : Measurable fun y : Fin n → α => ∏ j : Fin n, f j.succ (y j) :=
      Finset.measurable_fun_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
    rw [h2, h1, lintegral_prod_mul (hf 0).aemeasurable h3.aemeasurable, Fin.prod_univ_succ]
    congr 1
    exact lintegral_pi_prod (fun j : Fin n => μ ((0 : Fin (n + 1)).succAbove j)) fun j => hf _

lemma enorm_prod_real {ι : Type*} (T : Finset ι) (f : ι → ℝ) : ‖∏ j ∈ T, f j‖ₑ = ∏ j ∈ T, ‖f j‖ₑ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, ih]

variable {F : Fin n → Pt d q → ℝ}

lemma measurable_prodW (hF : ∀ j, Measurable (F j)) : Measurable (prodW F) :=
  Finset.measurable_fun_prod _ fun j _ => (hF j).comp (measurable_pi_apply j)

lemma enorm_prodW_sq (z : Fin n → Pt d q) : ‖prodW F z‖ₑ ^ 2 = ∏ j, ‖F j (z j)‖ₑ ^ 2 := by
  unfold prodW
  rw [Finset.prod_pow, enorm_prod_real]

lemma lintegral_prodW_sq (hF : ∀ j, Measurable (F j)) :
    ∫⁻ z, ‖prodW F z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) = ∏ j, ∫⁻ p, ‖F j p‖ₑ ^ 2 ∂(ptMeas d q) := by
  simp only [enorm_prodW_sq]
  exact lintegral_pi_prod _ fun j => (hF j).eNorm.pow_const 2

lemma energy_prodW (hF : ∀ j, Measurable (F j)) (i : Fin n) (v : X d) :
    (partFlow d q (Fin n) i v).energy (prodW F)
      = (∏ j ∈ Finset.univ.erase i, ∫⁻ p, ‖F j p‖ₑ ^ 2 ∂(ptMeas d q)) * (ptFlow d q v).energy (F i) := by
  unfold Flow.energy
  rw [ENNReal.mul_iSup]
  congr 1; ext1 k
  unfold Flow.quot Flow.incr
  have hG : ∀ z : Fin n → Pt d q,
      ‖prodW F ((partFlow d q (Fin n) i v).act (step k) z) - prodW F z‖ₑ ^ 2
        = ∏ j, (if j = i then ‖F i ((ptFlow d q v).act (step k) (z j)) - F i (z j)‖ₑ ^ 2
            else ‖F j (z j)‖ₑ ^ 2) := by
    intro z
    have h1 : prodW F ((partFlow d q (Fin n) i v).act (step k) z) - prodW F z
        = (F i ((ptFlow d q v).act (step k) (z i)) - F i (z i)) * ∏ j ∈ Finset.univ.erase i, F j (z j) := by
      unfold prodW
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        sub_mul]
      congr 2
      · show F i (moveOne i (step k • v) z i) = _
        rw [moveOne_same]; rfl
      · refine Finset.prod_congr rfl fun j hj => ?_
        show F j (moveOne i (step k • v) z j) = _
        rw [moveOne_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h1, eNorm_mul, mul_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl,
      enorm_prod_real, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  have hm : ∀ j, Measurable fun p : Pt d q =>
      if j = i then ‖F i ((ptFlow d q v).act (step k) p) - F i p‖ₑ ^ 2 else ‖F j p‖ₑ ^ 2 := by
    intro j
    split_ifs
    · exact (((hF i).comp ((ptFlow d q v).mp _).measurable).sub (hF i)).eNorm.pow_const 2
    · exact (hF j).eNorm.pow_const 2
  have h2 : ∫⁻ z, ‖prodW F ((partFlow d q (Fin n) i v).act (step k) z) - prodW F z‖ₑ ^ 2
      ∂(confMeas d q (Fin n)) = (∏ j ∈ Finset.univ.erase i, ∫⁻ p, ‖F j p‖ₑ ^ 2 ∂(ptMeas d q))
        * ∫⁻ p, ‖F i ((ptFlow d q v).act (step k) p) - F i p‖ₑ ^ 2 ∂(ptMeas d q) := by
    simp only [hG]
    rw [show confMeas d q (Fin n) = Measure.pi fun _ => ptMeas d q from rfl,
      lintegral_pi_prod _ hm,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
    simp only [ite_true]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by simp only [ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [h2]; ring

/-- The energy of a function which does not depend on the spin. -/
lemma energy_ptFlow {g : X d → ℝ} (hg : Measurable g) (v : X d) :
    (ptFlow d q v).energy (fun p => g p.1) = q * (trFlow d v).energy g := by
  unfold Flow.energy
  rw [ENNReal.mul_iSup]
  congr 1; ext1 k
  unfold Flow.quot Flow.incr
  have hm : Measurable fun x => ‖g (x + step k • v) - g x‖ₑ ^ 2 :=
    ((hg.comp (measurable_add_const _)).sub hg).eNorm.pow_const 2
  have h : ∫⁻ p : Pt d q, ‖g ((ptFlow d q v).act (step k) p).1 - g p.1‖ₑ ^ 2 ∂(ptMeas d q)
      = q * ∫⁻ x, ‖g (x + step k • v) - g x‖ₑ ^ 2 := by
    show ∫⁻ p : Pt d q, ‖g (p.1 + step k • v) - g p.1‖ₑ ^ 2 ∂(ptMeas d q) = _
    unfold ptMeas
    rw [lintegral_prod (fun p : X d × Fin q => ‖g (p.1 + step k • v) - g p.1‖ₑ ^ 2)
      (hm.comp measurable_fst).aemeasurable]
    simp only [lintegral_const, Measure.count_univ]
    rw [lintegral_mul_const _ hm, mul_comm]; simp
  rw [h]; show _ = (q : ℝ≥0∞) * (4 ^ k * ∫⁻ x, ‖g (x + step k • v) - g x‖ₑ ^ 2)
  ring

lemma lintegral_ptMeas_fst {g : X d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p : Pt d q, g p.1 ∂(ptMeas d q) = q * ∫⁻ x, g x := by
  unfold ptMeas
  rw [lintegral_prod (fun p : X d × Fin q => g p.1) (hg.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.count_univ]
  rw [lintegral_mul_const _ hg, mul_comm]; simp

/-- The probability law of one factor. -/
noncomputable def ptLaw (g : Pt d q → ℝ) : Measure (Pt d q) :=
  (ptMeas d q).withDensity fun p => ‖g p‖ₑ ^ 2

lemma ptLaw_univ (g : Pt d q → ℝ) : ptLaw g univ = ∫⁻ p, ‖g p‖ₑ ^ 2 ∂(ptMeas d q) := by
  unfold ptLaw; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

lemma isFinite_ptLaw {g : Pt d q → ℝ} (h : ∫⁻ p, ‖g p‖ₑ ^ 2 ∂(ptMeas d q) ≠ ∞) :
    IsFiniteMeasure (ptLaw g) := ⟨by rw [ptLaw_univ]; exact h.lt_top⟩

lemma law_prodW (hF : ∀ j, Measurable (F j)) (hf : ∀ j, ∫⁻ p, ‖F j p‖ₑ ^ 2 ∂(ptMeas d q) ≠ ∞) :
    (confMeas d q (Fin n)).withDensity (fun z => ‖prodW F z‖ₑ ^ 2) = Measure.pi fun j => ptLaw (F j) := by
  have := fun j => isFinite_ptLaw (hf j)
  symm
  refine Measure.pi_eq fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), ← lintegral_indicator (MeasurableSet.univ_pi hS)]
  have h1 : ∀ z : Fin n → Pt d q, (univ.pi S).indicator (fun z => ‖prodW F z‖ₑ ^ 2) z
      = ∏ j, (S j).indicator (fun p => ‖F j p‖ₑ ^ 2) (z j) := by
    intro z
    by_cases hz : z ∈ univ.pi S
    · rw [indicator_of_mem hz, enorm_prodW_sq]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [indicator_of_mem (hz j (mem_univ j))]
    · rw [indicator_of_notMem hz]
      have : ∃ j, z j ∉ S j := by simpa [Set.mem_pi] using hz
      obtain ⟨j, hj⟩ := this
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)).symm
  simp only [h1]
  rw [show confMeas d q (Fin n) = Measure.pi fun _ => ptMeas d q from rfl, lintegral_pi_prod _ fun j =>
    ((hF j).eNorm.pow_const 2).indicator (hS j)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [lintegral_indicator (hS j)]
  unfold ptLaw
  rw [withDensity_apply _ (hS j)]

/-- The law of two coordinates of a product of probability measures. -/
lemma map_pair_pi {α : Type*} [MeasurableSpace α] (ν : Fin n → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    {i j : Fin n} (hij : i ≠ j) : (Measure.pi ν).map (fun z => (z i, z j)) = (ν i).prod (ν j) := by
  have h : ProbabilityTheory.IndepFun (fun z : Fin n → α => z i) (fun z => z j) (Measure.pi ν) :=
    (ProbabilityTheory.iIndepFun_pi (μ := ν) (X := fun _ => id) fun i => aemeasurable_id).indepFun hij
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable] at h
  have e : ∀ i, (Measure.pi ν).map (fun z => z i) = ν i := fun i => (measurePreserving_eval ν i).map_eq
  rw [e, e] at h
  exact h

end GCOT
