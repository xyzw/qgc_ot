import GCOT.FinLower
import GCOT.LimL1
import GCOT.Marked

/-!
# The strongly quantum limit for bosons

`thm:str_limit`: `F^ħ(ρ) - ħ² ∫ |∇√ρ|²` converges to the minimum `𝓜(λ_1, ..., λ_L)` of a finite-dimensional grand-canonical problem on the
connected components of `{ρ > 0}`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

variable {d q L : ℕ} {f : X d → ℝ} {ρ : Measure (X d)} {U : Fin L → Set (X d)} {w : X d → ℝ≥0∞}

/-- A positive lower semi-continuous cost is super-stable. -/
lemma superStable_of_pos (hwl : LowerSemicontinuous w) (hw0 : ∀ x, w x ≠ 0) (hwe : ∀ x, w (-x) = w x) : SuperStable (pairC w) := by
  obtain ⟨y, -, hy⟩ := LowerSemicontinuousOn.exists_isMinOn (s := Metric.closedBall (0 : X d) 1) ⟨0, by simp⟩ (isCompact_closedBall _ _)
    (hwl.lowerSemicontinuousOn _)
  refine superStable_pairC hwe one_pos (hw0 y) fun x hx => ?_
  exact hy (by rw [mem_closedBall_zero_iff]; exact hx.le)

namespace IsComps

variable (hU : IsComps f ρ U)
include hU

/-- There is an admissible probability, and the smallest kinetic energy is the von Weizsäcker energy. -/
lemma exists_weiz [NeZero q] [NeZero L] : ∃ G : GC d q .boson, G.tot = 1 ∧ G.dens = ρ ∧ G.kinetic = weiz f ∧
    ∀ w : X d → ℝ≥0∞, Measurable w → (∀ x, w (-x) = w x) → 2 * G.cost w = dirD w ρ ρ := by
  have h0 : ρ univ ≠ 0 := fun h => hU.lam_ne_zero 0 (measure_mono_null (subset_univ _) h)
  obtain ⟨G, hG⟩ := exists_coherent (q := q) hU.sq h0
  exact ⟨G, hG.tot, hG.dens, hG.kinetic, fun w hw hwe => hG.cost hw hwe⟩

lemma T0_eq [NeZero q] [NeZero L] : T0 d q .boson ρ = weiz f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨G, h1, h2, h3, -⟩ := hU.exists_weiz (q := q)
    exact (T0_le h1 h2).trans h3.le
  · exact le_iInf fun Γ => le_iInf fun _ => le_iInf fun hd => hU.weiz_le_kinetic hd

/-- **The finite-dimensional problem** describes the states with the smallest kinetic energy. -/
theorem m0_eq [NeZero q] [NeZero L] (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) :
    m0 d q .boson (pairC w) ρ = finM (fun l => ρ (U l)) (Acomp w ρ U) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun m => le_iInf fun hm => ?_
    obtain ⟨Γ, h1, h2, h3, h4⟩ := hU.exists_trial_fin (q := q) hm
    have h5 : Γ.kinetic = T0 d q .boson ρ := le_antisymm (h3.trans hU.T0_eq.ge) (T0_le h1 h2)
    exact (m0_le h1 h2 h5).trans (h4 w hw hwe).le
  · refine le_iInf fun Γ => le_iInf fun ht => le_iInf fun hd => le_iInf fun hk => ?_
    rw [hU.T0_eq] at hk
    have h1 : Γ.costE (pairC w) = Γ.cost w := rfl
    rw [h1, hU.cost_eq hd hk hw hwe]
    exact iInf_le_of_le (Γ.cntLaw U) (iInf_le _ (Γ.cntLaw_adm hU.meas ht hd))

lemma m0_ne_top [NeZero q] [NeZero L] (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w ρ ρ ≠ ∞) : m0 d q .boson (pairC w) ρ ≠ ∞ := by
  obtain ⟨G, h1, h2, h3, h4⟩ := hU.exists_weiz (q := q)
  have h5 : G.costE (pairC w) ≠ ∞ := by
    show G.cost w ≠ ∞
    intro h
    have := h4 w hw hwe
    rw [h, ENNReal.mul_top two_ne_zero] at this
    exact hD this.symm
  exact ne_top_of_le_ne_top h5 (m0_le h1 h2 (h3.trans hU.T0_eq.symm))

/-- The law of the numbers of particles only involves one sector. -/
lemma cntLaw_eq {s : Stat} {Γ : GC d q s} (hd : Γ.dens = ρ) (ν : Fin L → ℕ) :
    Γ.cntLaw U ν = (Γ (∑ l, ν l)).ex fun z => ({ν} : Set (Fin L → ℕ)).indicator 1 (cntU U z) := by
  unfold GC.cntLaw
  refine tsum_eq_single _ fun n hn => ?_
  have hUm : MeasurableSet (⋃ l, U l) := MeasurableSet.iUnion fun l => hU.meas l
  have hd0 : (Γ n).dens (⋃ l, U l)ᶜ = 0 := by
    have h1 : Γ.dens (⋃ l, U l)ᶜ = 0 := by rw [hd]; exact hU.compl_zero
    exact le_antisymm (h1 ▸ (Measure.le_sum (fun n => (Γ n).dens) n) _) zero_le
  rw [← (Γ n).lintegral_law (measurable_comp_cntU hU.meas _)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [(Γ n).ae_mem hUm hd0] with z hz
  choose τ hτ using fun i => mem_iUnion.1 (hz i)
  have h1 : cntU U z ≠ ν := fun h => hn (by rw [← h, cntU_eq hU.disj hτ, sum_cnt])
  exact indicator_of_notMem (by simpa using h1) _

end IsComps

/-! ### The law of the particles -/

/-- The law `p_l` of one particle in the component `U_l`. -/
noncomputable def compLaw (ρ : Measure (X d)) (U : Fin L → Set (X d)) (l : Fin L) : Measure (X d) := (ρ (U l))⁻¹ • ρ.restrict (U l)

namespace IsComps

variable (hU : IsComps f ρ U) {s : Stat} {Γ : GC d q s}
include hU

lemma isProb_compLaw (l : Fin L) : IsProbabilityMeasure (compLaw ρ U l) := ⟨by
  unfold compLaw
  rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel (hU.lam_ne_zero l) (hU.lam_ne_top l)]⟩

/-- The event that the particle `i` is in the component `τ i`, for all `i`. -/
noncomputable def _root_.GCOT.boxU (U : Fin L → Set (X d)) {n : ℕ} (τ : Fin n → Fin L) (z : Fin n → Pt d q) : ℝ≥0∞ :=
  ∏ i, (U (τ i)).indicator 1 (z i).1

/-- Independence in a given box, one particle after the other. -/
lemma box_step (hd : Γ.dens = ρ) (hk : Γ.kinetic = weiz f) {n : ℕ} (τ : Fin n → Fin L) {S : Fin n → Set (X d)} (hS : ∀ i, MeasurableSet (S i))
    (T : Finset (Fin n)) :
    (Γ n).ex (fun z => ∏ i, if i ∈ T then (S i ∩ U (τ i)).indicator 1 (z i).1 else (U (τ i)).indicator 1 (z i).1)
      = (∏ i ∈ T, compLaw ρ U (τ i) (S i)) * (Γ n).ex (boxU U τ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, ite_false, Finset.prod_empty, one_mul]; rfl
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, mul_assoc, ← ih]
    cases n with
    | zero => exact i.elim0
    | succ m =>
      have hI : ∀ A : Set (X d), MeasurableSet A → Measurable (A.indicator (1 : X d → ℝ≥0∞)) := fun A hA => measurable_one.indicator hA
      have hSU : ∀ j, MeasurableSet (S j ∩ U (τ j)) := fun j => (hS j).inter (hU.meas _)
      -- the other particles
      let W : (Γ (m + 1)).Ω × (Fin (m + 1) → Pt d q) → ℝ≥0∞ := fun z =>
        ∏ j ∈ Finset.univ.erase i, if j ∈ T then (S j ∩ U (τ j)).indicator 1 (z.2 j).1 else (U (τ j)).indicator 1 (z.2 j).1
      have hp : ∀ j : Fin (m + 1), Measurable fun z : (Γ (m + 1)).Ω × (Fin (m + 1) → Pt d q) => (z.2 j).1 := fun j =>
        measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
      have hW : Measurable W := by
        refine Finset.measurable_fun_prod _ fun j _ => ?_
        split_ifs
        · exact (hI _ (hSU j)).comp (hp j)
        · exact (hI _ (hU.meas _)).comp (hp j)
      have hWi : IndepOf i W := by
        intro y x x'
        refine Finset.prod_congr rfl fun j hj => ?_
        have e := indepOf_eval (Ω := (Γ (m + 1)).Ω) (d := d) (q := q) (Finset.ne_of_mem_erase hj) y x x'
        simp only at e
        rw [e]
      have h1 := PS.resample_prod hU.sq.meas (Γ (m + 1)).meas (hU.prod_struct hd hk m i (τ i)) hW hWi
        (φ := (S i ∩ U (τ i)).indicator 1) (φ' := (U (τ i)).indicator 1) (hI _ (hSU i))
        (fun x hx => indicator_of_notMem (fun h : x ∈ S i ∩ U (τ i) => hx h.2) _) (hI _ (hU.meas _)) (fun x hx => indicator_of_notMem hx _)
      rw [hU.massR_eq (hI _ (hU.meas _)), hU.massR_eq (hI _ (hSU i)), lintegral_indicator_one (hU.meas _), lintegral_indicator_one (hSU i)] at h1
      have q2 : ∀ z : Fin (m + 1) → Pt d q, (∏ j, if j ∈ insert i T then (S j ∩ U (τ j)).indicator (1 : X d → ℝ≥0∞) (z j).1 else (U (τ j)).indicator 1 (z j).1)
          = (S i ∩ U (τ i)).indicator 1 (z i).1 * ∏ j ∈ Finset.univ.erase i, if j ∈ T then (S j ∩ U (τ j)).indicator 1 (z j).1 else (U (τ j)).indicator 1 (z j).1 := by
        intro z
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left (Finset.mem_insert_self i T)]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have : j ∈ insert i T ↔ j ∈ T := by rw [Finset.mem_insert]; exact or_iff_right (Finset.ne_of_mem_erase hj)
        simp only [this]
      have q3 : ∀ z : Fin (m + 1) → Pt d q, (∏ j, if j ∈ T then (S j ∩ U (τ j)).indicator (1 : X d → ℝ≥0∞) (z j).1 else (U (τ j)).indicator 1 (z j).1)
          = (U (τ i)).indicator 1 (z i).1 * ∏ j ∈ Finset.univ.erase i, if j ∈ T then (S j ∩ U (τ j)).indicator 1 (z j).1 else (U (τ j)).indicator 1 (z j).1 := by
        intro z
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_right hi]
      have h2 : (Γ (m + 1)).ex (fun z => ∏ j, if j ∈ insert i T then (S j ∩ U (τ j)).indicator 1 (z j).1 else (U (τ j)).indicator 1 (z j).1)
          = ∫⁻ z, (S i ∩ U (τ i)).indicator 1 (z.2 i).1 * W z * ‖(Γ (m + 1)).ψ z‖ₑ ^ 2 ∂((Γ (m + 1)).μ.prod (confMeas d q (Fin (m + 1)))) := by
        unfold Comp.ex expect
        refine lintegral_congr fun z => ?_
        congr 1
        exact q2 z.2
      have h3 : (Γ (m + 1)).ex (fun z => ∏ j, if j ∈ T then (S j ∩ U (τ j)).indicator 1 (z j).1 else (U (τ j)).indicator 1 (z j).1)
          = ∫⁻ z, (U (τ i)).indicator 1 (z.2 i).1 * W z * ‖(Γ (m + 1)).ψ z‖ₑ ^ 2 ∂((Γ (m + 1)).μ.prod (confMeas d q (Fin (m + 1)))) := by
        unfold Comp.ex expect
        refine lintegral_congr fun z => ?_
        congr 1
        exact q3 z.2
      rw [h2, h3]
      unfold compLaw
      rw [smul_apply, Measure.restrict_apply (hS i), smul_eq_mul, mul_assoc, ← h1, ← mul_assoc,
        ENNReal.inv_mul_cancel (hU.lam_ne_zero _) (hU.lam_ne_top _), one_mul]

/-- **The law of the particles** in a state with the smallest kinetic energy. -/
theorem plaw_eq (hd : Γ.dens = ρ) (hk : Γ.kinetic = weiz f) (n : ℕ) :
    (Γ n).plaw = ∑ τ : Fin n → Fin L, (Γ n).ex (boxU U τ) • Measure.pi fun i => compLaw ρ U (τ i) := by
  have hpr := hU.isProb_compLaw
  have hfin : IsFiniteMeasure (Γ n).plaw := ⟨by rw [(Γ n).plaw_univ]; exact (Γ n).trace_ne_top.lt_top⟩
  have hUm : MeasurableSet (⋃ l, U l) := MeasurableSet.iUnion fun l => hU.meas l
  have hd0 : (Γ n).dens (⋃ l, U l)ᶜ = 0 := by
    have h1 : Γ.dens (⋃ l, U l)ᶜ = 0 := by rw [hd]; exact hU.compl_zero
    exact le_antisymm (h1 ▸ (Measure.le_sum (fun n => (Γ n).dens) n) _) zero_le
  have hI : ∀ A : Set (X d), MeasurableSet A → Measurable (A.indicator (1 : X d → ℝ≥0∞)) := fun A hA => measurable_one.indicator hA
  have hp : ∀ j : Fin n, Measurable fun z : Fin n → Pt d q => (z j).1 := fun j => by fun_prop
  -- products of sets
  have key : ∀ S : Fin n → Set (X d), (∀ i, MeasurableSet (S i)) →
      (Γ n).plaw (univ.pi S) = (∑ τ : Fin n → Fin L, (Γ n).ex (boxU U τ) • Measure.pi fun i => compLaw ρ U (τ i)) (univ.pi S) := by
    intro S hS
    have hSm := MeasurableSet.univ_pi hS
    have hm1 : ∀ τ : Fin n → Fin L, Measurable fun z : Fin n → Pt d q => ∏ i, (S i ∩ U (τ i)).indicator (1 : X d → ℝ≥0∞) (z i).1 := fun τ =>
      Finset.measurable_fun_prod _ fun i _ => (hI _ ((hS i).inter (hU.meas _))).comp (hp i)
    have e1 : (Γ n).plaw (univ.pi S) = ∑ τ : Fin n → Fin L, (Γ n).ex fun z => ∏ i, (S i ∩ U (τ i)).indicator 1 (z i).1 := by
      have hm2 : Measurable fun z : Fin n → Pt d q => (univ.pi S).indicator (1 : (Fin n → X d) → ℝ≥0∞) (pos z) :=
        (measurable_one.indicator hSm).comp measurable_pos
      rw [← lintegral_indicator_one hSm, (Γ n).lintegral_plaw' (measurable_one.indicator hSm), ← (Γ n).lintegral_law hm2]
      simp only [← (Γ n).lintegral_law (hm1 _)]
      rw [← lintegral_finsetSum _ fun τ _ => hm1 τ]
      refine lintegral_congr_ae ?_
      filter_upwards [(Γ n).ae_mem hUm hd0] with z hz
      have a1 : (univ.pi S).indicator (1 : (Fin n → X d) → ℝ≥0∞) (pos z) = ∏ i, (S i).indicator (1 : X d → ℝ≥0∞) (z i).1 := by
        by_cases h : pos z ∈ univ.pi S
        · rw [indicator_of_mem h]
          refine (Finset.prod_eq_one fun i _ => ?_).symm
          exact indicator_of_mem (show (z i).1 ∈ S i from h i (mem_univ i)) _
        · rw [indicator_of_notMem h]
          have : ∃ i, (z i).1 ∉ S i := by
            by_contra hc
            push Not at hc
            exact h fun i _ => hc i
          obtain ⟨i, hi⟩ := this
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
      have a2 : ∀ i, (S i).indicator (1 : X d → ℝ≥0∞) (z i).1 = ∑ l, (S i ∩ U l).indicator 1 (z i).1 := by
        intro i
        obtain ⟨l₀, hl₀⟩ := mem_iUnion.1 (hz i)
        have := sum_ind hU.disj hl₀ fun _ => (S i).indicator (1 : X d → ℝ≥0∞) (z i).1
        refine this.symm.trans (Finset.sum_congr rfl fun l _ => ?_)
        rw [inter_indicator_one]; rfl
      rw [a1, Finset.prod_congr rfl fun i _ => a2 i, Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [e1, sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h2 := hU.box_step hd hk τ hS Finset.univ
    simp only [Finset.mem_univ, ite_true] at h2
    rw [h2, smul_apply, smul_eq_mul, Measure.pi_pi, mul_comm]
  have hfin2 : ∀ τ : Fin n → Fin L, (Γ n).ex (boxU U τ) ≠ ∞ := by
    intro τ
    refine ne_top_of_le_ne_top (Γ n).trace_ne_top ?_
    rw [(Γ n).trace_eq_ex]
    unfold Comp.ex expect
    refine lintegral_mono fun z => mul_le_mul_left ?_ _
    exact Finset.prod_le_one fun i _ => indicator_le_self' (fun _ _ => zero_le) _
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨S, hS, rfl⟩
    exact key S fun i => hS i (mem_univ i)
  · have := key (fun _ => univ) fun _ => MeasurableSet.univ
    rwa [pi_univ] at this

omit hU in
/-- Two assignments with the same numbers differ by a permutation. -/
lemma _root_.GCOT.exists_perm_of_cnt {n : ℕ} {τ τ' : Fin n → Fin L} (h : cntT τ = cntT τ') : ∃ π : Equiv.Perm (Fin n), τ' = τ ∘ π := by
  classical
  have e : ∀ l, Nonempty ({i // τ' i = l} ≃ {i // τ i = l}) := fun l => by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    exact (congrFun h l).symm
  refine ⟨Equiv.ofFiberEquiv fun l => (e l).some, ?_⟩
  ext1 i
  exact (Equiv.ofFiberEquiv_map (fun l => (e l).some) i).symm

omit hU in
lemma box_perm (hm : ∀ l, MeasurableSet (U l)) {n : ℕ} (C : Comp d q s n) (τ : Fin n → Fin L) (π : Equiv.Perm (Fin n)) : C.ex (boxU U (τ ∘ π)) = C.ex (boxU U τ) := by
  have hF : ∀ τ : Fin n → Fin L, Measurable fun x : Fin n → X d => ∏ i, (U (τ i)).indicator (1 : X d → ℝ≥0∞) (x i) := fun τ =>
    Finset.measurable_fun_prod _ fun i _ => (measurable_one.indicator (hm _)).comp (measurable_pi_apply i)
  have h1 : ∀ τ : Fin n → Fin L, C.ex (boxU U τ) = ∫⁻ x, ∏ i, (U (τ i)).indicator (1 : X d → ℝ≥0∞) (x i) ∂C.plaw := fun τ =>
    (C.lintegral_plaw' (hF τ)).symm
  rw [h1, h1, ← C.lintegral_plaw_perm π (hF (τ ∘ π))]
  refine lintegral_congr fun x => ?_
  exact Equiv.prod_comp π fun i => (U (τ i)).indicator (1 : X d → ℝ≥0∞) (x i)

/-- The weights of the boxes. -/
lemma box_weight (hd : Γ.dens = ρ) {n : ℕ} (τ : Fin n → Fin L) :
    ((Finset.univ.filter fun τ' : Fin n → Fin L => cntT τ' = cntT τ).card : ℝ≥0∞) * (Γ n).ex (boxU U τ) = Γ.cntLaw U (cntT τ) := by
  classical
  have hUm : MeasurableSet (⋃ l, U l) := MeasurableSet.iUnion fun l => hU.meas l
  have hd0 : (Γ n).dens (⋃ l, U l)ᶜ = 0 := by
    have h1 : Γ.dens (⋃ l, U l)ᶜ = 0 := by rw [hd]; exact hU.compl_zero
    exact le_antisymm (h1 ▸ (Measure.le_sum (fun n => (Γ n).dens) n) _) zero_le
  have hbm : ∀ τ : Fin n → Fin L, Measurable (boxU (q := q) U τ) := fun τ =>
    Finset.measurable_fun_prod _ fun i _ => (measurable_one.indicator (hU.meas _)).comp (measurable_fst.comp (measurable_pi_apply i))
  have h1 : ∀ τ' ∈ Finset.univ.filter (fun τ' : Fin n → Fin L => cntT τ' = cntT τ), (Γ n).ex (boxU U τ') = (Γ n).ex (boxU U τ) := fun τ' hτ' => by
    obtain ⟨π, rfl⟩ := exists_perm_of_cnt (Finset.mem_filter.1 hτ').2.symm
    exact box_perm hU.meas _ τ π
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl h1]
  have h2 : Γ.cntLaw U (cntT τ) = (Γ n).ex fun z => ({cntT τ} : Set (Fin L → ℕ)).indicator 1 (cntU U z) := by
    rw [hU.cntLaw_eq hd]
    have : ∀ k, k = n → (Γ k).ex (fun z => ({cntT τ} : Set (Fin L → ℕ)).indicator 1 (cntU U z)) = (Γ n).ex fun z => ({cntT τ} : Set (Fin L → ℕ)).indicator 1 (cntU U z) := by
      rintro k rfl; rfl
    exact this _ (sum_cnt τ)
  rw [h2, ← (Γ n).lintegral_law (measurable_comp_cntU hU.meas _)]
  simp only [← (Γ n).lintegral_law (hbm _)]
  rw [← lintegral_finsetSum _ fun τ' _ => hbm τ']
  refine lintegral_congr_ae ?_
  filter_upwards [(Γ n).ae_mem hUm hd0] with z hz
  choose τ₀ hτ₀ using fun i => mem_iUnion.1 (hz i)
  have h3 : ∀ τ', boxU U τ' z = if τ' = τ₀ then 1 else 0 := by
    intro τ'
    unfold boxU
    split_ifs with h
    · subst h
      exact Finset.prod_eq_one fun i _ => indicator_of_mem (hτ₀ i) _
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem (fun h' => (hU.disj hi).le_bot ⟨h', hτ₀ i⟩) _)
  simp only [h3]
  rw [Finset.sum_ite_eq', cntU_eq hU.disj hτ₀]
  by_cases h : cntT τ₀ = cntT τ
  · rw [ite_eq_left (by simp [h]), indicator_of_mem (by simpa using h)]; rfl
  · rw [ite_eq_right (by simp [h]), indicator_of_notMem (by simpa using h)]

/-- **The law of the particles**, in terms of the law of the numbers of particles in the components: this is
`∑_{|ν| = n} m_ν Sym(p_1^{⊗ν_1} ⊗ ⋯ ⊗ p_L^{⊗ν_L})`. -/
theorem plaw_form (hd : Γ.dens = ρ) (hk : Γ.kinetic = weiz f) (n : ℕ) :
    (Γ n).plaw = ∑ τ : Fin n → Fin L, (((Finset.univ.filter fun τ' : Fin n → Fin L => cntT τ' = cntT τ).card : ℝ≥0∞)⁻¹ * Γ.cntLaw U (cntT τ)) •
      Measure.pi fun i => compLaw ρ U (τ i) := by
  rw [hU.plaw_eq hd hk]
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 1
  rw [← hU.box_weight hd τ, ← mul_assoc, ENNReal.inv_mul_cancel ?_ (ENNReal.natCast_ne_top _), one_mul]
  exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨τ, by simp⟩)

end IsComps

lemma GC.IsMinimizer.energyE_eq {s : Stat} {Γ : GC d q s} {ħ : ℝ} (h : Γ.IsMinimizer ħ w) :
    Γ.energyE ħ (pairC w) = universalE d q s ħ (pairC w) Γ.dens := by
  refine le_antisymm ?_ (universalE_le h.tot_eq rfl ħ)
  refine le_iInf fun Γ' => le_iInf fun h1 => le_iInf fun h2 => ?_
  rw [GC.energyE_pairC, GC.energyE_pairC]
  exact h.min Γ' h1 h2

/-- **The strongly quantum limit for bosons** (`thm:str_limit`). -/
theorem str_limit [NeZero q] [NeZero L] (hU : IsComps f ρ U) (hwl : LowerSemicontinuous w) (hw0 : ∀ x, w x ≠ 0) (hwe : ∀ x, w (-x) = w x)
    (hD : dirD w ρ ρ ≠ ∞) :
    Tendsto (fun ħ : ℝ => GC.universalF d q .boson ħ w ρ - ENNReal.ofReal (ħ ^ 2) * weiz f) atTop
      (𝓝 (finM (fun l => ρ (U l)) (Acomp w ρ U))) ∧
    ∀ (h : ℕ → ℝ), Tendsto h atTop atTop → ∀ Γ : ℕ → GC d q .boson, (∀ k, (Γ k).IsMinimizer (h k) w) → (∀ k, (Γ k).dens = ρ) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Γ' : GC d q .boson) (m : (Fin L → ℕ) → ℝ≥0∞),
        AdmM (fun l => ρ (U l)) m ∧ ∑' ν, m ν * costNu (Acomp w ρ U) ν = finM (fun l => ρ (U l)) (Acomp w ρ U) ∧
        (∀ ν, Tendsto (fun k => (Γ (φ k)).cntLaw U ν) atTop (𝓝 (m ν))) ∧
        ∀ n, Comp.Lim (fun k => Γ (φ k) n) (Γ' n) ∧ Tendsto (fun k => (Γ (φ k) n).trace) atTop (𝓝 (Γ' n).trace) ∧
          Tendsto (fun k => ∫⁻ x, ‖(Γ (φ k) n).posDens x - (Γ' n).posDens x‖ₑ) atTop (𝓝 0) ∧
          (Γ' n).plaw = ∑ τ : Fin n → Fin L, (((Finset.univ.filter fun τ' : Fin n → Fin L => cntT τ' = cntT τ).card : ℝ≥0∞)⁻¹ * m (cntT τ)) •
            Measure.pi fun i => compLaw ρ U (τ i) := by
  have hw : Measurable w := hwl.measurable
  have hρ := hU.rho_ne_top
  have hcm := measurable_pairC hw
  have hT0 := hU.T0_eq (q := q)
  have hT : T0 d q .boson ρ ≠ ∞ := by rw [hT0]; exact hU.sq.weiz_ne_top
  have hm := hU.m0_ne_top (q := q) hw hwe hD
  have hti : Tight d q .boson (pairC w) ρ := tight_superStable hρ hcm (superStable_of_pos hwl hw0 hwe)
  have hme := hU.m0_eq (q := q) hw hwe
  constructor
  · have := strong_energy hρ hcm hti hT hm
    rw [hme, hT0] at this
    exact this
  intro h hh Γ hΓ hd
  have hE : ∀ k, (Γ k).energyE (h k) (pairC w) = universalE d q .boson (h k) (pairC w) ρ := fun k => by rw [(hΓ k).energyE_eq, hd k]
  obtain ⟨φ, hφ, Γ', a1, a2, a3, a4, a5, -, a7⟩ := strong_core hρ hcm hti hT hm hh (fun k => (hΓ k).tot_eq) hd (ε := fun _ => 0) (fun _ => zero_le)
    tendsto_const_nhds fun k => by rw [add_zero]; exact (hE k).le
  rw [hT0] at a4 a7
  -- uniform bounds for the kinetic energy
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 a7).2 (weiz f + 1) (ENNReal.lt_add_right hU.sq.weiz_ne_top one_ne_zero))
  have hB : ∀ n k, (Γ (φ (k + K)) n).Bdd ρ (weiz f + 1) := fun n k => GC.bdd (hΓ _).tot_eq (hd _) (hK _ (Nat.le_add_left _ _)).le n
  have hTf : weiz f + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hU.sq.weiz_ne_top, ENNReal.one_ne_top⟩
  have hL : ∀ n, Comp.Lim (fun k => Γ (φ (k + K)) n) (Γ' n) := fun n => by
    obtain ⟨v, hv, hs, hf, e, hl⟩ := a1 n
    exact ⟨v, hv, hs, hf, e, hl.comp (tendsto_add_atTop_nat K)⟩
  have hshift : StrictMono fun k => φ (k + K) := fun a b hab => hφ (Nat.add_lt_add_right hab K)
  refine ⟨fun k => φ (k + K), hshift, Γ', Γ'.cntLaw U, Γ'.cntLaw_adm hU.meas a2 a3, ?_, fun ν => ?_, fun n => ⟨hL n, ?_, (hL n).L1 hρ hTf (hB n), ?_⟩⟩
  · rw [← hU.cost_eq a3 a4 hw hwe, ← hme, ← a5]; rfl
  · rw [hU.cntLaw_eq a3]
    simp only [hU.cntLaw_eq (hd _)]
    exact (hL _).ex hρ hTf (hB _) (measurable_comp_cntU hU.meas _) ENNReal.one_ne_top fun z => indicator_le_self' (fun _ _ => zero_le) _
  · have := (hL n).ex hρ hTf (hB n) (F := 1) measurable_one ENNReal.one_ne_top fun _ => le_rfl
    simpa only [← Comp.trace_eq_ex] using this
  · exact hU.plaw_form a3 a4 n

end GCOT
