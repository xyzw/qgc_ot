import GCOT.Existence
import GCOT.NecState

/-!
# Ground states on bounded sets
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d q n : ℕ} {s : Stat}

/-- The energy with a nonnegative external potential. -/
noncomputable def Comp.potE (ħ : ℝ) (w : X d → ℝ≥0∞) (p : X d → ℝ≥0∞) (C : Comp d q s n) : ℝ≥0∞ :=
  ENNReal.ofReal (ħ ^ 2) * C.kinetic + (∫⁻ x, p x ∂C.dens + C.cost w)

lemma Comp.potE_eq {ħ : ℝ} {w : X d → ℝ≥0∞} {p : X d → ℝ≥0∞} (hw : Measurable w) (hp : Measurable p) (C : Comp d q s n) :
    C.potE ħ w p = ENNReal.ofReal (ħ ^ 2) * C.kinetic
      + C.ex fun z => oneSum p Finset.univ z + ∑ j, ∑ k ∈ Finset.Ioi j, w ((z j).1 - (z k).1) := by
  unfold Comp.potE
  congr 1
  have h1 : Measurable (oneSum (q := q) p (Finset.univ : Finset (Fin n))) := measurable_oneSum hp _
  have h2 : Measurable fun z : Fin n → Pt d q => oneSum p Finset.univ z + ∑ j, ∑ k ∈ Finset.Ioi j, w ((z j).1 - (z k).1) :=
    h1.add (Comp.measurable_cost hw)
  rw [← C.lintegral_law h2, lintegral_add_left h1, C.lintegral_dens hp, C.lintegral_law h1, C.lintegral_law (Comp.measurable_cost hw)]
  rfl

/-- The infinite measure on a ball. -/
noncomputable def topBall (d : ℕ) (R : ℝ) : Measure (X d) := (∞ : ℝ≥0∞) • (volume.restrict (Metric.closedBall (0 : X d) R))

lemma tight_topBall (R : ℝ) : TightM (topBall d R) := by
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 2)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop j₀] with j hj
  unfold topBall
  rw [smul_apply, Measure.restrict_apply (measurableSet_le measurable_const measurable_norm)]
  have : {x : X d | 2 ^ j ≤ ‖x‖} ∩ Metric.closedBall 0 R = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have h1 : (2 : ℝ) ^ j ≤ ‖x‖ := hx.1
    have h2 : ‖x‖ ≤ R := by simpa using hx.2
    have h3 : (2 : ℝ) ^ j₀ ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hj
    linarith
  rw [this, measure_empty, smul_zero]

lemma le_topBall {ν : Measure (X d)} (hν : ν ≪ volume) {R : ℝ} (h : ν (Metric.closedBall 0 R)ᶜ = 0) : ν ≤ topBall d R := by
  refine Measure.le_iff.2 fun A hA => ?_
  have h1 : ν A = ν (A ∩ Metric.closedBall 0 R) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    refine (measure_mono (t := A ∩ Metric.closedBall 0 R ∪ (Metric.closedBall 0 R)ᶜ) fun x hx => ?_).trans ((measure_union_le _ _).trans (by rw [h, add_zero]))
    by_cases hx2 : x ∈ Metric.closedBall (0 : X d) R
    · exact Or.inl ⟨hx, hx2⟩
    · exact Or.inr hx2
  unfold topBall
  rw [smul_apply, Measure.restrict_apply hA, smul_eq_mul, h1]
  by_cases h0 : volume (A ∩ Metric.closedBall (0 : X d) R) = 0
  · rw [hν h0]; exact zero_le
  · rw [ENNReal.top_mul h0]; exact le_top

/-- **Existence of the ground states** on a bounded set. -/
theorem exists_ground (d q : ℕ) (s : Stat) (n : ℕ) {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) {p : X d → ℝ≥0∞} (hp : Measurable p)
    {T : Set (X d)} (hT : MeasurableSet T) {R : ℝ} (hTR : T ⊆ Metric.closedBall 0 R)
    (h : ∃ C : Comp d q s n, C.trace = 1 ∧ C.dens Tᶜ = 0 ∧ C.potE ħ w p ≠ ∞) :
    ∃ C : Comp d q s n, C.trace = 1 ∧ C.dens Tᶜ = 0 ∧ C.potE ħ w p ≠ ∞ ∧
      ∀ C' : Comp d q s n, C'.trace = 1 → C'.dens Tᶜ = 0 → C.potE ħ w p ≤ C'.potE ħ w p := by
  have hħ2 : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hħ
  set e : ℝ≥0∞ := ⨅ (C : Comp d q s n) (_ : C.trace = 1) (_ : C.dens Tᶜ = 0), C.potE ħ w p with he
  have hle : ∀ C' : Comp d q s n, C'.trace = 1 → C'.dens Tᶜ = 0 → e ≤ C'.potE ħ w p := fun C' h1 h2 =>
    (iInf_le _ C').trans ((iInf_le _ h1).trans (iInf_le _ h2))
  have hefin : e ≠ ∞ := by
    obtain ⟨C, h1, h2, h3⟩ := h
    exact ne_top_of_le_ne_top h3 (hle C h1 h2)
  have hseq : ∀ k : ℕ, ∃ C : Comp d q s n, C.trace = 1 ∧ C.dens Tᶜ = 0 ∧ C.potE ħ w p ≤ e + (k + 1 : ℝ≥0∞)⁻¹ := fun k => by
    have h1 : e < e + (k + 1 : ℝ≥0∞)⁻¹ := ENNReal.lt_add_right hefin (ENNReal.inv_ne_zero.2 (by finiteness))
    nth_rewrite 1 [he] at h1
    simp only [iInf_lt_iff] at h1
    obtain ⟨C, a1, a2, a3⟩ := h1
    exact ⟨C, a1, a2, a3.le⟩
  choose C h1 h2 h3 using hseq
  have hE : ∀ k, (C k).potE ħ w p ≤ e + 1 := fun k => (h3 k).trans (by
    gcongr; exact ENNReal.inv_le_one.2 (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)))
  have he1 : e + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hefin, ENNReal.one_ne_top⟩
  set K : ℝ≥0∞ := (e + 1) / ENNReal.ofReal (ħ ^ 2) with hK
  have hKt : K ≠ ∞ := (ENNReal.div_lt_top he1 hħ2).ne
  have hkin : ∀ k, (C k).kinetic ≤ K := fun k => by
    rw [hK, ENNReal.le_div_iff_mul_le (Or.inl hħ2) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact le_self_add.trans (hE k)
  have hB : ∀ k, (C k).Bdd (topBall d R) K := fun k => ⟨(h1 k).le, hkin k, le_topBall (C k).dens_ac (measure_mono_null (compl_subset_compl.2 hTR) (h2 k))⟩
  have hB2 : ∀ k m, (GC.single n (C k) m).Bdd (topBall d R) K := fun k m => by
    by_cases hm : m = n
    · subst hm; rw [GC.single_same]; exact hB k
    · rw [GC.single_ne hm]
      exact ⟨by rw [Comp.trace_zero]; exact zero_le, by rw [Comp.kinetic_zero]; exact zero_le, by rw [Comp.dens_zero]; exact Measure.zero_le _⟩
  obtain ⟨φ, hφ, Γ', hL⟩ := GC.exists_lim' (tight_topBall R) hKt (fun k => GC.single n (C k)) hB2
  have hLn := hL n
  simp only [GC.single_same] at hLn
  refine ⟨Γ' n, ?_, ?_, ?_⟩
  · have a1 := hLn.ex' (tight_topBall R) hKt (fun k => hB (φ k)) (F := 1) measurable_one ENNReal.one_ne_top fun _ => le_rfl
    simp only [← Comp.trace_eq_ex, h1] at a1
    exact tendsto_nhds_unique a1 tendsto_const_nhds
  · have hb : ∀ z : Fin n → Pt d q, oneSum (Tᶜ.indicator 1) Finset.univ z ≤ (n : ℝ≥0∞) := fun z => by
      unfold oneSum
      refine (Finset.sum_le_sum fun i _ => indicator_le_self' (fun _ _ => zero_le) (z i).1).trans (le_of_eq ?_)
      simp
    have a1 := hLn.ex' (tight_topBall R) hKt (fun k => hB (φ k)) (measurable_oneSum (measurable_one.indicator hT.compl) _) (ENNReal.natCast_ne_top n) hb
    simp only [← Comp.dens_apply _ hT.compl, h2] at a1
    exact tendsto_nhds_unique a1 tendsto_const_nhds
  · have key : (Γ' n).potE ħ w p ≤ e := by
      have hF : Measurable fun z : Fin n → Pt d q => oneSum p Finset.univ z + ∑ j, ∑ k ∈ Finset.Ioi j, w ((z j).1 - (z k).1) :=
        (measurable_oneSum hp _).add (Comp.measurable_cost hw)
      rw [Comp.potE_eq hw hp]
      have a1 := hLn.kinetic_le
      have a2 := hLn.ex_le' (tight_topBall R) hKt (fun k => hB (φ k)) hF
      have a3 : ENNReal.ofReal (ħ ^ 2) * liminf (fun k => (C (φ k)).kinetic) atTop = liminf (fun k => ENNReal.ofReal (ħ ^ 2) * (C (φ k)).kinetic) atTop :=
        (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
      refine (add_le_add (mul_le_mul_right a1 _) a2).trans ?_
      rw [a3]
      refine (ENNReal.le_liminf_add _ _).trans ?_
      have a4 : Tendsto (fun k => e + ((φ k : ℕ) + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 (e + 0)) := by
        refine Tendsto.const_add e ?_
        have a5 : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
          have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
          refine this.congr fun k => by simp
        exact a5.comp hφ.tendsto_atTop
      rw [add_zero] at a4
      rw [← a4.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
      have := h3 (φ k)
      rw [Comp.potE_eq hw hp] at this
      exact this
    exact ⟨ne_top_of_le_ne_top hefin key, fun C' a b => key.trans (hle C' a b)⟩

end GCOT
