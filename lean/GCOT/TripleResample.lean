import GCOT.TripleGapBase

/-!
# Exchanging one tagged position with a fresh integration variable

Separate the tagged position by a relabelling followed by the usual
one-body insertion map. Both copies of the position then have the same
measure, including when both are restricted to B.
-/

open MeasureTheory Set

noncomputable section
namespace GCOT.Triple

variable {P ι : Type} [MeasurableSpace P] [Fintype ι] [DecidableEq ι]
    (μ : Measure P) [SFinite μ] {m : ℕ}

/-- Write the finite set of labels as a nonempty initial segment. -/
def labels (i : ι) : ι ≃ Fin (Fintype.card ι - 1 + 1) :=
  Fintype.equivFinOfCardEq (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)).symm

/-- Insert a fresh position into a configuration with arbitrary labels. -/
def reinsert (e : ι ≃ Fin (m+1)) (i : ι)
    (p : (P × (Fin m → Pt 3 1) × Fin 1) × X 3) : P × (ι → Pt 3 1) :=
  (p.1.1, (ins (e i) p).2 ∘ e)

lemma measurePreserving_reinsert (e : ι ≃ Fin (m+1)) (i : ι) :
    MeasurePreserving (reinsert (P := P) e i)
      ((restM 3 1 m μ).prod volume) (μ.prod (confMeas 3 1 ι)) :=
  ((MeasurePreserving.id μ).prod (measurePreserving_relabel e)).comp
    (measurePreserving_ins (e i) μ)

omit [Fintype ι] [DecidableEq ι] in
lemma reinsert_self (e : ι ≃ Fin (m+1)) (i : ι) (p : P × (Fin m → Pt 3 1) × Fin 1)
    (x : X 3) : ((reinsert e i (p,x)).2 i).1 = x :=
  congrArg Prod.fst (ins_snd_self (e i) p x)

omit [Fintype ι] in
lemma reinsert_update (e : ι ≃ Fin (m+1)) (i : ι) (p : P × (Fin m → Pt 3 1) × Fin 1)
    (x y : X 3) :
    ((reinsert e i (p,x)).1, Function.update (reinsert e i (p,x)).2 i (y,0)) =
      reinsert e i (p,y) := by
  refine Prod.ext rfl ?_
  ext1 j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, reinsert, Function.comp_apply, ins_snd_self]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  · simp only [Function.update_of_ne hj]
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (e.injective.ne hj)
    simp only [reinsert, Function.comp_apply, ← hk, ins, Fin.insertNth_apply_succAbove]

lemma reinsert_shift (e : ι ≃ Fin (m+1)) (i : ι) (c : Fin 3)
    (t : ℝ) (p : (P × (Fin m → Pt 3 1) × Fin 1) × X 3) :
    reinsert e i (((trFlow 3 (coord c)).prodRight (restM 3 1 m μ)).act t p) =
      (Swap.shift μ 1 i c).act t (reinsert e i p) := by
  refine Prod.ext rfl ?_
  change (ins (e i) (p.1, p.2 + t • coord c)).2 ∘ e =
    moveOne i (t • coord c) ((ins (e i) p).2 ∘ e)
  rw [moveOne_comp, ins_shift]

omit [Fintype ι] in
lemma measurable_resample (i : ι) : Measurable (resample (P := P) i) := by
  refine (measurable_fst.fst.prodMk (Measurable.of_eval fun j => ?_)).prodMk
    (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst.snd))
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact measurable_snd.prodMk measurable_const
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst.snd

/-- The unrestricted resampling map preserves the product measure. -/
lemma measurePreserving_resample_univ (i : ι) :
    MeasurePreserving (resample (P := P) i)
      ((μ.prod (confMeas 3 1 ι)).prod volume) ((μ.prod (confMeas 3 1 ι)).prod volume) := by
  let e := labels i
  let η := restM 3 1 (Fintype.card ι - 1) μ
  let ν : Measure (X 3) := volume
  let f := Prod.map (reinsert (P := P) e i) (id : X 3 → X 3)
  let g := fun p : ((P × (Fin (Fintype.card ι - 1) → Pt 3 1) × Fin 1) × X 3) × X 3 =>
    ((p.1.1,p.2),p.1.2)
  have hf : MeasurePreserving f ((η.prod ν).prod ν) ((μ.prod (confMeas 3 1 ι)).prod ν) :=
    (measurePreserving_reinsert μ e i).prod (MeasurePreserving.id ν)
  have hg : MeasurePreserving g ((η.prod ν).prod ν) ((η.prod ν).prod ν) :=
    (measurePreserving_prodAssoc η ν ν).symm.comp
      (((MeasurePreserving.id η).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc η ν ν))
  have he : resample i ∘ f = f ∘ g := by
    funext p
    rcases p with ⟨⟨p,x⟩,y⟩
    exact Prod.ext (reinsert_update e i p x y) (reinsert_self e i p x)
  refine ⟨measurable_resample i, ?_⟩
  change ((μ.prod (confMeas 3 1 ι)).prod ν).map (resample i) = _
  rw [← hf.map_eq, Measure.map_map (measurable_resample i) hf.measurable, he]
  exact (hf.comp hg).map_eq.trans hf.map_eq.symm

/-- The resampling map also preserves the product restricted to both positions in B. -/
lemma measurePreserving_resample (i : ι) {B : Set (X 3)} (hB : MeasurableSet B) :
    MeasurePreserving (resample (P := P) i)
      (((μ.prod (confMeas 3 1 ι)).restrict {z | (z.2 i).1 ∈ B}).prod (volume.restrict B))
      (((μ.prod (confMeas 3 1 ι)).restrict {z | (z.2 i).1 ∈ B}).prod (volume.restrict B)) := by
  let S := {z : P × (ι → Pt 3 1) | (z.2 i).1 ∈ B}
  have hS : MeasurableSet S :=
    (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)) hB
  have he : resample i ⁻¹' (S ×ˢ B) = S ×ˢ B := by
    ext p
    simp [resample, S, and_comm]
  have hp := (measurePreserving_resample_univ μ i).restrict_preimage (hS.prod hB)
  rw [he, ← Measure.prod_restrict] at hp
  exact hp

end GCOT.Triple
end
