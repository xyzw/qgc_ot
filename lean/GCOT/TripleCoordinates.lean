import GCOT.TripleTest
import GCOT.TripleKernelBase
import GCOT.TripleOverlap

/-!
# Splitting off the three tagged coordinates

Use the independent purification measures for the remaining particles.
In the spinless model the marked exchange swaps x and y in the new
coordinates and preserves every other variable.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section
namespace GCOT.Triple

private lemma interleave {W X Y Z : Type} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (a : Measure W) (b : Measure X)
    (c : Measure Y) (d : Measure Z) [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun t : (W × X) × (Y × Z) => ((t.1.1,t.2.1),(t.1.2,t.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h₁ := measurePreserving_prodAssoc a b (c.prod d)
  have h₂ := (measurePreserving_prodAssoc b c d).symm
  have h₃ := (Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d)
  have h₄ := measurePreserving_prodAssoc c b d
  have h₅ := (measurePreserving_prodAssoc a c (b.prod d)).symm
  exact h₅.comp (((MeasurePreserving.id a).prod (h₄.comp (h₃.comp h₂))).comp h₁)

variable {s : Stat} (Γ : GC 3 1 s) {n m : ℕ}
    (i : Fin (n+2)) (k : Fin (n+1)) (j : Fin (m+1))

local notation "P" => (A Γ n × D Γ m)
local notation "V" => (X 3 × X 3 × X 3)
local notation "I" => (Fin (n+2) ⊕ Fin (m+1))
local notation "Z" => ((Comp.Ω (Γ (n+2)) × Comp.Ω (Γ (m+1))) × (I → Pt 3 1))
local notation "u" => (tens (Comp.ψ (Γ (n+2))) (Comp.ψ (Γ (m+1))))

/-- Reassemble the ordered positions z,x,y with the spectators and the
two auxiliary parameters. -/
def restore (t : P × V) : Z :=
  ((t.1.1.1.1,t.1.2.1),joint Γ i k j t.1 t.2.1 t.2.2.1 t.2.2.2)

lemma measurePreserving_restore :
    MeasurePreserving (restore Γ i k j)
      (((μA Γ n).prod (μD Γ m)).prod (volume.prod (volume.prod volume)))
      ((((Γ (n+2)).μ.prod (Γ (m+1)).μ)).prod (confMeas 3 1 I)) := by
  let β : Measure (X 3) := volume
  let a := (Γ (n+2)).μ
  let b := (Γ (m+1)).μ
  let c := confMeas 3 1 (Fin (n+2))
  let d := confMeas 3 1 (Fin (m+1))
  have h₁ := (MeasurePreserving.id ((μA Γ n).prod (μD Γ m))).prod
    (measurePreserving_prodAssoc β β β).symm
  have h₂ := interleave (μA Γ n) (μD Γ m) (β.prod β) β
  have h₃ := (measurePreserving_insert2 Γ i k).prod (measurePreserving_ins (d := 3) (q := 1) j b)
  have h₄ := interleave a c b d
  have h₅ := (MeasurePreserving.id (a.prod b)).prod
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : I => ptMeas 3 1))
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

lemma joint_exchange (p : P) (z x y : X 3) :
    joint Γ i k j p z x y ∘ Swap.exchange (i,j) = joint Γ i k j p z y x := by
  ext1 l
  cases l with
  | inl l =>
    by_cases he : l = i
    · subst l
      simp only [Function.comp_apply, Swap.exchange, Equiv.swap_apply_left, joint, Sum.elim_inr,
        Sum.elim_inl, insert2, ins_snd_self]
      exact Prod.ext rfl (Subsingleton.elim _ _)
    · have h : Swap.exchange (i,j) (Sum.inl l) = Sum.inl l :=
        Equiv.swap_apply_of_ne_of_ne (by simpa using he) (by simp)
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq he
      simp only [Function.comp_apply, h, joint, Sum.elim_inl, insert2, ins,
        Fin.insertNth_apply_succAbove]
  | inr l =>
    by_cases he : l = j
    · subst l
      simp only [Function.comp_apply, Swap.exchange, Equiv.swap_apply_right, joint, Sum.elim_inl,
        Sum.elim_inr, insert2, ins_snd_self]
      exact Prod.ext rfl (Subsingleton.elim _ _)
    · have h : Swap.exchange (i,j) (Sum.inr l) = Sum.inr l :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using he)
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq he
      simp only [Function.comp_apply, h, joint, Sum.elim_inr, ins, Fin.insertNth_apply_succAbove]

lemma joint_mem (p : P) (z x y : X 3) (B : Set (X 3)) :
    joint Γ i k j p z x y ∈ Swap.tripleSet B (i,j) (i.succAbove k) ↔ x ∈ B ∧ y ∈ B ∧ z ∈ B := by
  simp only [Swap.tripleSet, Set.mem_ofPred_eq, joint, Sum.elim_inl, Sum.elim_inr, insert2,
    insertZ, ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma triple_joint (p : P) (z x y : X 3) (ψ χ : X 3 → ℝ) :
    Swap.triple (i,j) (i.succAbove k) ψ χ (pos (joint Γ i k j p z x y)) =
      (ψ x * χ y - χ x * ψ y) * ψ z := by
  simp only [Swap.triple, pos_apply, joint, Sum.elim_inl, Sum.elim_inr, insert2, insertZ, ins,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma tens_restore (p : P) {z x y : X 3} (hz : Γ.sqrtD z ≠ 0) (hx : Γ.sqrtD x ≠ 0)
    (hy : Γ.sqrtD y ≠ 0) :
    u (restore Γ i k j (p,z,x,y)) =
      (Γ.sqrtD z * Γ.sqrtD x * Γ.sqrtD y) • (f Γ i k p.1 z x * g Γ j p.2 y) := by
  change (Γ (n+2)).ψ (insert2 Γ i k (p.1,z,x)) * (Γ (m+1)).ψ (ins j (p.2,y)) = _
  unfold f g
  rw [Complex.real_smul]
  push_cast
  have h₁ : (Γ.sqrtD z : ℂ) ≠ 0 := by exact_mod_cast hz
  have h₂ : (Γ.sqrtD x : ℂ) ≠ 0 := by exact_mod_cast hx
  have h₃ : (Γ.sqrtD y : ℂ) ≠ 0 := by exact_mod_cast hy
  field_simp

lemma inner_restore (p : P) {z x y : X 3} (hz : Γ.sqrtD z ≠ 0) (hx : Γ.sqrtD x ≠ 0)
    (hy : Γ.sqrtD y ≠ 0) :
    inner ℝ (u ((p.1.1.1, p.2.1),joint Γ i k j p z x y ∘ Swap.exchange (i,j)))
      (u (restore Γ i k j (p,z,x,y))) =
      (Γ.sqrtD z * Γ.sqrtD x * Γ.sqrtD y)^2 *
        inner ℝ (overlap (f Γ i k) (g Γ j) p (z,x)) (overlap (f Γ i k) (g Γ j) p (z,y)) := by
  rw [joint_exchange]
  change inner ℝ (u (restore Γ i k j (p,z,y,x))) _ = _
  rw [tens_restore Γ i k j p hz hy hx, tens_restore Γ i k j p hz hx hy,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm]
  have h (a b c d : ℂ) :
      inner ℝ (a*c) (b*d) = inner ℝ (a*conj d) (b*conj c) := by
    rw [Complex.inner, Complex.inner]
    simp only [map_mul, starRingEnd_self_apply]
    congr 1
    ring
  rw [h]
  unfold overlap
  ring

end GCOT.Triple
end
