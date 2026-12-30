import GCOT.Exclusion

/-!
# Normalized one- and two-position slices

The variables a and b collect the purification parameter, all positions
other than the displayed ones, and the spin labels. In the two-position
slice, x is tagged by i and z by i.succAbove k.
-/

open MeasureTheory

noncomputable section
namespace GCOT.Triple

variable {s : Stat} (Γ : GC 3 1 s) {n m : ℕ}

abbrev A (n : ℕ) := ((Γ (n+2)).Ω × Fin 1) × (Fin n → Pt 3 1) × Fin 1
abbrev D (m : ℕ) := (Γ (m+1)).Ω × (Fin m → Pt 3 1) × Fin 1

abbrev μA (n : ℕ) : Measure (A Γ n) := restM 3 1 n ((Γ (n+2)).μ.prod Measure.count)
abbrev μD (m : ℕ) : Measure (D Γ m) := restM 3 1 m (Γ (m+1)).μ

/-- Insert z and leave x to be inserted at the outer step. -/
def insertZ (k : Fin (n+1)) (p : A Γ n × X 3) : D Γ (n+1) :=
  (p.1.1.1, (ins k p).2, p.1.1.2)

lemma measurePreserving_insertZ (k : Fin (n+1)) :
    MeasurePreserving (insertZ Γ k) ((μA Γ n).prod volume) (μD Γ (n+1)) := by
  let μ := (Γ (n+2)).μ
  let σ := (Measure.count : Measure (Fin 1))
  let ν := confMeas 3 1 (Fin (n+1))
  have h₁ := measurePreserving_ins (d := 3) (q := 1) k (μ.prod σ)
  have h₂ := measurePreserving_prodAssoc μ σ ν
  have h₃ := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := σ) (ν := ν))
  exact h₃.comp (h₂.comp h₁)

def insert2 (i : Fin (n+2)) (k : Fin (n+1)) (p : A Γ n × X 3 × X 3) :
    (Γ (n+2)).Ω × (Fin (n+2) → Pt 3 1) :=
  ins i (insertZ Γ k (p.1,p.2.1),p.2.2)

lemma measurePreserving_insert2 (i : Fin (n+2)) (k : Fin (n+1)) :
    MeasurePreserving (insert2 Γ i k) ((μA Γ n).prod (volume.prod volume))
      ((Γ (n+2)).μ.prod (confMeas 3 1 (Fin (n+2)))) := by
  let β : Measure (X 3) := volume
  exact (measurePreserving_ins i (Γ (n+2)).μ).comp
    (((measurePreserving_insertZ Γ k).prod (MeasurePreserving.id β)).comp
      (measurePreserving_prodAssoc (μA Γ n) β β).symm)

def f (i : Fin (n+2)) (k : Fin (n+1)) (a : A Γ n) (z x : X 3) : ℂ :=
  (Γ (n+2)).ψ (insert2 Γ i k (a,z,x)) / (Γ.sqrtD x : ℂ) / (Γ.sqrtD z : ℂ)

def g (j : Fin (m+1)) (b : D Γ m) (x : X 3) : ℂ :=
  (Γ (m+1)).ψ (ins j (b,x)) / (Γ.sqrtD x : ℂ)

lemma measurable_f (i : Fin (n+2)) (k : Fin (n+1)) :
    Measurable (fun p : A Γ n × X 3 × X 3 => f Γ i k p.1 p.2.1 p.2.2) := by
  have hr := Complex.measurable_ofReal.comp Γ.measurable_sqrtD
  exact (((Γ (n+2)).meas.comp (measurePreserving_insert2 Γ i k).measurable).div
    (hr.comp measurable_snd.snd)).div (hr.comp measurable_snd.fst)

lemma measurable_g (j : Fin (m+1)) :
    Measurable (fun p : D Γ m × X 3 => g Γ j p.1 p.2) := by
  have hr := Complex.measurable_ofReal.comp Γ.measurable_sqrtD
  exact ((Γ (m+1)).meas.comp (measurePreserving_ins j (Γ (m+1)).μ).measurable).div
    (hr.comp measurable_snd)

end GCOT.Triple
end
