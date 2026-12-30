import GCOT.Flow

/-!
# Configurations of particles and the kinetic energy of purified wave functions

* `Pt d q = ℝ^d × {1,…,q}`: position and spin of one particle, with the measure `dx ⊗ #`.
* `ι → Pt d q`: configurations of particles labelled by a finite type `ι`.
* `partFlow i v`: translation of the particle `i` in the direction `v`.
* `kin μ f`: kinetic energy `∑ᵢ ∬ |∇_{xᵢ} f(ω, x)|² dx dμ(ω)` of a function of the configuration and
  of an auxiliary parameter `ω ∈ P`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- The space `ℝ^d`. -/
abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Position and spin of one particle. -/
abbrev Pt (d q : ℕ) := X d × Fin q

/-- The measure `dx ⊗ #` on one-particle space. -/
noncomputable def ptMeas (d q : ℕ) : Measure (Pt d q) :=
  (volume : Measure (X d)).prod Measure.count

instance (d q : ℕ) : SigmaFinite (ptMeas d q) := by unfold ptMeas; infer_instance

/-- The measure on configurations of particles labelled by `ι`. -/
noncomputable def confMeas (d q : ℕ) (ι : Type*) [Fintype ι] : Measure (ι → Pt d q) :=
  Measure.pi fun _ => ptMeas d q

instance (d q : ℕ) (ι : Type*) [Fintype ι] : SigmaFinite (confMeas d q ι) := by
  unfold confMeas; infer_instance

/-- Translation of one particle. -/
def Pt.shift {d q : ℕ} (v : X d) (p : Pt d q) : Pt d q := (p.1 + v, p.2)

lemma Pt.measurePreserving_shift {d q : ℕ} (v : X d) :
    MeasurePreserving (Pt.shift (q := q) v) (ptMeas d q) (ptMeas d q) :=
  (measurePreserving_add_right volume v).prod (MeasurePreserving.id _)

@[simp] lemma Pt.shift_fst {d q : ℕ} (v : X d) (p : Pt d q) : (Pt.shift v p).1 = p.1 + v := rfl
@[simp] lemma Pt.shift_snd {d q : ℕ} (v : X d) (p : Pt d q) : (Pt.shift v p).2 = p.2 := rfl

section

variable {d q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Move the particle `i` by `v`. -/
def moveOne (i : ι) (v : X d) (z : ι → Pt d q) : ι → Pt d q :=
  Function.update z i (Pt.shift v (z i))

@[simp] lemma moveOne_same (i : ι) (v : X d) (z : ι → Pt d q) :
    moveOne i v z i = Pt.shift v (z i) := by simp [moveOne]

lemma moveOne_of_ne {i j : ι} (h : j ≠ i) (v : X d) (z : ι → Pt d q) :
    moveOne i v z j = z j := by simp [moveOne, h]

lemma moveOne_apply (i j : ι) (v : X d) (z : ι → Pt d q) :
    moveOne i v z j = if j = i then Pt.shift v (z j) else z j := by
  by_cases h : j = i
  · subst h; simp
  · simp [moveOne_of_ne h, h]

lemma measurePreserving_moveOne (i : ι) (v : X d) :
    MeasurePreserving (moveOne i v) (confMeas d q ι) (confMeas d q ι) := by
  have h := measurePreserving_pi (fun _ : ι => ptMeas d q) (fun _ : ι => ptMeas d q)
    (f := fun j p => if j = i then Pt.shift v p else p) (fun j => by
      by_cases h : j = i
      · simpa [h] using Pt.measurePreserving_shift v
      · simp only [h, ite_false]; exact MeasurePreserving.id _)
  unfold confMeas
  convert h using 1
  ext1 z; ext1 j
  exact moveOne_apply i j v z

/-- The flow translating the particle `i` in the direction `v`. -/
noncomputable def partFlow (d q : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] (i : ι) (v : X d) :
    Flow (ι → Pt d q) (confMeas d q ι) where
  act t := moveOne i (t • v)
  act_zero z := by
    ext1 j; rw [moveOne_apply]; split_ifs <;> simp [Pt.shift]
  act_add s t z := by
    ext1 j
    simp only [moveOne_apply]
    split_ifs
    · simp [Pt.shift, add_smul, add_comm, add_left_comm]
    · rfl
  mp t := measurePreserving_moveOne i _

/-- The coordinate vectors. -/
noncomputable abbrev coord {d : ℕ} (c : Fin d) : X d := EuclideanSpace.single c (1 : ℝ)

variable {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

/-- Kinetic energy of the particle `i`. -/
noncomputable def kinOne (i : ι) (f : P × (ι → Pt d q) → ℂ) : ℝ≥0∞ :=
  ∑ c : Fin d, ((partFlow d q ι i (coord c)).prodRight μ).energy f

/-- Kinetic energy `∑ᵢ ∬ |∇_{xᵢ} f|²`. -/
noncomputable def kin (f : P × (ι → Pt d q) → ℂ) : ℝ≥0∞ := ∑ i, kinOne μ i f

/-- Squared `L²` norm. -/
noncomputable def mass (f : P × (ι → Pt d q) → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod (confMeas d q ι))

/-- Expectation of a function of the configuration in the (unnormalized) state `f`. -/
noncomputable def expect (f : P × (ι → Pt d q) → ℂ) (F : (ι → Pt d q) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, F z.2 * ‖f z‖ₑ ^ 2 ∂(μ.prod (confMeas d q ι))

/-- Twice the interaction of the particles in `S`: `∑_{i ≠ j ∈ S} w(xᵢ - xⱼ)`. -/
noncomputable def pairSum (w : X d → ℝ≥0∞) (S : Finset ι) (z : ι → Pt d q) : ℝ≥0∞ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, w ((z i).1 - (z j).1)

lemma measurable_pairSum {w : X d → ℝ≥0∞} (hw : Measurable w) (S : Finset ι) :
    Measurable (pairSum (q := q) w S) := by
  unfold pairSum
  fun_prop

/-- The sum of a one-body function over the particles in `S`. -/
noncomputable def oneSum (φ : X d → ℝ≥0∞) (S : Finset ι) (z : ι → Pt d q) : ℝ≥0∞ :=
  ∑ i ∈ S, φ (z i).1

lemma measurable_oneSum {φ : X d → ℝ≥0∞} (hφ : Measurable φ) (S : Finset ι) :
    Measurable (oneSum (q := q) φ S) := by
  unfold oneSum
  fun_prop

end

/-! ### Relabelling the particles -/

section relabel

variable {d q : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

lemma measurePreserving_relabel (e : κ ≃ ι) :
    MeasurePreserving (fun z : ι → Pt d q => z ∘ e) (confMeas d q ι) (confMeas d q κ) := by
  have h := measurePreserving_piCongrLeft (fun _ : κ => ptMeas d q) e.symm
  unfold confMeas
  convert h using 1
  ext1 z; ext1 j
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ => Pt d q) (e := e.symm) z (e j)
  simpa using this.symm

lemma moveOne_comp (e : κ ≃ ι) (j : κ) (v : X d) (z : ι → Pt d q) :
    moveOne j v (z ∘ e) = moveOne (e j) v z ∘ e := by
  ext1 k
  simp [moveOne_apply]

/-- Change of variables for the energies under a relabelling of the particles and a
measure-preserving change of the auxiliary parameter. -/
lemma kinOne_comp {P' : Type*} [MeasurableSpace P'] (μ' : Measure P') [SFinite μ']
    {e : P' × (κ → Pt d q) → P × (ι → Pt d q)}
    (he : MeasurePreserving e (μ'.prod (confMeas d q κ)) (μ.prod (confMeas d q ι)))
    (i : ι) (j : κ)
    (hc : ∀ v p z, e (p, moveOne j v z) = ((e (p, z)).1, moveOne i v (e (p, z)).2))
    {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f) :
    kinOne μ' j (f ∘ e) = kinOne μ i f := by
  unfold kinOne
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Flow.energy_comp _ _ he (fun t z => ?_) hf
  exact hc _ _ _

end relabel

lemma mass_eq_expect {d q : ℕ} {ι : Type*} [Fintype ι] {P : Type*} [MeasurableSpace P]
    (μ : Measure P) [SFinite μ] (f : P × (ι → Pt d q) → ℂ) : mass μ f = expect μ f 1 := by
  simp [mass, expect]

end GCOT
