import GCOT.MargDeriv

/-!
# The one-body picture

A grand-canonical state `Γ` with density `ρ` defines a vector-valued function `V = √ρ Υ` on `ℝ^d`: `V(·, x)` describes the
other particles, given that there is one at `x`. Here the values are functions on the space `Γ.Ob` of all the
remaining variables. We have `∫ |V(p, x)|² dp = ρ(x)` and `∑ ∫ |∂V|² = 𝒯(Γ)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### Sigma types -/

section sigma

variable {ι : Type} {A : ι → Type} [∀ a, MeasurableSpace (A a)]

lemma measurable_sigma_mk (a : ι) : Measurable (Sigma.mk a : A a → Σ a, A a) := by
  intro T hT
  exact (MeasurableSpace.measurableSet_iInf.1 hT) a

lemma measurable_of_sigma {Y : Type*} [MeasurableSpace Y] {f : (Σ a, A a) → Y}
    (h : ∀ a, Measurable fun x => f ⟨a, x⟩) : Measurable f := by
  intro T hT
  exact MeasurableSpace.measurableSet_iInf.2 fun a => h a hT

lemma measurable_sigma_prod [Countable ι] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : (Σ a, A a) × X → Y} (h : ∀ a, Measurable fun x : A a × X => f (⟨a, x.1⟩, x.2)) :
    Measurable f := by
  classical
  intro T hT
  have e : f ⁻¹' T = ⋃ a, {x | x.1.1 = a ∧ f x ∈ T} := by
    ext x; simp
  rw [e]
  refine MeasurableSet.iUnion fun a => ?_
  by_cases hA : Nonempty (A a)
  swap
  · have e2 : {x : (Σ a, A a) × X | x.1.1 = a ∧ f x ∈ T} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
      exact hA ⟨hx.1 ▸ x.1.2⟩
    rw [e2]; exact MeasurableSet.empty
  obtain ⟨y₀⟩ := hA
  let r : (Σ a, A a) → A a := fun x => if h : x.1 = a then h ▸ x.2 else y₀
  have hr : Measurable r := by
    refine measurable_of_sigma fun b => ?_
    by_cases hb : b = a
    · subst hb
      have : (fun x => r ⟨b, x⟩) = id := by ext x; simp [r]
      rw [this]; exact measurable_id
    · have : (fun x => r ⟨b, x⟩) = fun _ => y₀ := by ext x; simp [r, hb]
      rw [this]; exact measurable_const
  have h1 : MeasurableSet {x : (Σ a, A a) × X | x.1.1 = a} := by
    have : Measurable fun x : Σ a, A a => (decide (x.1 = a) : Bool) :=
      measurable_of_sigma fun b => (measurable_const : Measurable fun _ : A b => decide (b = a))
    have h3 : Measurable fun x : (Σ a, A a) × X => (decide (x.1.1 = a) : Bool) := this.comp measurable_fst
    have h2 := h3 (measurableSet_singleton true)
    convert h2 using 1
    ext x; simp
  have h2 : MeasurableSet {x : (Σ a, A a) × X | f (⟨a, r x.1⟩, x.2) ∈ T} :=
    (h a) hT |> ((hr.comp measurable_fst).prodMk measurable_snd)
  convert h1.inter h2 using 1
  ext ⟨⟨b, y⟩, x⟩
  simp only [mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨h3, h4⟩
    subst h3
    exact ⟨rfl, by simpa [r] using h4⟩
  · rintro ⟨h3, h4⟩
    subst h3
    exact ⟨rfl, by simpa [r] using h4⟩

/-- The disjoint union of measures. -/
noncomputable def sigmaMeas (m : ∀ a, Measure (A a)) : Measure (Σ a, A a) :=
  Measure.sum fun a => (m a).map (Sigma.mk a)

instance [Countable ι] (m : ∀ a, Measure (A a)) [∀ a, SFinite (m a)] : SFinite (sigmaMeas m) := by
  unfold sigmaMeas; infer_instance

lemma lintegral_sigma_prod [Countable ι] (m : ∀ a, Measure (A a)) [∀ a, SFinite (m a)] {X : Type*}
    [MeasurableSpace X] (ν : Measure X) [SFinite ν] {F : (Σ a, A a) × X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂((sigmaMeas m).prod ν) = ∑' a, ∫⁻ z, F (⟨a, z.1⟩, z.2) ∂((m a).prod ν) := by
  have h1 : ∀ a, Measurable fun z : A a × X => F (⟨a, z.1⟩, z.2) := fun a =>
    hF.comp (((measurable_sigma_mk a).comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_prod_symm' _ hF]
  have h2 : ∀ x, ∫⁻ p, F (p, x) ∂(sigmaMeas m) = ∑' a, ∫⁻ y, F (⟨a, y⟩, x) ∂(m a) := by
    intro x
    unfold sigmaMeas
    rw [lintegral_sum_measure]
    refine tsum_congr fun a => ?_
    have h4 : Measurable fun p => F (p, x) := hF.comp measurable_prodMk_right
    rw [lintegral_map h4 (measurable_sigma_mk a)]
  simp only [h2]
  have h3 : ∀ a, Measurable fun x => ∫⁻ y, F (⟨a, y⟩, x) ∂(m a) := fun a =>
    (h1 a).lintegral_prod_left'
  rw [lintegral_tsum fun a => (h3 a).aemeasurable]
  refine tsum_congr fun a => ?_
  rw [lintegral_prod_symm' _ (h1 a)]

end sigma

/-! ### The one-body data of a state -/

variable {d q : ℕ} {s : Stat} {n : ℕ}

/-- Insertion of a particle at the place `i`. -/
def ins (i : Fin (n + 1)) {Ω : Type} (y : (Ω × ((Fin n → Pt d q) × Fin q)) × X d) :
    Ω × (Fin (n + 1) → Pt d q) :=
  (y.1.1, (i.insertNth (α := fun _ => Pt d q) (y.2, y.1.2.2) y.1.2.1 : Fin (n + 1) → Pt d q))

/-- The measure on the remaining variables. -/
noncomputable def restM (d q n : ℕ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) :
    Measure (Ω × ((Fin n → Pt d q) × Fin q)) := μ.prod ((confMeas d q (Fin n)).prod Measure.count)

instance {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] : SFinite (restM d q n μ) := by
  unfold restM; infer_instance

/-- Insertion of a particle in a configuration. -/
def insC (i : Fin (n + 1)) (y : ((Fin n → Pt d q) × Fin q) × X d) : Fin (n + 1) → Pt d q :=
  i.insertNth (α := fun _ => Pt d q) (y.2, y.1.2) y.1.1

lemma measurePreserving_insC (i : Fin (n + 1)) :
    MeasurePreserving (insC (d := d) (q := q) i)
      (((confMeas d q (Fin n)).prod Measure.count).prod volume) (confMeas d q (Fin (n + 1))) := by
  -- the reordering of the variables of the configuration
  have h1 : MeasurePreserving (fun y : ((Fin n → Pt d q) × Fin q) × X d => ((y.2, y.1.2), y.1.1))
      (((confMeas d q (Fin n)).prod Measure.count).prod volume)
      ((ptMeas d q).prod (confMeas d q (Fin n))) := by
    have a1 := measurePreserving_prodAssoc (confMeas d q (Fin n)) (Measure.count : Measure (Fin q))
      (volume : Measure (X d))
    have a2 := (MeasurePreserving.id (confMeas d q (Fin n))).prod
      (Measure.measurePreserving_swap (μ := (Measure.count : Measure (Fin q))) (ν := (volume : Measure (X d))))
    have a3 := Measure.measurePreserving_swap (μ := confMeas d q (Fin n)) (ν := ptMeas d q)
    exact a3.comp (a2.comp a1)
  have h2 : MeasurePreserving (fun y : Pt d q × (Fin n → Pt d q) =>
      (i.insertNth (α := fun _ => Pt d q) y.1 y.2 : Fin (n + 1) → Pt d q))
      ((ptMeas d q).prod (confMeas d q (Fin n))) (confMeas d q (Fin (n + 1))) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ptMeas d q) i).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ => Pt d q) i)
  exact h2.comp h1

lemma measurePreserving_ins (i : Fin (n + 1)) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] :
    MeasurePreserving (ins (d := d) (q := q) i (Ω := Ω)) ((restM d q n μ).prod volume)
      (μ.prod (confMeas d q (Fin (n + 1)))) := by
  have h3 := measurePreserving_prodAssoc μ ((confMeas d q (Fin n)).prod (Measure.count : Measure (Fin q)))
    (volume : Measure (X d))
  exact ((MeasurePreserving.id μ).prod (measurePreserving_insC i)).comp h3

lemma ins_shift (i : Fin (n + 1)) {Ω : Type} (y : Ω × ((Fin n → Pt d q) × Fin q)) (x v : X d) :
    ins i (y, x + v) = ((ins i (y, x)).1, moveOne i v (ins i (y, x)).2) := by
  unfold ins
  refine Prod.ext rfl ?_
  ext1 j
  dsimp only
  rw [moveOne_apply]
  split_ifs with h
  · subst h; simp [Pt.shift]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    simp

/-- The indices `(n, i)` of a particle `i` in a configuration of `n + 1` particles. -/
abbrev PIdx : Type := Σ n : ℕ, Fin (n + 1)

variable (Γ : GC d q s)

/-- The space of the remaining variables. -/
abbrev GC.ObA (a : PIdx) : Type := (Γ (a.1 + 1)).Ω × ((Fin a.1 → Pt d q) × Fin q)

/-- The space of all the remaining variables, for all the numbers of particles. -/
abbrev GC.Ob : Type := Σ a : PIdx, Γ.ObA a

/-- The measure on the space of the remaining variables. -/
noncomputable def GC.obM : Measure Γ.Ob := sigmaMeas fun a => restM d q a.1 (Γ (a.1 + 1)).μ

instance : SFinite Γ.obM := by unfold GC.obM; infer_instance

/-- The vector-valued function `√ρ Υ`. -/
noncomputable def GC.obV (z : Γ.Ob × X d) : ℂ := (Γ (z.1.1.1 + 1)).ψ (ins z.1.1.2 (z.1.2, z.2))

lemma GC.measurable_obV : Measurable Γ.obV :=
  measurable_sigma_prod fun a => (Γ (a.1 + 1)).meas.comp
    (measurePreserving_ins a.2 (Γ (a.1 + 1)).μ).measurable

/-- Integration over all the variables. -/
lemma GC.lintegral_ob {F : Γ.Ob × X d → ℝ≥0∞} (hF : Measurable F)
    (G : ∀ a : PIdx, (Γ (a.1 + 1)).Ω × (Fin (a.1 + 1) → Pt d q) → ℝ≥0∞) (hG : ∀ a, Measurable (G a))
    (hFG : ∀ a y x, F (⟨a, y⟩, x) = G a (ins a.2 (y, x))) :
    ∫⁻ z, F z ∂(Γ.obM.prod volume)
      = ∑' a : PIdx, ∫⁻ z, G a z ∂((Γ (a.1 + 1)).μ.prod (confMeas d q (Fin (a.1 + 1)))) := by
  unfold GC.obM
  rw [lintegral_sigma_prod _ _ hF]
  refine tsum_congr fun a => ?_
  rw [← (measurePreserving_ins a.2 (Γ (a.1 + 1)).μ).lintegral_comp (hG a)]
  exact lintegral_congr fun z => hFG a z.1 z.2

lemma tsum_pidx (g : PIdx → ℝ≥0∞) : ∑' a, g a = ∑' n, ∑ i : Fin (n + 1), g ⟨n, i⟩ := by
  rw [tsum_sigma']
  exact tsum_congr fun n => tsum_fintype _

lemma tsum_drop {g : ℕ → ℝ≥0∞} (h : g 0 = 0) : ∑' n, g n = ∑' n, g (n + 1) := by
  rw [tsum_eq_zero_add' CompleteLattice.summable, h, zero_add]

/-- The density in the one-body picture. -/
lemma GC.ob_density {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ z.2 * ‖Γ.obV z‖ₑ ^ 2 ∂(Γ.obM.prod volume) = ∫⁻ x, φ x ∂Γ.dens := by
  have hV := Γ.measurable_obV
  have hm : Measurable fun z : Γ.Ob × X d => φ z.2 * ‖Γ.obV z‖ₑ ^ 2 :=
    (hφ.comp measurable_snd).mul (hV.eNorm.pow_const 2)
  have hG : ∀ a : PIdx, Measurable fun z : (Γ (a.1 + 1)).Ω × (Fin (a.1 + 1) → Pt d q) =>
      φ (z.2 a.2).1 * ‖(Γ (a.1 + 1)).ψ z‖ₑ ^ 2 := fun a =>
    (hφ.comp (measurable_fst.comp ((measurable_pi_apply a.2).comp measurable_snd))).mul
      (Γ (a.1 + 1)).measurable_sq
  have hFG : ∀ (a : PIdx) (y : Γ.ObA a) (x : X d), φ x * ‖Γ.obV (⟨a, y⟩, x)‖ₑ ^ 2
      = φ ((ins a.2 (y, x)).2 a.2).1 * ‖(Γ (a.1 + 1)).ψ (ins a.2 (y, x))‖ₑ ^ 2 := by
    intro a y x
    congr 2
    unfold ins; simp
  rw [Γ.lintegral_ob hm _ hG hFG, tsum_pidx, Γ.lintegral_dens]
  have h0 : ∫⁻ x, φ x ∂(Γ 0).dens = 0 := by unfold Comp.dens; simp
  rw [tsum_drop (g := fun n => ∫⁻ x, φ x ∂(Γ n).dens) h0]
  refine tsum_congr fun n => ?_
  rw [Comp.lintegral_dens _ hφ]
  unfold Comp.ex expect oneSum
  have hG' : ∀ i : Fin (n + 1), Measurable fun z : (Γ (n + 1)).Ω × (Fin (n + 1) → Pt d q) =>
      φ (z.2 i).1 * ‖(Γ (n + 1)).ψ z‖ₑ ^ 2 := fun i => hG ⟨n, i⟩
  calc _ = ∑ i : Fin (n + 1), ∫⁻ z, φ (z.2 i).1 * ‖(Γ (n + 1)).ψ z‖ₑ ^ 2
        ∂((Γ (n + 1)).μ.prod (confMeas d q (Fin (n + 1)))) := rfl
    _ = ∫⁻ z, ∑ i : Fin (n + 1), φ (z.2 i).1 * ‖(Γ (n + 1)).ψ z‖ₑ ^ 2
        ∂((Γ (n + 1)).μ.prod (confMeas d q (Fin (n + 1)))) := (lintegral_finsetSum _ fun i _ => hG' i).symm
    _ = _ := lintegral_congr fun z => by rw [Finset.sum_mul]

lemma tsum_iSup_of_monotone {ι : Type*} [Countable ι] {a : ι → ℕ → ℝ≥0∞} (h : ∀ i, Monotone (a i)) :
    ∑' i, ⨆ k, a i k = ⨆ k, ∑' i, a i k := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have h1 : ∫⁻ i, ⨆ k, a i k ∂(Measure.count : Measure ι) = ⨆ k, ∫⁻ i, a i k ∂(Measure.count : Measure ι) :=
    lintegral_iSup (fun k => measurable_of_countable _) fun k l hkl i => h i hkl
  simpa only [lintegral_count] using h1

/-- The translations of the particle in the one-body picture. -/
noncomputable abbrev GC.obF (c : Fin d) : Flow (Γ.Ob × X d) (Γ.obM.prod volume) :=
  (trFlow d (coord c)).prodRight Γ.obM

/-- The translations of the particle `a.2`. -/
noncomputable abbrev GC.paF (a : PIdx) (c : Fin d) :
    Flow ((Γ (a.1 + 1)).Ω × (Fin (a.1 + 1) → Pt d q)) ((Γ (a.1 + 1)).μ.prod (confMeas d q (Fin (a.1 + 1)))) :=
  (partFlow d q (Fin (a.1 + 1)) a.2 (coord c)).prodRight (Γ (a.1 + 1)).μ

lemma GC.ob_act (c : Fin d) (t : ℝ) (a : PIdx) (y : Γ.ObA a) (x : X d) :
    Γ.obV ((Γ.obF c).act t (⟨a, y⟩, x)) = (Γ (a.1 + 1)).ψ ((Γ.paF a c).act t (ins a.2 (y, x))) := by
  show (Γ (a.1 + 1)).ψ (ins a.2 (y, x + t • coord c)) = _
  rw [ins_shift]; rfl

/-- The kinetic energy in the one-body picture. -/
lemma GC.ob_energy_one (c : Fin d) : (Γ.obF c).energy Γ.obV = ∑' a : PIdx, (Γ.paF a c).energy (Γ (a.1 + 1)).ψ := by
  unfold Flow.energy
  rw [tsum_iSup_of_monotone fun a => Flow.quot_mono _ (Γ (a.1 + 1)).meas]
  congr 1; ext1 k
  unfold Flow.quot Flow.incr
  rw [ENNReal.tsum_mul_left]
  congr 1
  have hm : Measurable fun z => ‖Γ.obV ((Γ.obF c).act (step k) z) - Γ.obV z‖ₑ ^ 2 :=
    ((Γ.measurable_obV.comp ((Γ.obF c).mp _).measurable).sub Γ.measurable_obV).eNorm.pow_const 2
  have hG : ∀ a : PIdx, Measurable fun z : (Γ (a.1 + 1)).Ω × (Fin (a.1 + 1) → Pt d q) =>
      ‖(Γ (a.1 + 1)).ψ ((Γ.paF a c).act (step k) z) - (Γ (a.1 + 1)).ψ z‖ₑ ^ 2 := fun a =>
    (((Γ (a.1 + 1)).meas.comp ((Γ.paF a c).mp _).measurable).sub (Γ (a.1 + 1)).meas).eNorm.pow_const 2
  refine Γ.lintegral_ob hm _ hG fun a y x => ?_
  rw [Γ.ob_act]; rfl

theorem GC.ob_kinetic : ∑ c, (Γ.obF c).energy Γ.obV = Γ.kinetic := by
  simp only [Γ.ob_energy_one]
  have h1 : ∑ c, ∑' a : PIdx, (Γ.paF a c).energy (Γ (a.1 + 1)).ψ
      = ∑' a : PIdx, ∑ c, (Γ.paF a c).energy (Γ (a.1 + 1)).ψ :=
    (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
  rw [h1, tsum_pidx]
  unfold GC.kinetic
  rw [tsum_drop (g := fun n => (Γ n).kinetic) (by unfold Comp.kinetic kin; simp)]
  refine tsum_congr fun n => ?_
  unfold Comp.kinetic kin kinOne
  rfl

end GCOT
