import GCOT.State

/-!
# Extracting a component from a function of several particles

Given a wave function `f (p, z)` of particles labelled by a finite type `ι` and of a parameter `p`,
and a subset `S ⊆ ι`, we construct a state of `|S|` particles having the law of the particles in `S`
and a kinetic energy not larger than that of these particles (`exists_comp`). The remaining
particles are traced out. For bosons there is no assumption on `f`: the state is the pure state
given by the square root of the symmetrized law, and the kinetic energy is controlled by the
Hoffmann-Ostenhof inequality. For fermions `f` has to be antisymmetric in the particles in `S`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

section glue

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

/-- Put together the variables of the particles in `S` and of the other ones. -/
def glue (P : Type) (d q : ℕ) (S : Finset ι) {n : ℕ} (e : Fin n ≃ {i // i ∈ S}) :
    (P × ({i // ¬ i ∈ S} → Pt d q)) × (Fin n → Pt d q) → P × (ι → Pt d q) :=
  fun w => (w.1.1, fun i => if h : i ∈ S then w.2 (e.symm ⟨i, h⟩) else w.1.2 ⟨i, h⟩)

variable (S : Finset ι) {n : ℕ} (e : Fin n ≃ {i // i ∈ S})

lemma glue_mem (p : P) (y : {i // ¬ i ∈ S} → Pt d q) (x : Fin n → Pt d q) (j : Fin n) :
    (glue P d q S e ((p, y), x)).2 (e j) = x j := by simp [glue]

lemma glue_comp (p : P) (y : {i // ¬ i ∈ S} → Pt d q) (x : Fin n → Pt d q) :
    (fun j => (glue P d q S e ((p, y), x)).2 (e j)) = x := by ext1 j; exact glue_mem S e p y x j

/-- The measure on the variables which are traced out. -/
noncomputable def restMeas (d q : ℕ) (S : Finset ι) :
    Measure (P × ({i // ¬ i ∈ S} → Pt d q)) := μ.prod (confMeas d q {i // ¬ i ∈ S})

instance : SFinite (restMeas μ d q S) := by unfold restMeas; infer_instance

lemma measurePreserving_glue :
    MeasurePreserving (glue P d q S e) ((restMeas μ d q S).prod (confMeas d q (Fin n)))
      (μ.prod (confMeas d q ι)) := by
  have h1 : MeasurePreserving
      (fun w : ({i // i ∈ S} → Pt d q) × ({i // ¬ i ∈ S} → Pt d q) =>
        fun i : ι => if h : i ∈ S then w.1 ⟨i, h⟩ else w.2 ⟨i, h⟩)
      ((confMeas d q {i // i ∈ S}).prod (confMeas d q {i // ¬ i ∈ S})) (confMeas d q ι) := by
    have h0 := (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ptMeas d q)
      (fun i => i ∈ S)).symm
    have e0 : (fun w : ({i // i ∈ S} → Pt d q) × ({i // ¬ i ∈ S} → Pt d q) =>
        fun i : ι => if h : i ∈ S then w.1 ⟨i, h⟩ else w.2 ⟨i, h⟩)
        = ⇑(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Pt d q) fun i => i ∈ S).symm := by
      ext1 w; ext1 i; rfl
    rw [e0]
    unfold confMeas
    convert h0
  have h2 := measurePreserving_relabel (d := d) (q := q) e.symm
  have h3 : MeasurePreserving
      (fun w : ({i // ¬ i ∈ S} → Pt d q) × (Fin n → Pt d q) => (w.2 ∘ e.symm, w.1))
      ((confMeas d q {i // ¬ i ∈ S}).prod (confMeas d q (Fin n)))
      ((confMeas d q {i // i ∈ S}).prod (confMeas d q {i // ¬ i ∈ S})) :=
    (h2.prod (MeasurePreserving.id _)).comp Measure.measurePreserving_swap
  have h4 : MeasurePreserving (fun w : ({i // ¬ i ∈ S} → Pt d q) × (Fin n → Pt d q) =>
      fun i : ι => if h : i ∈ S then w.2 (e.symm ⟨i, h⟩) else w.1 ⟨i, h⟩)
      ((confMeas d q {i // ¬ i ∈ S}).prod (confMeas d q (Fin n))) (confMeas d q ι) :=
    h1.comp h3
  exact ((MeasurePreserving.id μ).prod h4).comp
    (measurePreserving_prodAssoc μ (confMeas d q {i // ¬ i ∈ S}) (confMeas d q (Fin n)))

lemma glue_moveOne (j : Fin n) (v : X d) (p : P × ({i // ¬ i ∈ S} → Pt d q))
    (x : Fin n → Pt d q) :
    glue P d q S e (p, moveOne j v x)
      = ((glue P d q S e (p, x)).1, moveOne (e j : ι) v (glue P d q S e (p, x)).2) := by
  refine Prod.ext rfl ?_
  ext1 i
  show _ = moveOne (e j : ι) v (glue P d q S e (p, x)).2 i
  rw [moveOne_apply]
  by_cases h : i ∈ S
  · have : (e.symm ⟨i, h⟩ = j) ↔ i = e j := by
      rw [Equiv.symm_apply_eq, Subtype.ext_iff]
    simp only [glue, h, dite_true, moveOne_apply, this]
  · have : i ≠ e j := fun h' => h (h' ▸ (e j).2)
    simp [glue, h, this]

lemma kinOne_glue (j : Fin n) {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f) :
    kinOne (restMeas μ d q S) j (f ∘ glue P d q S e) = kinOne μ (e j : ι) f :=
  kinOne_comp μ _ (measurePreserving_glue μ S e) _ _ (fun v p z => glue_moveOne S e j v p z) hf

lemma kin_glue {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f) :
    kin (restMeas μ d q S) (f ∘ glue P d q S e) = ∑ i ∈ S, kinOne μ i f := by
  unfold kin
  simp_rw [kinOne_glue μ S e _ hf]
  rw [← Finset.sum_coe_sort S]
  exact Equiv.sum_comp e fun i => kinOne μ (i : ι) f

lemma expect_glue {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f)
    {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F) :
    expect (restMeas μ d q S) (f ∘ glue P d q S e) F
      = ∫⁻ z, F (fun j => z.2 (e j)) * ‖f z‖ₑ ^ 2 ∂(μ.prod (confMeas d q ι)) := by
  unfold expect
  have hm : Measurable fun z : P × (ι → Pt d q) => F (fun j => z.2 (e j)) * ‖f z‖ₑ ^ 2 :=
    (hF.comp (by fun_prop)).mul (hf.eNorm.pow_const 2)
  rw [← (measurePreserving_glue μ S e).lintegral_comp hm]
  refine lintegral_congr fun w => ?_
  obtain ⟨⟨p, y⟩, x⟩ := w
  rw [glue_comp]; rfl

end glue

/-- Admissibility of a wave function for extracting the particles in `S`: no condition for bosons,
antisymmetry in the particles in `S` for fermions. -/
def Stat.Adm (s : Stat) {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : Type} (S : Finset ι)
    (f : P × (ι → Pt d q) → ℂ) : Prop :=
  match s with
  | .boson => True
  | .fermion => ∀ π : Equiv.Perm ι, (∀ i, i ∉ S → π i = i) → ∀ p z,
      f (p, z ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * f (p, z)

section extract

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

lemma mass_glue (S : Finset ι) {n : ℕ} (e : Fin n ≃ {i // i ∈ S}) {f : P × (ι → Pt d q) → ℂ}
    (hf : Measurable f) : mass (restMeas μ d q S) (f ∘ glue P d q S e) = mass μ f := by
  rw [mass_eq_expect, expect_glue μ S e hf measurable_one]; simp [mass]

/-- The component obtained from an antisymmetric function. -/
noncomputable def compFermion (S : Finset ι) {n : ℕ} (e : Fin n ≃ {i // i ∈ S})
    {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f) (hfin : mass μ f ≠ ∞)
    (hadm : Stat.fermion.Adm S f) : Comp d q .fermion n where
  Ω := P × ({i // ¬ i ∈ S} → Pt d q)
  mΩ := inferInstance
  μ := restMeas μ d q S
  sf := inferInstance
  ψ := f ∘ glue P d q S e
  meas := hf.comp (measurePreserving_glue μ S e).measurable
  symm := by
    intro π ω z
    have h := hadm (Equiv.Perm.ofSubtype ((e.symm.trans π).trans e))
      (fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem _ hi) ω.1 (glue P d q S e (ω, z)).2
    have hs : Equiv.Perm.sign (Equiv.Perm.ofSubtype ((e.symm.trans π).trans e) : Equiv.Perm ι)
        = Equiv.Perm.sign π := by
      rw [Equiv.Perm.sign_ofSubtype]
      exact Equiv.Perm.sign_symm_trans_trans π e
    rw [hs] at h
    have h1 : glue P d q S e (ω, z ∘ π) = (ω.1, (glue P d q S e (ω, z)).2 ∘
        (Equiv.Perm.ofSubtype ((e.symm.trans π).trans e) : Equiv.Perm ι)) := by
      refine Prod.ext rfl ?_
      ext1 i
      by_cases hi : i ∈ S
      · have h2 : (Equiv.Perm.ofSubtype ((e.symm.trans π).trans e) : Equiv.Perm ι) i
            = (e (π (e.symm ⟨i, hi⟩)) : ι) := by
          rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi]; rfl
        show _ = (glue P d q S e (ω, z)).2 _
        rw [h2]
        simp [glue, hi]
      · show _ = (glue P d q S e (ω, z)).2 _
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]
        simp [glue, hi]
    show f (glue P d q S e (ω, z ∘ π)) = _
    rw [h1, h]; rfl
  fin := by rw [mass_glue μ S e hf]; exact hfin

/-! ### Symmetrization for bosons -/

lemma lintegral_count_prod {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (ν : Measure Y) [SFinite ν]
    (m : Measure Z) [SFinite m] {H : (A × Y) × Z → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ w, H w ∂(((Measure.count : Measure A).prod ν).prod m)
      = ∑ a, ∫⁻ z, H ((a, z.1), z.2) ∂(ν.prod m) := by
  have h := (measurePreserving_prodAssoc (Measure.count : Measure A) ν m).symm
  have hm : Measurable fun a : A × (Y × Z) => H ((a.1, a.2.1), a.2.2) := hH.comp (by fun_prop)
  have h2 : ∫⁻ w, H w ∂(((Measure.count : Measure A).prod ν).prod m)
      = ∫⁻ a : A × (Y × Z), H ((a.1, a.2.1), a.2.2) ∂((Measure.count : Measure A).prod (ν.prod m)) :=
    (h.lintegral_comp hH).symm
  rw [h2, lintegral_prod _ hm.aemeasurable, lintegral_count, tsum_fintype]

/-- The energy of a family is at most the sum of the energies. -/
lemma energy_count_prod_le {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (ν : Measure Y) [SFinite ν]
    {m : Measure Z} [SFinite m] (τ : Flow Z m) {G : (A × Y) × Z → ℂ} (hG : Measurable G) :
    (τ.prodRight ((Measure.count : Measure A).prod ν)).energy G
      ≤ ∑ a, (τ.prodRight ν).energy fun z : Y × Z => G ((a, z.1), z.2) := by
  refine iSup_le fun k => ?_
  have h1 : Measurable fun w => ‖G ((τ.prodRight ((Measure.count : Measure A).prod ν)).act
      (step k) w) - G w‖ₑ ^ 2 :=
    ((hG.comp (Flow.mp _ _).measurable).sub hG).eNorm.pow_const 2
  unfold Flow.quot Flow.incr
  rw [lintegral_count_prod ν m h1, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ =>
    (τ.prodRight ν).quot_le_energy (fun z : Y × Z => G ((a, z.1), z.2)) k

section sym

variable {n : ℕ} (g : P × (Fin n → Pt d q) → ℂ)

/-- The family of all the permuted functions, normalized. -/
noncomputable def permFam (w : (Equiv.Perm (Fin n) × P) × (Fin n → Pt d q)) : ℂ :=
  ((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ) * g (w.1.2, w.2 ∘ w.1.1)

local instance : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

lemma measurable_permFam {g : P × (Fin n → Pt d q) → ℂ} (hg : Measurable g) :
    Measurable (permFam g) := by
  have h : Measurable fun w : Equiv.Perm (Fin n) × (P × (Fin n → Pt d q)) =>
      g (w.2.1, w.2.2 ∘ w.1) := by
    refine measurable_from_prod_countable_right fun π => ?_
    exact hg.comp (measurable_fst.prodMk
      ((measurePreserving_relabel π).measurable.comp measurable_snd))
  exact (h.comp (MeasurableEquiv.prodAssoc (α := Equiv.Perm (Fin n)) (β := P)
    (γ := Fin n → Pt d q)).measurable).const_mul _

lemma enorm_cst_sq : ‖((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ)‖ₑ ^ 2 * (n.factorial : ℝ≥0∞) = 1 := by
  have h0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [Flow.enorm_sq_eq_ofReal]
  have h1 : ‖((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ)‖ ^ 2 = (n.factorial : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt h0.le]
  rw [h1, ENNReal.ofReal_inv_of_pos h0, ENNReal.ofReal_natCast]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _)

/-- The symmetrized marginal `√(1/n! ∑_π ∫ |g(ω, x ∘ π)|² dω)`. -/
noncomputable def symMarg (g : P × (Fin n → Pt d q) → ℂ) : (Fin n → Pt d q) → ℝ :=
  Flow.marg ((Measure.count : Measure (Equiv.Perm (Fin n))).prod μ) (permFam g)

lemma symMarg_symm {g : P × (Fin n → Pt d q) → ℂ} (hg : Measurable g) (σ : Equiv.Perm (Fin n))
    (x : Fin n → Pt d q) : symMarg μ g (x ∘ σ) = symMarg μ g x := by
  have key : ∀ x : Fin n → Pt d q,
      ∫⁻ p, ‖permFam g (p, x)‖ₑ ^ 2 ∂((Measure.count : Measure (Equiv.Perm (Fin n))).prod μ)
        = ∑ π : Equiv.Perm (Fin n), ∫⁻ ω, ‖permFam g ((π, ω), x)‖ₑ ^ 2 ∂μ := by
    intro x
    have hm : Measurable fun p => ‖permFam g (p, x)‖ₑ ^ 2 :=
      ((measurable_permFam hg).comp measurable_prodMk_right).eNorm.pow_const 2
    rw [lintegral_prod _ hm.aemeasurable, lintegral_count, tsum_fintype]
  unfold symMarg Flow.marg
  rw [key, key]
  congr 2
  exact Equiv.sum_comp (Equiv.mulLeft σ) fun π => ∫⁻ ω, ‖permFam g ((π, ω), x)‖ₑ ^ 2 ∂μ

lemma expect_permFam {g : P × (Fin n → Pt d q) → ℂ} (hg : Measurable g)
    {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F)
    (hFs : ∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x) :
    expect ((Measure.count : Measure (Equiv.Perm (Fin n))).prod μ) (permFam g) F
      = expect μ g F := by
  unfold expect
  have hm0 : Measurable fun z : (Equiv.Perm (Fin n) × P) × (Fin n → Pt d q) =>
      F z.2 * ‖permFam g z‖ₑ ^ 2 :=
    (hF.comp measurable_snd).mul ((measurable_permFam hg).eNorm.pow_const 2)
  rw [lintegral_count_prod _ _ hm0]
  have h1 : ∀ π : Equiv.Perm (Fin n),
      ∫⁻ z : P × (Fin n → Pt d q), F z.2 * ‖permFam g ((π, z.1), z.2)‖ₑ ^ 2
        ∂(μ.prod (confMeas d q (Fin n)))
      = ‖((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ)‖ₑ ^ 2 * ∫⁻ z, F z.2 * ‖g z‖ₑ ^ 2
        ∂(μ.prod (confMeas d q (Fin n))) := by
    intro π
    have hm : Measurable fun z : P × (Fin n → Pt d q) => F z.2 * ‖g z‖ₑ ^ 2 :=
      (hF.comp measurable_snd).mul (hg.eNorm.pow_const 2)
    rw [← ((MeasurePreserving.id μ).prod (measurePreserving_relabel π)).lintegral_comp hm,
      ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun z => ?_
    simp only [permFam, eNorm_mul, mul_pow, Prod.map, id, hFs]
    ring
  have h2 := Finset.sum_congr rfl fun (π : Equiv.Perm (Fin n)) (_ : π ∈ Finset.univ) => h1 π
  refine h2.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_comm (n.factorial : ℝ≥0∞), enorm_cst_sq, one_mul]

lemma kin_permFam_le {g : P × (Fin n → Pt d q) → ℂ} (hg : Measurable g) :
    kin ((Measure.count : Measure (Equiv.Perm (Fin n))).prod μ) (permFam g) ≤ kin μ g := by
  have h1 : ∀ i, kinOne ((Measure.count : Measure (Equiv.Perm (Fin n))).prod μ) i (permFam g)
      ≤ ∑ π : Equiv.Perm (Fin n), ‖((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ)‖ₑ ^ 2
        * kinOne μ (π.symm i) g := by
    intro i
    unfold kinOne
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    refine (energy_count_prod_le μ _ (measurable_permFam hg)).trans (Finset.sum_le_sum fun π _ => ?_)
    refine (Flow.energy_const_mul _ _ _).trans_le ?_
    gcongr
    refine (Flow.energy_comp _ _ ((MeasurePreserving.id μ).prod (measurePreserving_relabel π))
      (fun t z => ?_) hg).le
    refine Prod.ext rfl ?_
    show moveOne i _ z.2 ∘ π = moveOne (π.symm i) _ (z.2 ∘ π)
    rw [moveOne_comp, Equiv.apply_symm_apply]
  unfold kin
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ π : Equiv.Perm (Fin n), ∑ i, ‖((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ)‖ₑ ^ 2
        * kinOne μ (π.symm i) g = ‖((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ)‖ₑ ^ 2 * ∑ i, kinOne μ i g := by
    intro π
    rw [← Finset.mul_sum]; congr 1
    exact Equiv.sum_comp π.symm fun i => kinOne μ i g
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_comm (n.factorial : ℝ≥0∞), enorm_cst_sq, one_mul]

lemma mass_permFam {g : P × (Fin n → Pt d q) → ℂ} (hg : Measurable g) :
    mass ((Measure.count : Measure (Equiv.Perm (Fin n))).prod μ) (permFam g) = mass μ g := by
  rw [mass_eq_expect, mass_eq_expect]
  exact expect_permFam μ hg measurable_one fun _ _ => rfl

end sym

lemma kinOne_unit {n : ℕ} (i : Fin n) {h : (Fin n → Pt d q) → ℂ} (hh : Measurable h) :
    kinOne (Measure.dirac ()) i (fun z : Unit × (Fin n → Pt d q) => h z.2)
      = ∑ c : Fin d, (partFlow d q (Fin n) i (coord c)).energy h := by
  unfold kinOne
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Flow.energy_comp _ _ measurePreserving_snd (fun _ _ => rfl) hh

/-- The bosonic pure state associated with the law of an arbitrary function. -/
theorem exists_boson {n : ℕ} {g : P × (Fin n → Pt d q) → ℂ} (hg : Measurable g)
    (hfin : mass μ g ≠ ∞) :
    ∃ C : Comp d q .boson n,
      (∀ F : (Fin n → Pt d q) → ℝ≥0∞, Measurable F →
        (∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x) → C.ex F = expect μ g F) ∧
      C.kinetic ≤ kin μ g := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
  set ν := (Measure.count : Measure (Equiv.Perm (Fin n))).prod μ with hν
  have hGm := measurable_permFam hg
  have hGfin : ∫⁻ z, ‖permFam g z‖ₑ ^ 2 ∂(ν.prod (confMeas d q (Fin n))) ≠ ∞ := by
    have := mass_permFam μ hg
    unfold mass at this hfin
    rw [this]; exact hfin
  have hhm : Measurable (symMarg μ g) := Flow.measurable_marg _ hGm
  have hψ : Measurable fun x => ((symMarg μ g x : ℝ) : ℂ) := Complex.measurable_ofReal.comp hhm
  have hex : ∀ F : (Fin n → Pt d q) → ℝ≥0∞, Measurable F →
      ∫⁻ x, F x * ‖((symMarg μ g x : ℝ) : ℂ)‖ₑ ^ 2 ∂(confMeas d q (Fin n))
        = expect ν (permFam g) F := by
    intro F hF
    have hm : Measurable fun x => ‖permFam g x‖ₑ ^ 2 := hGm.eNorm.pow_const 2
    have hae : ∀ᵐ z ∂(confMeas d q (Fin n)), ∫⁻ p, ‖permFam g (p, z)‖ₑ ^ 2 ∂ν ≠ ∞ := by
      rw [lintegral_prod_symm' _ hm] at hGfin
      filter_upwards [ae_lt_top (hm.lintegral_prod_left') hGfin] with z hz using hz.ne
    unfold expect
    have hm0 : Measurable fun z : (Equiv.Perm (Fin n) × P) × (Fin n → Pt d q) =>
        F z.2 * ‖permFam g z‖ₑ ^ 2 := (hF.comp measurable_snd).mul hm
    rw [lintegral_prod_symm' _ hm0]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    have h1 := Flow.enorm_marg_sq ν (permFam g) x hx
    have h2 : ‖((symMarg μ g x : ℝ) : ℂ)‖ₑ = ‖symMarg μ g x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    have hm1 : Measurable fun p => ‖permFam g (p, x)‖ₑ ^ 2 := hm.comp measurable_prodMk_right
    rw [h2, lintegral_const_mul _ hm1]
    congr 1
  have hexU : ∀ F : (Fin n → Pt d q) → ℝ≥0∞, Measurable F →
      expect (Measure.dirac ()) (fun z : Unit × (Fin n → Pt d q) => ((symMarg μ g z.2 : ℝ) : ℂ)) F
        = expect ν (permFam g) F := by
    intro F hF
    rw [← hex F hF]
    exact measurePreserving_snd.lintegral_comp
      (f := fun x => F x * ‖((symMarg μ g x : ℝ) : ℂ)‖ₑ ^ 2) (hF.mul (hψ.eNorm.pow_const 2))
  refine ⟨{ Ω := Unit
            mΩ := inferInstance
            μ := Measure.dirac ()
            sf := inferInstance
            ψ := fun z => ((symMarg μ g z.2 : ℝ) : ℂ)
            meas := hψ.comp measurable_snd
            symm := fun π ω z => by simp [symMarg_symm μ hg, Stat.sgn]
            fin := ?_ }, ?_, ?_⟩
  · rw [mass_eq_expect, hexU _ measurable_one, ← mass_eq_expect, hν, mass_permFam μ hg]
    exact hfin
  · intro F hF hFs
    exact (hexU F hF).trans (expect_permFam μ hg hF hFs)
  · refine le_trans ?_ (kin_permFam_le μ hg)
    unfold Comp.kinetic kin
    refine Finset.sum_le_sum fun i _ => ?_
    refine (kinOne_unit i hψ).trans_le ?_
    unfold kinOne
    refine Finset.sum_le_sum fun c _ => ?_
    have h3 := (partFlow d q (Fin n) i (coord c)).energy_marg_le ν hGm hGfin
    refine le_trans (le_of_eq ?_) h3
    unfold Flow.energy Flow.quot Flow.incr
    congr 1; ext k; congr 1
    refine lintegral_congr fun x => ?_
    rw [← Complex.ofReal_sub, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]; rfl

end extract

/-- **Extraction of the particles in `S`.** -/
theorem exists_comp (s : Stat) {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : Type}
    [MeasurableSpace P] (μ : Measure P) [SFinite μ] (S : Finset ι)
    {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f) (hfin : mass μ f ≠ ∞) (hadm : s.Adm S f) :
    ∃ C : Comp d q s S.card, C.trace = mass μ f ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂C.dens = expect μ f (oneSum φ S)) ∧
      (∀ w : X d → ℝ≥0∞, Measurable w → (∀ x, w (-x) = w x) →
        2 * C.cost w = expect μ f (pairSum w S)) ∧
      C.kinetic ≤ ∑ i ∈ S, kinOne μ i f := by
  have e : Fin S.card ≃ {i // i ∈ S} := S.equivFin.symm
  have hfg : Measurable (f ∘ glue P d q S e) := hf.comp (measurePreserving_glue μ S e).measurable
  have main : ∃ C : Comp d q s S.card,
      (∀ F : (Fin S.card → Pt d q) → ℝ≥0∞, Measurable F →
        (∀ (π : Equiv.Perm (Fin S.card)) x, F (x ∘ π) = F x) →
        C.ex F = expect (restMeas μ d q S) (f ∘ glue P d q S e) F) ∧
      C.kinetic ≤ kin (restMeas μ d q S) (f ∘ glue P d q S e) := by
    cases s with
    | boson => exact exists_boson _ hfg (by rw [mass_glue μ S e hf]; exact hfin)
    | fermion => exact ⟨compFermion μ S e hf hfin hadm, fun F _ _ => rfl, le_rfl⟩
  obtain ⟨C, h1, h2⟩ := main
  have hone : ∀ φ : X d → ℝ≥0∞, ∀ z : ι → Pt d q,
      oneSum φ Finset.univ (fun j => z (e j)) = oneSum φ S z := by
    intro φ z
    unfold oneSum
    rw [← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e fun i => φ (z i).1
  have hpair : ∀ w : X d → ℝ≥0∞, ∀ z : ι → Pt d q,
      pairSum w Finset.univ (fun j => z (e j)) = pairSum w S z := by
    intro w z
    unfold pairSum
    rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_bij (fun k _ => (e k : ι)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
      exact ⟨fun h => hk (e.injective (Subtype.ext h)), (e k).2⟩
    · intro a _ b _ h; exact e.injective (Subtype.ext h)
    · intro i hi
      simp only [Finset.mem_erase] at hi
      refine ⟨e.symm ⟨i, hi.2⟩, ?_, by simp⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h; apply hi.1; rw [← h]; simp
    · intro _ _; rfl
  refine ⟨C, ?_, ?_, ?_, h2.trans (kin_glue μ S e hf).le⟩
  · rw [Comp.trace_eq_ex, h1 1 measurable_one fun _ _ => rfl, ← mass_eq_expect, mass_glue μ S e hf]
  · intro φ hφ
    rw [C.lintegral_dens hφ, h1 _ (measurable_oneSum hφ _) ?_,
      expect_glue μ S e hf (measurable_oneSum hφ _)]
    · simp_rw [hone]; rfl
    · intro π x; exact Equiv.sum_comp π fun i => φ (x i).1
  · intro w hw hwe
    rw [Comp.two_mul_cost hw hwe, h1 _ (measurable_pairSum hw _) ?_,
      expect_glue μ S e hf (measurable_pairSum hw _)]
    · simp_rw [hpair]; rfl
    · intro π x
      unfold pairSum
      rw [← Equiv.sum_comp π fun i => ∑ j ∈ Finset.univ.erase i, w ((x i).1 - (x j).1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_bij (fun k _ => π k) ?_ ?_ ?_ ?_
      · intro k hk; simpa using hk
      · intro a _ b _ h; exact π.injective h
      · intro j hj; exact ⟨π.symm j, by simpa [Equiv.symm_apply_eq] using hj, by simp⟩
      · intro _ _; rfl

end GCOT
