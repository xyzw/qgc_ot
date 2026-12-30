import GCOT.ProdStruct

/-!
# Resampling a particle

If `Ψ` has the product structure `PS` with respect to the particle `i` in `B`, the integrals of `|Ψ|²` against a weight
which lives on `{x_i ∈ B}` only depend on the weight integrated against `r(x_i)² dx_i`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q m : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {r : X d → ℝ} {B : Set (X d)}
  {Ψ Ψ' : Ω × (Fin (m + 1) → Pt d q) → ℂ}

/-- The mass of a weight. -/
noncomputable def massR (r : X d → ℝ) (φ : X d → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, φ x * ‖r x‖ₑ ^ 2

/-- A quantity which does not depend on the position of the particle `i`. -/
def IndepOf {Y : Type*} (i : Fin (m + 1)) (W : Ω × (Fin (m + 1) → Pt d q) → Y) : Prop :=
  ∀ y x x', W (ins i (y, x)) = W (ins i (y, x'))

lemma indepOf_eval {i l : Fin (m + 1)} (hl : l ≠ i) : IndepOf i fun z : Ω × (Fin (m + 1) → Pt d q) => z.2 l := by
  intro y x x'
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
  unfold ins; simp

/-! ### Closure properties -/

lemma PS.sub {i : Fin (m + 1)} (h : PS μ i r B Ψ) (h' : PS μ i r B Ψ') : PS μ i r B fun z => Ψ z - Ψ' z := by
  filter_upwards [h, h'] with y ⟨g, hg⟩ ⟨g', hg'⟩
  refine ⟨g - g', ?_⟩
  filter_upwards [hg, hg'] with x h1 h2 hx
  rw [h1 hx, h2 hx]; ring

lemma PS.mul {i : Fin (m + 1)} (h : PS μ i r B Ψ) {u : Ω × (Fin (m + 1) → Pt d q) → ℂ} (hu : IndepOf i u) :
    PS μ i r B fun z => u z * Ψ z := by
  filter_upwards [h] with y ⟨g, hg⟩
  refine ⟨u (ins i (y, 0)) * g, ?_⟩
  filter_upwards [hg] with x h1 hx
  rw [h1 hx, hu y x 0]; ring

/-- The translation of another particle. -/
lemma act_ins {i l : Fin (m + 1)} (hl : l ≠ i) (v : X d) (t : ℝ) (y : Ω × ((Fin m → Pt d q) × Fin q)) (x x' : X d) :
    ((partFlow d q (Fin (m + 1)) l v).prodRight μ).act t (ins i (y, x))
      = ins i (restOf i (((partFlow d q (Fin (m + 1)) l v).prodRight μ).act t (ins i (y, x'))), x) := by
  refine Prod.ext rfl ?_
  ext1 j
  show moveOne l (t • v) (ins i (y, x)).2 j = _
  rw [moveOne_apply]
  by_cases hj : j = i
  · subst hj
    rw [ite_eq_right (Ne.symm hl), ins_snd_self, ins_snd_self]
    refine Prod.ext rfl ?_
    show y.2.2 = (moveOne l (t • v) (ins j (y, x')).2 j).2
    rw [moveOne_apply, ite_eq_right (Ne.symm hl), ins_snd_self]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    have e1 : ∀ x'', (ins i (y, x'')).2 (i.succAbove k) = y.2.1 k := fun x'' => by unfold ins; simp
    have e2 : ∀ y' : Ω × ((Fin m → Pt d q) × Fin q), (ins i (y', x)).2 (i.succAbove k) = y'.2.1 k := fun y' => by
      unfold ins; simp
    rw [e1, e2]
    show _ = moveOne l (t • v) (ins i (y, x')).2 (i.succAbove k)
    rw [moveOne_apply, e1]

lemma PS.shift {i l : Fin (m + 1)} (hl : l ≠ i) (h : PS μ i r B Ψ) (v : X d) (t : ℝ) :
    PS μ i r B fun z => Ψ (((partFlow d q (Fin (m + 1)) l v).prodRight μ).act t z) := by
  set T := (partFlow d q (Fin (m + 1)) l v).prodRight μ with hT
  -- the property for almost every configuration
  have hq : QuasiMeasurePreserving (restOf (Ω := Ω) (d := d) (q := q) i)
      (μ.prod (confMeas d q (Fin (m + 1)))) (restM d q m μ) := by
    refine ⟨(measurable_restOf i).aemeasurable, ?_⟩
    rw [← (measurePreserving_ins (d := d) (q := q) i μ).map_eq, Measure.map_map (measurable_restOf i)
      (measurePreserving_ins i μ).measurable]
    have e : restOf (Ω := Ω) (d := d) (q := q) i ∘ ins i = Prod.fst := by ext1 z; exact restOf_ins i z.1 z.2
    rw [e]
    exact Measure.quasiMeasurePreserving_fst.absolutelyContinuous
  have h1 := hq.ae h
  have h2 := (T.mp t).quasiMeasurePreserving.ae h1
  have h3 := (measurePreserving_ins (d := d) (q := q) i μ).quasiMeasurePreserving.ae h2
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with y hy
  have : (ae (volume : Measure (X d))).NeBot := ae_neBot.2 neZero_volume
  obtain ⟨x', g, hg⟩ := hy.exists
  refine ⟨g, ?_⟩
  filter_upwards [hg] with x hx hxB
  have := hx hxB
  rw [← act_ins (μ := μ) hl v t y x x'] at this
  exact this

/-! ### The identities -/

lemma PS.slice {i : Fin (m + 1)} (h : PS μ i r B Ψ) : ∀ᵐ y ∂(restM d q m μ), ∃ g : ℂ, ∀ K : X d → ℝ≥0∞,
    (∀ x, x ∉ B → K x = 0) → Measurable (fun x => K x * ‖r x‖ₑ ^ 2) →
      ∫⁻ x, K x * ‖Ψ (ins i (y, x))‖ₑ ^ 2 = ‖g‖ₑ ^ 2 * ∫⁻ x, K x * ‖r x‖ₑ ^ 2 := by
  filter_upwards [h] with y ⟨g, hg⟩
  refine ⟨g, fun K hK hm => ?_⟩
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr_ae ?_
  filter_upwards [hg] with x hx
  by_cases hxB : x ∈ B
  · rw [hx hxB, eNorm_mul, mul_pow, enorm_ofReal_sq]; ring
  · rw [hK x hxB]; simp

variable (hr : Measurable r) (hΨ : Measurable Ψ)
include hr hΨ

/-- **Resampling**: the general identity. -/
theorem PS.resample {i : Fin (m + 1)} (h : PS μ i r B Ψ) {K : Ω × (Fin (m + 1) → Pt d q) → ℝ≥0∞} (hK : Measurable K)
    (hK0 : ∀ z, (z.2 i).1 ∉ B → K z = 0) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) (hφ0 : ∀ x, x ∉ B → φ x = 0) :
    massR r φ * ∫⁻ z, K z * ‖Ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1))))
      = ∫⁻ z, φ (z.2 i).1 * massR r (fun x => K (ins i (restOf i z, x))) * ‖Ψ z‖ₑ ^ 2
          ∂(μ.prod (confMeas d q (Fin (m + 1)))) := by
  have hins := (measurePreserving_ins (d := d) (q := q) i μ).measurable
  have hm1 : Measurable fun z => K z * ‖Ψ z‖ₑ ^ 2 := hK.mul (hΨ.eNorm.pow_const 2)
  have hr2 : Measurable fun x => ‖r x‖ₑ ^ 2 := hr.eNorm.pow_const 2
  have hKb : Measurable fun y : Ω × ((Fin m → Pt d q) × Fin q) => massR r fun x => K (ins i (y, x)) :=
    Measurable.lintegral_prod_right' (f := fun p : (Ω × ((Fin m → Pt d q) × Fin q)) × X d => K (ins i p) * ‖r p.2‖ₑ ^ 2)
      ((hK.comp hins).mul (hr2.comp measurable_snd))
  have hpi : Measurable fun z : Ω × (Fin (m + 1) → Pt d q) => (z.2 i).1 :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have hm2 : Measurable fun z => φ (z.2 i).1 * massR r (fun x => K (ins i (restOf i z, x))) * ‖Ψ z‖ₑ ^ 2 :=
    ((hφ.comp hpi).mul (hKb.comp (measurable_restOf i))).mul (hΨ.eNorm.pow_const 2)
  have hm1' : Measurable fun y : Ω × ((Fin m → Pt d q) × Fin q) => ∫⁻ x, K (ins i (y, x)) * ‖Ψ (ins i (y, x))‖ₑ ^ 2 :=
    (hm1.comp hins).lintegral_prod_right'
  rw [← lintegral_ins μ i hm1, ← lintegral_ins μ i hm2, ← lintegral_const_mul _ hm1']
  refine lintegral_congr_ae ?_
  filter_upwards [h.slice] with y ⟨g, hg⟩
  have hKy : Measurable fun x => K (ins i (y, x)) := hK.comp (hins.comp measurable_prodMk_left)
  have e1 := hg (fun x => K (ins i (y, x))) (fun x hx => hK0 _ (by rw [ins_snd_self]; exact hx)) (hKy.mul hr2)
  have e2 := hg φ hφ0 (hφ.mul hr2)
  have hΨy : Measurable fun x => φ x * ‖Ψ (ins i (y, x))‖ₑ ^ 2 :=
    hφ.mul ((hΨ.comp (hins.comp measurable_prodMk_left)).eNorm.pow_const 2)
  have e3 : ∫⁻ x, φ ((ins i (y, x)).2 i).1 * massR r (fun x' => K (ins i (restOf i (ins i (y, x)), x')))
        * ‖Ψ (ins i (y, x))‖ₑ ^ 2 = massR r (fun x' => K (ins i (y, x'))) * ∫⁻ x, φ x * ‖Ψ (ins i (y, x))‖ₑ ^ 2 := by
    rw [← lintegral_const_mul _ hΨy]
    refine lintegral_congr fun x => ?_
    rw [ins_snd_self, restOf_ins]; ring
  rw [e3, e1, e2]
  unfold massR; ring

/-- The weights which are a product of a function of `x_i` and of a function of the other variables. -/
theorem PS.resample_prod {i : Fin (m + 1)} (h : PS μ i r B Ψ) {W : Ω × (Fin (m + 1) → Pt d q) → ℝ≥0∞} (hW : Measurable W)
    (hWi : IndepOf i W) {φ φ' : X d → ℝ≥0∞} (hφ : Measurable φ) (hφ0 : ∀ x, x ∉ B → φ x = 0)
    (hφ' : Measurable φ') (hφ'0 : ∀ x, x ∉ B → φ' x = 0) :
    massR r φ' * ∫⁻ z, φ (z.2 i).1 * W z * ‖Ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1))))
      = massR r φ * ∫⁻ z, φ' (z.2 i).1 * W z * ‖Ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) := by
  have hpi : Measurable fun z : Ω × (Fin (m + 1) → Pt d q) => (z.2 i).1 :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have hr2 : Measurable fun x => ‖r x‖ₑ ^ 2 := hr.eNorm.pow_const 2
  refine (h.resample hr hΨ (K := fun z => φ (z.2 i).1 * W z) ((hφ.comp hpi).fun_mul hW) (fun z hz => by
    show φ (z.2 i).1 * W z = 0
    rw [hφ0 _ hz, zero_mul]) hφ' hφ'0).trans ?_
  have hm : Measurable fun z : Ω × (Fin (m + 1) → Pt d q) => φ' (z.2 i).1 * W z * ‖Ψ z‖ₑ ^ 2 :=
    ((hφ'.comp hpi).mul hW).mul (hΨ.eNorm.pow_const 2)
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr fun z => ?_
  have e : massR r (fun x => φ ((ins i (restOf i z, x)).2 i).1 * W (ins i (restOf i z, x))) = massR r φ * W z := by
    unfold massR
    have hz : z = ins i (restOf i z, (z.2 i).1) := by
      unfold ins restOf
      refine Prod.ext rfl ?_
      ext1 j
      by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp
    have hmm : Measurable fun x => φ x * ‖r x‖ₑ ^ 2 := hφ.mul hr2
    rw [← lintegral_mul_const _ hmm]
    refine lintegral_congr fun x => ?_
    have hW2 : W (ins i (restOf i z, x)) = W z := by
      conv_rhs => rw [hz]
      exact hWi _ _ _
    show φ ((ins i (restOf i z, x)).2 i).1 * W (ins i (restOf i z, x)) * ‖r x‖ₑ ^ 2 = _
    rw [ins_snd_self, hW2]; ring
  show φ' (z.2 i).1 * massR r (fun x => φ ((ins i (restOf i z, x)).2 i).1 * W (ins i (restOf i z, x))) * ‖Ψ z‖ₑ ^ 2 = _
  rw [e]; ring

/-- If two weights have the same mass, one can be replaced by the other. -/
theorem PS.resample_eq {i : Fin (m + 1)} (h : PS μ i r B Ψ) {W : Ω × (Fin (m + 1) → Pt d q) → ℝ≥0∞} (hW : Measurable W)
    (hWi : IndepOf i W) {φ φ' : X d → ℝ≥0∞} (hφ : Measurable φ) (hφ0 : ∀ x, x ∉ B → φ x = 0)
    (hφ' : Measurable φ') (hφ'0 : ∀ x, x ∉ B → φ' x = 0) (he : massR r φ = massR r φ') :
    ∫⁻ z, φ (z.2 i).1 * W z * ‖Ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1))))
      = ∫⁻ z, φ' (z.2 i).1 * W z * ‖Ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))) := by
  have hpi : Measurable fun z : Ω × (Fin (m + 1) → Pt d q) => (z.2 i).1 :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have hr2 : Measurable fun x => ‖r x‖ₑ ^ 2 := hr.eNorm.pow_const 2
  have hm : ∀ f : X d → ℝ≥0∞, Measurable f → Measurable fun z : Ω × (Fin (m + 1) → Pt d q) =>
      f (z.2 i).1 * W z * ‖Ψ z‖ₑ ^ 2 := fun f hf => ((hf.comp hpi).mul hW).mul (hΨ.eNorm.pow_const 2)
  rw [← lintegral_ins μ i (hm φ hφ), ← lintegral_ins μ i (hm φ' hφ')]
  refine lintegral_congr_ae ?_
  filter_upwards [h.slice] with y ⟨g, hg⟩
  have key : ∀ f : X d → ℝ≥0∞, Measurable f → (∀ x, x ∉ B → f x = 0) →
      ∫⁻ x, f ((ins i (y, x)).2 i).1 * W (ins i (y, x)) * ‖Ψ (ins i (y, x))‖ₑ ^ 2
        = ‖g‖ₑ ^ 2 * (W (ins i (y, 0)) * massR r f) := by
    intro f hf hf0
    have e1 : ∀ x, f ((ins i (y, x)).2 i).1 * W (ins i (y, x)) * ‖Ψ (ins i (y, x))‖ₑ ^ 2
        = (f x * W (ins i (y, 0))) * ‖Ψ (ins i (y, x))‖ₑ ^ 2 := fun x => by rw [ins_snd_self, hWi y x 0]
    simp_rw [e1]
    rw [hg _ (fun x hx => by rw [hf0 x hx, zero_mul]) ((hf.mul_const _).mul hr2)]
    congr 1
    unfold massR
    have hmm : Measurable fun x => f x * ‖r x‖ₑ ^ 2 := hf.mul hr2
    rw [← lintegral_const_mul _ hmm]
    exact lintegral_congr fun x => by ring
  rw [key φ hφ hφ0, key φ' hφ' hφ'0, he]

/-- **The interaction of two particles in `B` and `B'`.** -/
theorem PS.pair_formula₂ {i k : Fin (m + 1)} (hik : k ≠ i) (hi : PS μ i r B Ψ) {B' : Set (X d)} (hk : PS μ k r B' Ψ)
    (hB : MeasurableSet B) (hB' : MeasurableSet B')
    {w : X d → ℝ≥0∞} (hw : Measurable w) {φ φ' : X d → ℝ≥0∞} (hφ : Measurable φ) (hφ0 : ∀ x, x ∉ B → φ x = 0)
    (hφ' : Measurable φ') (hφ'0 : ∀ x, x ∉ B' → φ' x = 0) :
    massR r (B'.indicator 1) * (massR r (B.indicator 1) * ∫⁻ z, φ (z.2 i).1 * φ' (z.2 k).1 * w ((z.2 i).1 - (z.2 k).1)
        * ‖Ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))))
      = massR r (fun y => φ' y * massR r fun x => φ x * w (x - y))
        * ∫⁻ z, B.indicator 1 (z.2 i).1 * B'.indicator 1 (z.2 k).1 * ‖Ψ z‖ₑ ^ 2
            ∂(μ.prod (confMeas d q (Fin (m + 1)))) := by
  have hp : ∀ l : Fin (m + 1), Measurable fun z : Ω × (Fin (m + 1) → Pt d q) => (z.2 l).1 := fun l =>
    measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd)
  have hBm : Measurable (B.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hB
  have hB0 : ∀ x, x ∉ B → B.indicator (1 : X d → ℝ≥0∞) x = 0 := fun x hx => indicator_of_notMem hx _
  have hBm' : Measurable (B'.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hB'
  have hB0' : ∀ x, x ∉ B' → B'.indicator (1 : X d → ℝ≥0∞) x = 0 := fun x hx => indicator_of_notMem hx _
  have hr2 : Measurable fun x => ‖r x‖ₑ ^ 2 := hr.eNorm.pow_const 2
  set V : X d → ℝ≥0∞ := fun y => massR r fun x => φ x * w (x - y) with hV
  have hVm : Measurable V := Measurable.lintegral_prod_right'
    (f := fun p : X d × X d => φ p.2 * w (p.2 - p.1) * ‖r p.2‖ₑ ^ 2)
    (((hφ.comp measurable_snd).mul (hw.comp (measurable_snd.sub measurable_fst))).mul (hr2.comp measurable_snd))
  obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hik
  have hkz : ∀ y : Ω × ((Fin m → Pt d q) × Fin q), ∀ x, ((ins i (y, x)).2 (i.succAbove k')).1 = (y.2.1 k').1 :=
    fun y x => by unfold ins; simp
  have s1 := hi.resample hr hΨ
    (K := fun z => φ (z.2 i).1 * φ' (z.2 (i.succAbove k')).1 * w ((z.2 i).1 - (z.2 (i.succAbove k')).1))
    (((hφ.comp (hp _)).mul (hφ'.comp (hp _))).mul (hw.comp ((hp _).sub (hp _))))
    (fun z hz => by
      show φ (z.2 i).1 * φ' (z.2 (i.succAbove k')).1 * w ((z.2 i).1 - (z.2 (i.succAbove k')).1) = 0
      rw [hφ0 _ hz, zero_mul, zero_mul]) hBm hB0
  have s2 : ∀ z : Ω × (Fin (m + 1) → Pt d q), massR r (fun x => φ ((ins i (restOf i z, x)).2 i).1
      * φ' ((ins i (restOf i z, x)).2 (i.succAbove k')).1
      * w (((ins i (restOf i z, x)).2 i).1 - ((ins i (restOf i z, x)).2 (i.succAbove k')).1))
      = φ' (z.2 (i.succAbove k')).1 * V (z.2 (i.succAbove k')).1 := by
    intro z
    have hmm : Measurable fun x => φ x * w (x - (z.2 (i.succAbove k')).1) * ‖r x‖ₑ ^ 2 :=
      (hφ.mul (hw.comp (measurable_id.sub measurable_const))).mul hr2
    simp only [hV]
    unfold massR
    rw [← lintegral_const_mul _ hmm]
    refine lintegral_congr fun x => ?_
    simp only [ins_snd_self, hkz]
    show φ x * φ' (z.2 (i.succAbove k')).1 * w (x - (z.2 (i.succAbove k')).1) * ‖r x‖ₑ ^ 2 = _
    ring
  simp only [s2] at s1
  rw [s1]
  have hWi : IndepOf (i.succAbove k') fun z : Ω × (Fin (m + 1) → Pt d q) => B.indicator (1 : X d → ℝ≥0∞) (z.2 i).1 :=
    fun y x x' => by
      show B.indicator (1 : X d → ℝ≥0∞) ((ins (i.succAbove k') (y, x)).2 i).1
        = B.indicator (1 : X d → ℝ≥0∞) ((ins (i.succAbove k') (y, x')).2 i).1
      have h : (ins (i.succAbove k') (y, x)).2 i = (ins (i.succAbove k') (y, x')).2 i := indepOf_eval (Ne.symm hik) y x x'
      rw [h]
  have s3 := hk.resample_prod hr hΨ (hBm.comp (hp i)) hWi (φ := fun y => φ' y * V y) (φ' := B'.indicator 1) (hφ'.mul hVm)
    (fun x hx => by show φ' x * V x = 0; rw [hφ'0 x hx, zero_mul]) hBm' hB0'
  refine Eq.trans ?_ (s3.trans ?_)
  · congr 1
    refine lintegral_congr fun z => ?_
    show B.indicator (1 : X d → ℝ≥0∞) (z.2 i).1 * (φ' (z.2 (i.succAbove k')).1 * V (z.2 (i.succAbove k')).1) * ‖Ψ z‖ₑ ^ 2
      = φ' (z.2 (i.succAbove k')).1 * V (z.2 (i.succAbove k')).1 * B.indicator (1 : X d → ℝ≥0∞) (z.2 i).1 * ‖Ψ z‖ₑ ^ 2
    ring
  · congr 1
    refine lintegral_congr fun z => ?_
    show B'.indicator (1 : X d → ℝ≥0∞) (z.2 (i.succAbove k')).1 * B.indicator (1 : X d → ℝ≥0∞) (z.2 i).1 * ‖Ψ z‖ₑ ^ 2 = _
    ring

/-- **The interaction of two particles in `B`.** -/
theorem PS.pair_formula {i k : Fin (m + 1)} (hik : k ≠ i) (hi : PS μ i r B Ψ) (hk : PS μ k r B Ψ) (hB : MeasurableSet B)
    {w : X d → ℝ≥0∞} (hw : Measurable w) {φ φ' : X d → ℝ≥0∞} (hφ : Measurable φ) (hφ0 : ∀ x, x ∉ B → φ x = 0)
    (hφ' : Measurable φ') (hφ'0 : ∀ x, x ∉ B → φ' x = 0) :
    massR r (B.indicator 1) * (massR r (B.indicator 1) * ∫⁻ z, φ (z.2 i).1 * φ' (z.2 k).1 * w ((z.2 i).1 - (z.2 k).1)
        * ‖Ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin (m + 1)))))
      = massR r (fun y => φ' y * massR r fun x => φ x * w (x - y))
        * ∫⁻ z, B.indicator 1 (z.2 i).1 * B.indicator 1 (z.2 k).1 * ‖Ψ z‖ₑ ^ 2
            ∂(μ.prod (confMeas d q (Fin (m + 1)))) :=
  hi.pair_formula₂ hr hΨ hik hk hB hB hw hφ hφ0 hφ' hφ'0

end GCOT
