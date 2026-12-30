import GCOT.RedCompact
import GCOT.OneBody
import GCOT.SmallLoc

/-!
# Reduction of the components of a state

We apply the reduction of `GSPur` to the components of the grand-canonical states, with the functions `h_l` equal to the indicators
of the cells of size `2^{-j}`. The reduced component has the auxiliary space `ℕ`, the same law and no more kinetic energy. The
reductions of the components with a bounded kinetic energy and a density bounded by a fixed finite measure are in a compact set.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d q n : ℕ} {s : Stat}

/-! ### The positions with fixed spins -/

/-- Integration over the configurations with fixed spins. -/
lemma measurePreserving_spin (σ : Fin n → Fin q) : MeasurePreserving (withSpin (d := d) σ) volume
    ((confMeas d q (Fin n)).restrict {z | (fun i => (z i).2) = σ}) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow (X d) (Fin q) (Fin n) (fun _ => volume) (fun _ => Measure.count)
  set e := MeasurableEquiv.arrowProdEquivProdArrow (X d) (Fin q) (Fin n) with he
  set νs : Measure (Fin n → Fin q) := Measure.pi fun _ => Measure.count with hν
  have hs : νs {σ} = 1 := by rw [hν, Measure.pi_singleton]; simp
  have hS : MeasurableSet {z : Fin n → Pt d q | (fun i => (z i).2) = σ} :=
    (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i) :
      Measurable fun z : Fin n → Pt d q => fun i => (z i).2) (measurableSet_singleton σ)
  refine ⟨measurable_withSpin σ, ?_⟩
  refine Comp.measure_ext_lintegral fun F hF => ?_
  rw [lintegral_map hF (measurable_withSpin σ), ← lintegral_indicator hS]
  have h1 : ∫⁻ z, {z : Fin n → Pt d q | (fun i => (z i).2) = σ}.indicator F z ∂(confMeas d q (Fin n))
      = ∫⁻ y, {z : Fin n → Pt d q | (fun i => (z i).2) = σ}.indicator F (e.symm y) ∂((volume : Measure (Fin n → X d)).prod νs) :=
    ((hmp.symm e).lintegral_comp (hF.indicator hS)).symm
  have hm' : Measurable fun y : (Fin n → X d) × (Fin n → Fin q) =>
      {z : Fin n → Pt d q | (fun i => (z i).2) = σ}.indicator F (e.symm y) := (hF.indicator hS).comp e.symm.measurable
  rw [h1, lintegral_prod _ hm'.aemeasurable]
  refine lintegral_congr fun x => ?_
  have h2 : ∀ σ', {z : Fin n → Pt d q | (fun i => (z i).2) = σ}.indicator F (e.symm (x, σ'))
      = ({σ} : Set (Fin n → Fin q)).indicator (fun _ => F (withSpin σ x)) σ' := by
    intro σ'
    have e1 : e.symm (x, σ') = withSpin (d := d) σ' x := rfl
    rw [e1]
    by_cases h : σ' = σ
    · subst h
      rw [indicator_of_mem (by rfl), indicator_of_mem (by rfl)]
    · rw [indicator_of_notMem (show withSpin σ' x ∉ _ from h), indicator_of_notMem (by simpa using h)]
  simp only [h2]
  rw [lintegral_indicator (measurableSet_singleton σ), setLIntegral_const, hs, mul_one]

lemma measurableEmbedding_spin (σ : Fin n → Fin q) : MeasurableEmbedding (withSpin (d := d) σ) := by
  have h : MeasurableEmbedding fun x : Fin n → X d => (x, σ) := measurableEmbedding_prod_mk_right σ
  exact (MeasurableEquiv.arrowProdEquivProdArrow (X d) (Fin q) (Fin n)).symm.measurableEmbedding.comp h

/-- The coordinates of the positions. -/
noncomputable def posBasis (d n : ℕ) : Module.Basis (Σ _ : Fin n, Fin d) ℝ (Fin n → X d) :=
  Pi.basis fun _ => (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

lemma posBasis_apply (a : Σ _ : Fin n, Fin d) : posBasis d n a = Pi.single a.1 (coord a.2) := by
  unfold posBasis
  rw [Pi.basis_apply]; simp

lemma posBasis_repr (x : Fin n → X d) (a : Σ _ : Fin n, Fin d) : (posBasis d n).repr x a = x a.1 a.2 := by
  unfold posBasis
  rw [Pi.basis_repr]; simp

/-- The map `((ω,σ),x) ↦ (ω, withSpin σ x)`. -/
def spinIn {Ω : Type} (p : (Ω × (Fin n → Fin q)) × (Fin n → X d)) : Ω × (Fin n → Pt d q) := (p.1.1, withSpin p.1.2 p.2)

lemma measurePreserving_spinIn {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] :
    MeasurePreserving (spinIn (d := d) (q := q) (n := n) (Ω := Ω)) ((μ.prod Measure.count).prod volume) (μ.prod (confMeas d q (Fin n))) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow (X d) (Fin q) (Fin n) (fun _ => volume) (fun _ => Measure.count)
  set e := MeasurableEquiv.arrowProdEquivProdArrow (X d) (Fin q) (Fin n) with he
  have hc : (Measure.pi fun _ : Fin n => (Measure.count : Measure (Fin q))) = Measure.count := by
    refine Measure.ext_of_singleton fun σ => ?_
    rw [Measure.pi_singleton]; simp
  rw [hc] at hmp
  have a1 := measurePreserving_prodAssoc μ (Measure.count : Measure (Fin n → Fin q)) (volume : Measure (Fin n → X d))
  have a2 := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap
    (μ := (Measure.count : Measure (Fin n → Fin q))) (ν := (volume : Measure (Fin n → X d))))
  have a3 := (MeasurePreserving.id μ).prod (hmp.symm e)
  exact a3.comp (a2.comp a1)

/-- The kinetic energy in these coordinates. -/
lemma benergy_spinIn {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] {f : Ω × (Fin n → Pt d q) → ℂ} (hf : Measurable f) :
    benergy volume (posBasis d n) (μ.prod Measure.count) (f ∘ spinIn) = kin μ f := by
  unfold benergy kin kinOne
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  refine Flow.energy_comp _ _ (measurePreserving_spinIn μ) (fun t p => ?_) hf
  refine Prod.ext rfl ?_
  show withSpin p.1.2 (p.2 + t • posBasis d n ⟨i, c⟩) = moveOne i (t • coord c) (withSpin p.1.2 p.2)
  rw [moveOne_withSpin, posBasis_apply, ← Pi.single_smul]

/-! ### The cells -/

/-- The index of the cells: the scale, the cell and the spins. -/
abbrev CIx (d q n : ℕ) := ℕ × ((Σ _ : Fin n, Fin d) → ℤ) × (Fin n → Fin q)

/-- The set of configurations in a cell. -/
def cset (i : CIx d q n) : Set (Fin n → Pt d q) := {z | pos z ∈ cell (posBasis d n) i.1 i.2.1 ∧ (fun k => (z k).2) = i.2.2}

lemma measurableSet_cset (i : CIx d q n) : MeasurableSet (cset i) :=
  ((measurableSet_cell (posBasis d n) i.1 i.2.1).preimage measurable_pos).inter
    ((Measurable.of_eval fun k => measurable_snd.comp (measurable_pi_apply k) :
      Measurable fun z : Fin n → Pt d q => fun k => (z k).2) (measurableSet_singleton i.2.2))

/-- The volume of the cells. -/
noncomputable def cvl (d n j : ℕ) : ℝ≥0∞ := cvol (volume : Measure (Fin n → X d)) (posBasis d n) j

/-- Integrals over the cells. -/
lemma setIntegral_cset (i : CIx d q n) (g : (Fin n → Pt d q) → ℂ) :
    ∫ z in cset i, g z ∂(confMeas d q (Fin n)) = ∫ x in cell (posBasis d n) i.1 i.2.1, g (withSpin i.2.2 x) := by
  have h1 := (measurePreserving_spin (d := d) i.2.2).setIntegral_preimage_emb (measurableEmbedding_spin i.2.2) g (cset i)
  rw [Measure.restrict_restrict (measurableSet_cset i)] at h1
  have e1 : cset i ∩ {z : Fin n → Pt d q | (fun k => (z k).2) = i.2.2} = cset i := inter_eq_left.2 fun z hz => hz.2
  have e2 : withSpin (d := d) i.2.2 ⁻¹' cset i = cell (posBasis d n) i.1 i.2.1 := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  rw [e1, e2] at h1
  exact h1.symm

lemma measure_cset (i : CIx d q n) : confMeas d q (Fin n) (cset i) = cvl d n i.1 := by
  have h1 := (measurePreserving_spin (d := d) i.2.2).measure_preimage (measurableSet_cset i).nullMeasurableSet
  rw [Measure.restrict_apply (measurableSet_cset i)] at h1
  have e1 : cset i ∩ {z : Fin n → Pt d q | (fun k => (z k).2) = i.2.2} = cset i := inter_eq_left.2 fun z hz => hz.2
  have e2 : withSpin (d := d) i.2.2 ⁻¹' cset i = cell (posBasis d n) i.1 i.2.1 := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  rw [e1, e2, measure_cell] at h1
  exact h1.symm

/-- The functions `h_l`: the indicators of the cells. -/
noncomputable def hcell (d q n : ℕ) (l : ℕ) : (Fin n → Pt d q) → ℂ :=
  match (Encodable.decode₂ (CIx d q n) l) with
  | some i => (cset i).indicator 1
  | none => 0

/-- The cells which are used at the scale `j`. -/
def cfin (d q n j : ℕ) : Finset (CIx d q n) :=
  ({j} : Finset ℕ) ×ˢ (Fintype.piFinset fun _ : (Σ _ : Fin n, Fin d) => Finset.Icc (-(4 ^ j : ℤ)) (4 ^ j)) ×ˢ Finset.univ

open Classical in
/-- The coefficients of the expansions. -/
noncomputable def Gcell (d q n : ℕ) (j l : ℕ) : (Fin n → Pt d q) → ℂ :=
  match (Encodable.decode₂ (CIx d q n) l) with
  | some i => if i ∈ cfin d q n j then fun z => ((cvl d n j).toReal : ℂ)⁻¹ * (cset i).indicator 1 z else 0
  | none => 0

/-- The length of the expansions. -/
def Mcell (d q n j : ℕ) : ℕ := (cfin d q n j).sup (fun i => Encodable.encode i) + 1

/-- The points in the cells which are used at the scale `j`. -/
def creg (d q n j : ℕ) : Set (Fin n → Pt d q) := {z | ∀ a, cellOf (posBasis d n) j (pos z) a ∈ Finset.Icc (-(4 ^ j : ℤ)) (4 ^ j)}

lemma measurableSet_creg (j : ℕ) : MeasurableSet (creg d q n j) := by
  have : creg d q n j = (fun z => cellOf (posBasis d n) j (pos z)) ⁻¹' {P | ∀ a, P a ∈ Finset.Icc (-(4 ^ j : ℤ)) (4 ^ j)} := rfl
  rw [this]
  exact ((measurable_cellOf _ j).comp measurable_pos) (Set.to_countable _).measurableSet

lemma measurable_hcell (l : ℕ) : Measurable (hcell d q n l) := by
  unfold hcell
  cases (Encodable.decode₂ (CIx d q n) l) with
  | none => exact measurable_const
  | some i => exact measurable_one.indicator (measurableSet_cset i)

lemma measurable_Gcell (j l : ℕ) : Measurable (Gcell d q n j l) := by
  unfold Gcell
  cases (Encodable.decode₂ (CIx d q n) l) with
  | none => exact measurable_const
  | some i =>
    simp only
    split_ifs
    · exact (measurable_one.indicator (measurableSet_cset i)).const_mul _
    · exact measurable_const

lemma lintegral_cset_sq (i : CIx d q n) : ∫⁻ z, ‖(cset i).indicator (1 : (Fin n → Pt d q) → ℂ) z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) ≠ ∞ := by
  have : ∀ z, ‖(cset i).indicator (1 : (Fin n → Pt d q) → ℂ) z‖ₑ ^ 2 = (cset i).indicator 1 z := fun z => by
    by_cases h : z ∈ cset i
    · rw [indicator_of_mem h, indicator_of_mem h]; simp
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  simp only [this]
  rw [lintegral_indicator_one (measurableSet_cset i), measure_cset]
  exact cvol_ne_top _ _ _

/-- The assumptions of the compactness theorem. -/
lemma expan_cell {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) :
    Expan (confMeas d q (Fin n)) (hcell d q n) (Gcell d q n) (Mcell d q n) ε where
  hm := measurable_hcell
  h2 l := by
    unfold hcell
    cases (Encodable.decode₂ (CIx d q n) l) with
    | none => simp
    | some i => exact lintegral_cset_sq i
  Gm := measurable_Gcell
  G2 j l := by
    unfold Gcell
    cases (Encodable.decode₂ (CIx d q n) l) with
    | none => simp
    | some i =>
      simp only
      split_ifs
      · simp only [eNorm_mul, mul_pow]
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (lintegral_cset_sq i)
      · simp
  lim := hε

open Classical in
/-- The expansion is the average over the cells. -/
lemma texp_cell {Ω : Type} [MeasurableSpace Ω] {f : Ω × (Fin n → Pt d q) → ℂ} (j : ℕ)
    (p : (Ω × (Fin n → Fin q)) × (Fin n → X d)) :
    texp (confMeas d q (Fin n)) (hcell d q n) (Gcell d q n j) (Mcell d q n j) f (spinIn p)
      = if (spinIn p).2 ∈ creg d q n j then cellAvg volume (posBasis d n) j (f ∘ spinIn) p else 0 := by
  obtain ⟨⟨ω, σ⟩, x⟩ := p
  set z : Fin n → Pt d q := withSpin σ x with hz
  have hposz : pos z = x := rfl
  set i₀ : CIx d q n := (j, cellOf (posBasis d n) j x, σ) with hi₀
  have hz0 : z ∈ cset i₀ := ⟨rfl, rfl⟩
  have huniq : ∀ i : CIx d q n, i.1 = j → z ∈ cset i → i = i₀ := by
    rintro ⟨j', P, σ'⟩ rfl ⟨h1, h2⟩
    simp only [hi₀, Prod.mk.injEq, true_and]
    exact ⟨h1.symm, h2.symm⟩
  have hmem : i₀ ∈ cfin d q n j ↔ z ∈ creg d q n j := by
    unfold cfin creg
    simp only [Finset.mem_product, Finset.mem_singleton, Fintype.mem_piFinset, Finset.mem_univ, and_true, hi₀, true_and]
    exact Iff.rfl
  show (∑ l ∈ Finset.range (Mcell d q n j), Gcell d q n j l z * acoef (confMeas d q (Fin n)) (hcell d q n) f l ω) = if z ∈ creg d q n j then _ else _
  have hzero : ∀ l, l ≠ Encodable.encode i₀ → Gcell d q n j l z = 0 := by
    intro l hl
    unfold Gcell
    cases hd : (Encodable.decode₂ (CIx d q n) l) with
    | none => rfl
    | some i =>
      simp only
      split_ifs with hi
      · have hij : i.1 = j := by
          unfold cfin at hi
          exact Finset.mem_singleton.1 (Finset.mem_product.1 hi).1
        show _ * (cset i).indicator 1 z = 0
        rw [indicator_of_notMem, mul_zero]
        intro hzi
        have h1 := huniq i hij hzi
        have h2 : Encodable.encode i = l := Encodable.mem_decode₂.1 hd
        exact hl (by rw [← h2, h1])
      · rfl
  have hd0 : Encodable.decode₂ (CIx d q n) (Encodable.encode i₀) = some i₀ := Encodable.mem_decode₂.2 rfl
  have hG0 : Gcell d q n j (Encodable.encode i₀) z = if z ∈ creg d q n j then ((cvl d n j).toReal : ℂ)⁻¹ else 0 := by
    unfold Gcell
    rw [hd0]
    simp only [hmem]
    split_ifs
    · show _ * (cset i₀).indicator 1 z = _
      rw [indicator_of_mem hz0]; simp
    · rfl
  have ha0 : acoef (confMeas d q (Fin n)) (hcell d q n) f (Encodable.encode i₀) ω
      = ∫ x' in cell (posBasis d n) j (cellOf (posBasis d n) j x), f (ω, withSpin σ x') := by
    unfold acoef hcell
    rw [hd0]
    simp only
    rw [← setIntegral_cset i₀ fun z => f (ω, z), ← integral_indicator (measurableSet_cset i₀)]
    refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
    by_cases h : z' ∈ cset i₀
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  by_cases hzc : z ∈ creg d q n j
  · rw [Finset.sum_eq_single (Encodable.encode i₀), hG0, ha0, ite_eq_left hzc, ite_eq_left hzc]
    · rfl
    · intro l _ hl; rw [hzero l hl, zero_mul]
    · intro h
      refine absurd (Finset.mem_range.2 ?_) h
      unfold Mcell
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => Encodable.encode i) (hmem.2 hzc))
  · rw [ite_eq_right hzc]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = Encodable.encode i₀
    · rw [hl, hG0, ite_eq_right hzc, zero_mul]
    · rw [hzero l hl, zero_mul]

/-! ### The error of the expansions -/

/-- The constant of the Poincaré inequality. -/
noncomputable def cP (d n : ℕ) : ℝ≥0∞ := 2 ^ Fintype.card (Σ _ : Fin n, Fin d) * Fintype.card (Σ _ : Fin n, Fin d)

lemma cP_ne_top : cP d n ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.natCast_ne_top _)

/-- The particles are in a large ball when the cell is not used. -/
lemma creg_compl {j : ℕ} {z : Fin n → Pt d q} (h : z ∉ creg d q n j) : ∃ i, (z i).1 ∈ {x : X d | 2 ^ j ≤ ‖x‖} := by
  unfold creg at h
  simp only [mem_ofPred_eq, not_forall, Finset.mem_Icc, not_and_or, not_le] at h
  obtain ⟨a, ha⟩ := h
  refine ⟨a.1, ?_⟩
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  have h3 : (2 : ℝ) ^ j ≤ |(z a.1).1 a.2| := by
    unfold cellOf at ha
    rw [posBasis_repr] at ha
    have e : pos z a.1 a.2 = (z a.1).1 a.2 := rfl
    rw [e] at ha
    rcases ha with ha | ha
    · have h5 : (2 : ℝ) ^ j * (z a.1).1 a.2 < ((-(4 ^ j) : ℤ) : ℝ) := Int.floor_lt.1 ha
      push_cast at h5
      rw [h4, ← mul_neg] at h5
      have := lt_of_mul_lt_mul_left h5 h2.le
      exact le_abs.2 (Or.inr (by linarith))
    · have h5 : ((4 ^ j : ℤ) : ℝ) ≤ (2 : ℝ) ^ j * (z a.1).1 a.2 := (Int.cast_le.2 ha.le).trans (Int.floor_le _)
      push_cast at h5
      rw [h4] at h5
      exact le_abs.2 (Or.inl (le_of_mul_le_mul_left h5 h2))
  exact h3.trans (PiLp.norm_apply_le (z a.1).1 a.2)

/-- The error of the expansions for the components of the states. -/
theorem Comp.texp_le (C : Comp d q s n) (j : ℕ) :
    ∫⁻ z, ‖C.ψ z - texp (confMeas d q (Fin n)) (hcell d q n) (Gcell d q n j) (Mcell d q n j) C.ψ z‖ₑ ^ 2 ∂(C.μ.prod (confMeas d q (Fin n)))
      ≤ cP d n * (1 / 4) ^ j * C.kinetic + C.dens {x | 2 ^ j ≤ ‖x‖} := by
  classical
  have hmp := measurePreserving_spinIn (d := d) (q := q) (n := n) C.μ
  have hTm := measurable_texp (confMeas d q (Fin n)) measurable_hcell C.meas (measurable_Gcell (d := d) (q := q) (n := n) j) (Mcell d q n j)
  have hm : Measurable fun z => ‖C.ψ z - texp (confMeas d q (Fin n)) (hcell d q n) (Gcell d q n j) (Mcell d q n j) C.ψ z‖ₑ ^ 2 :=
    (C.meas.sub hTm).eNorm.pow_const 2
  set f := C.ψ ∘ spinIn (d := d) (q := q) (n := n) (Ω := C.Ω) with hf
  have hfm : Measurable f := C.meas.comp hmp.measurable
  have hf2 : ∫⁻ p, ‖f p‖ₑ ^ 2 ∂((C.μ.prod Measure.count).prod volume) ≠ ∞ := by
    have := hmp.lintegral_comp C.measurable_sq
    rw [show ∫⁻ p, ‖f p‖ₑ ^ 2 ∂((C.μ.prod Measure.count).prod volume) = _ from this]
    exact C.fin
  have hcm : Measurable fun p => (creg d q n j)ᶜ.indicator (1 : (Fin n → Pt d q) → ℝ≥0∞) (spinIn (Ω := C.Ω) p).2 * ‖f p‖ₑ ^ 2 :=
    ((measurable_one.indicator (measurableSet_creg j).compl).comp (measurable_snd.comp hmp.measurable)).mul (hfm.eNorm.pow_const 2)
  rw [← hmp.lintegral_comp hm]
  calc _ ≤ ∫⁻ p, (‖f p - cellAvg volume (posBasis d n) j f p‖ₑ ^ 2
        + (creg d q n j)ᶜ.indicator (1 : (Fin n → Pt d q) → ℝ≥0∞) (spinIn p).2 * ‖f p‖ₑ ^ 2) ∂((C.μ.prod Measure.count).prod volume) := by
        refine lintegral_mono fun p => ?_
        dsimp only
        rw [texp_cell j p]
        split_ifs with h
        · exact le_self_add
        · rw [sub_zero, indicator_of_mem (by exact h), Pi.one_apply, one_mul]
          exact le_add_self
    _ = ∫⁻ p, ‖f p - cellAvg volume (posBasis d n) j f p‖ₑ ^ 2 ∂((C.μ.prod Measure.count).prod volume)
        + ∫⁻ p, (creg d q n j)ᶜ.indicator (1 : (Fin n → Pt d q) → ℝ≥0∞) (spinIn p).2 * ‖f p‖ₑ ^ 2 ∂((C.μ.prod Measure.count).prod volume) :=
        lintegral_add_right _ hcm
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · refine (cellAvg_le volume (posBasis d n) (C.μ.prod Measure.count) j hfm hf2).trans (le_of_eq ?_)
          rw [hf, benergy_spinIn C.μ C.meas]; rfl
        · have hBm : MeasurableSet {x : X d | 2 ^ j ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
          have hφ : Measurable ({x : X d | 2 ^ j ≤ ‖x‖}.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hBm
          have h1 : Measurable fun z : C.Ω × (Fin n → Pt d q) => (creg d q n j)ᶜ.indicator (1 : (Fin n → Pt d q) → ℝ≥0∞) z.2 * ‖C.ψ z‖ₑ ^ 2 :=
            ((measurable_one.indicator (measurableSet_creg j).compl).comp measurable_snd).mul C.measurable_sq
          have h2 := hmp.lintegral_comp h1
          refine (le_of_eq h2).trans ?_
          rw [← lintegral_indicator_one hBm, C.lintegral_dens hφ]
          unfold Comp.ex expect
          refine lintegral_mono fun z => ?_
          gcongr
          by_cases h : z.2 ∈ creg d q n j
          · rw [indicator_of_notMem (by simpa using h)]; exact zero_le
          · rw [indicator_of_mem (by exact h)]
            obtain ⟨i, hi⟩ := creg_compl h
            unfold oneSum
            refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => {x : X d | 2 ^ j ≤ ‖x‖}.indicator (1 : X d → ℝ≥0∞) (z.2 i).1)
              (fun _ _ => zero_le) (Finset.mem_univ i))
            simp only
            rw [indicator_of_mem hi]; rfl

/-! ### The reduced components -/

/-- The reduced component, with the auxiliary space `ℕ`. -/
noncomputable def Comp.red (C : Comp d q s n) : Comp d q s n where
  Ω := ℕ
  mΩ := inferInstance
  μ := Measure.count
  sf := inferInstance
  ψ := redu C.μ (confMeas d q (Fin n)) (hcell d q n) C.ψ C.ψ
  meas := measurable_redu C.μ _ C.meas
  symm π m z := by
    unfold redu
    simp only [C.symm]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only; ring
  fin := ne_top_of_le_ne_top C.fin (redu_L2 _ C.μ C.meas)

/-- The reduced component has no more kinetic energy. -/
lemma Comp.kinetic_red_le (C : Comp d q s n) : C.red.kinetic ≤ C.kinetic := by
  unfold Comp.kinetic kin kinOne
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => ?_
  refine iSup_mono fun k => ?_
  unfold Flow.quot
  gcongr
  unfold Flow.incr
  set τ := partFlow d q (Fin n) i (coord c) with hτ
  have hmp := τ.mp (step k)
  have hm1 : Measurable fun z : C.Ω × (Fin n → Pt d q) => C.ψ (z.1, τ.act (step k) z.2) - C.ψ z :=
    (C.meas.comp (measurable_fst.prodMk (hmp.measurable.comp measurable_snd))).sub C.meas
  have hm2 : Measurable fun z : ℕ × (Fin n → Pt d q) => C.red.ψ (z.1, τ.act (step k) z.2) - C.red.ψ z :=
    (C.red.meas.comp (measurable_fst.prodMk (hmp.measurable.comp measurable_snd))).sub C.red.meas
  have hfin : ∀ᵐ z ∂(confMeas d q (Fin n)), ∫⁻ ω, ‖C.ψ (ω, z)‖ₑ ^ 2 ∂C.μ ≠ ∞ := by
    have h1 := C.fin
    unfold mass at h1
    rw [lintegral_prod_symm' _ C.measurable_sq] at h1
    filter_upwards [ae_lt_top C.measurable_sq.lintegral_prod_left' h1] with z hz using hz.ne
  show ∫⁻ z : ℕ × (Fin n → Pt d q), ‖C.red.ψ (z.1, τ.act (step k) z.2) - C.red.ψ z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n)))
    ≤ ∫⁻ z : C.Ω × (Fin n → Pt d q), ‖C.ψ (z.1, τ.act (step k) z.2) - C.ψ z‖ₑ ^ 2 ∂(C.μ.prod (confMeas d q (Fin n)))
  rw [lintegral_natMeas _ (hm2.eNorm.pow_const 2), lintegral_prod_symm' _ (hm1.eNorm.pow_const 2)]
  refine lintegral_mono_ae ?_
  filter_upwards [hfin, hmp.quasiMeasurePreserving.ae hfin] with z h1 h2
  refine le_trans (le_of_eq (tsum_congr fun m => ?_)) (redu_bessel C.μ (confMeas d q (Fin n)) (h := hcell d q n) (f := C.ψ) hm1 z)
  have h3 := redu_sub C.μ (confMeas d q (Fin n)) (h := hcell d q n) (f := C.ψ) (g := fun p => C.ψ (p.1, τ.act (step k) p.2)) (g' := C.ψ) (z := z)
    (memLp_two_of (show Measurable fun ω => C.ψ (ω, τ.act (step k) z) from C.meas.comp measurable_prodMk_right) h2) (memLp_two_of (C.meas.comp measurable_prodMk_right) h1) m
  rw [h3]; rfl

/-- The bounds on the components. -/
structure Comp.Bdd (ρ : Measure (X d)) (T : ℝ≥0∞) (C : Comp d q s n) : Prop where
  tr : C.trace ≤ 1
  kin : C.kinetic ≤ T
  dens : C.dens ≤ ρ

/-- The errors. -/
noncomputable def epsC (n : ℕ) (ρ : Measure (X d)) (T : ℝ≥0∞) (j : ℕ) : ℝ≥0∞ := cP d n * (1 / 4) ^ j * T + ρ {x | 2 ^ j ≤ ‖x‖}

/-- Tight measures, which can be infinite on bounded sets. -/
def TightM (ρ : Measure (X d)) : Prop := Tendsto (fun j : ℕ => ρ {x | 2 ^ j ≤ ‖x‖}) atTop (𝓝 0)

lemma tight_of_fin {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) : TightM ρ := by
  have hfin : IsFiniteMeasure ρ := ⟨hρ.lt_top⟩
  have h3 := tendsto_measure_iInter_atTop (μ := ρ) (s := fun j : ℕ => {x : X d | 2 ^ j ≤ ‖x‖})
    (fun j => (measurableSet_le measurable_const measurable_norm).nullMeasurableSet)
    (fun i j hij x hx => (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hij).trans hx) ⟨0, measure_ne_top _ _⟩
  have h4 : (⋂ j : ℕ, {x : X d | 2 ^ j ≤ ‖x‖}) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 2)
    exact absurd (mem_iInter.1 hx j) (not_le.2 hj)
  rwa [h4, measure_empty] at h3

lemma tendsto_epsC' {ρ : Measure (X d)} (hρ : TightM ρ) {T : ℝ≥0∞} (hT : T ≠ ∞) : Tendsto (epsC n ρ T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => cP d n * (1 / 4 : ℝ≥0∞) ^ j * T) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℕ => (1 / 4 : ℝ≥0∞) ^ j) atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [one_div]; exact ENNReal.inv_lt_one.2 (by norm_num))
    have h3 := ENNReal.Tendsto.const_mul (a := cP d n * T) h2 (Or.inr (ENNReal.mul_ne_top cP_ne_top hT))
    rw [mul_zero] at h3
    refine h3.congr fun j => by ring
  have h3 := h1.add hρ
  rw [add_zero] at h3
  exact h3

section bdd

variable {ρ : Measure (X d)} (hρ : TightM ρ) {T : ℝ≥0∞} (hT : T ≠ ∞) {C : Comp d q s n}

lemma Comp.Bdd.texp_le (hC : C.Bdd ρ T) (j : ℕ) :
    ∫⁻ z, ‖C.ψ z - texp (confMeas d q (Fin n)) (hcell d q n) (Gcell d q n j) (Mcell d q n j) C.ψ z‖ₑ ^ 2 ∂(C.μ.prod (confMeas d q (Fin n)))
      ≤ epsC n ρ T j := by
  refine (C.texp_le j).trans ?_
  unfold epsC
  gcongr
  · exact hC.kin
  · exact hC.dens

include hρ hT

/-- The reduction preserves the law. -/
lemma Comp.Bdd.ex_red' (hC : C.Bdd ρ T) {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F) : C.red.ex F = C.ex F := by
  have h1 := redu_dens (confMeas d q (Fin n)) (expan_cell (tendsto_epsC' hρ hT)) C.μ C.meas C.fin hC.texp_le
  unfold Comp.ex expect
  have hm : Measurable fun z : ℕ × (Fin n → Pt d q) => F z.2 * ‖C.red.ψ z‖ₑ ^ 2 :=
    (hF.comp measurable_snd).mul (C.red.meas.eNorm.pow_const 2)
  have hm' : Measurable fun z : C.Ω × (Fin n → Pt d q) => F z.2 * ‖C.ψ z‖ₑ ^ 2 := (hF.comp measurable_snd).mul C.measurable_sq
  show ∫⁻ z : ℕ × (Fin n → Pt d q), F z.2 * ‖C.red.ψ z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) = _
  rw [lintegral_natMeas _ hm, lintegral_prod_symm' _ hm']
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with z hz
  rw [ENNReal.tsum_mul_left, lintegral_const_mul _
    (show Measurable fun ω => ‖C.ψ (ω, z)‖ₑ ^ 2 from (C.meas.comp measurable_prodMk_right).eNorm.pow_const 2), ← hz]
  rfl

omit hρ hT in
/-- **The reduced components are in a compact set.** -/
theorem exists_isCompact_red' (d q n : ℕ) (ρ : Measure (X d)) (hρ : TightM ρ) {T : ℝ≥0∞} (hT : T ≠ ∞) :
    ∃ K : Set (Lp ℂ 2 (natMeas (confMeas d q (Fin n)))), IsCompact K ∧ ∀ (s : Stat) (C : Comp d q s n), C.Bdd ρ T →
      (memLp_two_of C.red.meas C.red.fin : MemLp C.red.ψ 2 (natMeas (confMeas d q (Fin n)))).toLp ∈ K := by
  obtain ⟨K, hK, h⟩ := exists_isCompact_redu (confMeas d q (Fin n)) (expan_cell (tendsto_epsC' hρ hT)) (C := 1) ENNReal.one_ne_top
  exact ⟨K, hK, fun s C hC => h C.Ω C.mΩ C.μ C.sf C.ψ C.meas C.fin hC.tr hC.texp_le⟩

end bdd

lemma Comp.Bdd.ex_red {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {T : ℝ≥0∞} (hT : T ≠ ∞) {C : Comp d q s n} (hC : C.Bdd ρ T)
    {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F) : C.red.ex F = C.ex F := hC.ex_red' (tight_of_fin hρ) hT hF

end GCOT
