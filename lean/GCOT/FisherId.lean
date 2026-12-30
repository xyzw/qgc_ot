import GCOT.Excess

/-!
# The Fisher information relative to the coherent state

For a state `Γ` with `√ρ = f`, the amplitudes `√P_n` satisfy
`∑ ∫ |∇√P_n|² = ∫ |∇√ρ|² + ¼ I(P | G_ρ)` (`GC.str_identity`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat} (Γ : GC d q s)

/-- The state made of the amplitudes `√P_n`. -/
noncomputable def GC.ampS : GC d q .boson := fun n => (Γ n).amp_wave.comp

lemma GC.ampS_dens : Γ.ampS.dens = Γ.dens := by
  unfold GC.dens
  congr 1; ext1 n
  exact Comp.dens_of_law (Γ n).amp_law

lemma GC.ampS_tot : Γ.ampS.tot = Γ.tot := by
  unfold GC.tot
  exact tsum_congr fun n => by rw [Comp.trace_eq_law, Comp.trace_eq_law]; exact congrArg (· univ) (Γ n).amp_law

lemma GC.ampS_cost {w : X d → ℝ≥0∞} (hw : Measurable w) : Γ.ampS.cost w = Γ.cost w := by
  unfold GC.cost
  refine tsum_congr fun n => ?_
  unfold Comp.cost
  rw [← Comp.lintegral_law _ (Comp.measurable_cost hw), ← Comp.lintegral_law _ (Comp.measurable_cost hw)]
  have h : (Γ.ampS n).law = (Γ n).law := (Γ n).amp_law
  rw [h]

lemma GC.ampS_kinetic_le : Γ.ampS.kinetic ≤ Γ.kinetic :=
  tsum_le_tsum fun n => (Γ n).amp_kinetic_le

/-- Two square roots of the same density coincide. -/
lemma sqrtDens_unique {f g : X d → ℝ} {ρ : Measure (X d)} (hf : SqrtDens f ρ) (hg : SqrtDens g ρ) :
    f =ᵐ[volume] g := by
  have h := hf.dens.symm.trans hg.dens
  have hfm : Measurable fun x => ENNReal.ofReal (f x ^ 2) := by have := hf.meas; fun_prop
  have hgm : Measurable fun x => ENNReal.ofReal (g x ^ 2) := by have := hg.meas; fun_prop
  have hfin : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ≠ ∞ := by
    simpa only [Flow.enorm_real_sq] using hf.sq
  have h1 := (withDensity_eq_iff hfm.aemeasurable hgm.aemeasurable hfin).1 h
  filter_upwards [h1] with x hx
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).1 hx
  exact (pow_left_inj₀ (hf.nonneg x) (hg.nonneg x) two_ne_zero).1 h2

/-- `P_n` vanishes where the density vanishes. -/
lemma Comp.amp_zero {n : ℕ} (C : Comp d q s n) {T : Set (X d)} (hT : MeasurableSet T) (h : C.dens T = 0) :
    ∀ᵐ z ∂(confMeas d q (Fin n)), (∃ j, (z j).1 ∈ T) → C.amp z = 0 := by
  have hm : ∀ j : Fin n, Measurable fun z : Fin n → Pt d q => (z j).1 := fun j =>
    measurable_fst.comp (measurable_pi_apply j)
  have h1 : ∀ j, C.law {z | (z j).1 ∈ T} = 0 := by
    intro j
    unfold Comp.dens at h
    rw [sum_apply, Finset.sum_eq_zero_iff] at h
    have := h j (Finset.mem_univ _)
    rwa [Measure.map_apply (hm j) hT] at this
  have h2 : ∀ j, ∀ᵐ z ∂(confMeas d q (Fin n)), (z j).1 ∈ T → C.amp z = 0 := by
    intro j
    have h3 := h1 j
    have hS : MeasurableSet {z : Fin n → Pt d q | (z j).1 ∈ T} := hm j hT
    rw [← C.amp_law, C.amp_wave.law, withDensity_apply _ hS, lintegral_eq_zero_iff
      (by have := C.amp_wave.meas; fun_prop)] at h3
    have h4 := (ae_restrict_iff' hS).1 h3
    filter_upwards [h4] with z hz hzT
    have h5 := ENNReal.ofReal_eq_zero.1 (hz hzT)
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
  filter_upwards [ae_all_iff.2 h2] with z hz
  rintro ⟨j, hj⟩
  exact hz j hj

section id

variable {s' : Stat} {f : X d → ℝ} {Λ : GC d q .boson}

lemma weiz_congr {f g : X d → ℝ} (h : f =ᵐ[volume] g) :
    weiz f = weiz g := by
  unfold weiz
  exact Finset.sum_congr rfl fun c _ => Flow.energy_congr_ae _ h

/-- The derivative of a product state in the one-body picture. -/
lemma deriv_refW {n : ℕ} (i : Fin (n + 1)) (c : Fin d) {u : (Fin (n + 1) → Pt d q) → ℝ} (hu : ConfReg u)
    {α : ℝ} (hα : ∀ z, u z = α * ∏ j, f (z j).1) (hf : ∀ c, (trFlow d (coord c)).Reg f) :
    ∀ᵐ z ∂(((confMeas d q (Fin n)).prod Measure.count).prod volume), pd i c u (insC i z)
      = α * (∏ k, f (z.1.1 k).1) * (trFlow d (coord c)).deriv f z.2 := by
  set τ' := (trFlow d (coord c)).prodRight ((confMeas d q (Fin n)).prod (Measure.count : Measure (Fin q))) with hτ'
  have hc : ∀ t z, insC i (τ'.act t z) = (partFlow d q (Fin (n + 1)) i (coord c)).act t (insC i z) := by
    intro t z
    have := ins_shift (Ω := Unit) i ((), z.1) z.2 (t • coord c)
    exact congrArg Prod.snd this
  obtain ⟨h1, h2⟩ := (hu i c).comp_mp (τ' := τ') (measurePreserving_insC i) hc
  have hv : ∀ y x, (u ∘ insC i) (y, x) = α * (∏ k, f (y.1 k).1) * f x := by
    intro y x
    show u (insC i (y, x)) = _
    rw [hα, Fin.prod_univ_succAbove _ i]
    unfold insC
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  have h3 : ∀ᵐ y ∂((confMeas d q (Fin n)).prod (Measure.count : Measure (Fin q))), ∀ᵐ x : X d,
      τ'.deriv (u ∘ insC i) (y, x) = α * (∏ k, f (y.1 k).1) * (trFlow d (coord c)).deriv f x := by
    filter_upwards [h1.slice] with y hy
    have e : (fun x => (u ∘ insC i) (y, x)) = fun x => α * (∏ k, f (y.1 k).1) * f x := by
      ext1 x; exact hv y x
    rw [e] at hy
    filter_upwards [hy.2, ((hf c).deriv_const_mul (α * ∏ k, f (y.1 k).1)).2] with x a1 a2
    rw [a1, a2]
  have hm : MeasurableSet {z : ((Fin n → Pt d q) × Fin q) × X d | τ'.deriv (u ∘ insC i) z
      = α * (∏ k, f (z.1.1 k).1) * (trFlow d (coord c)).deriv f z.2} := by
    refine measurableSet_eq_fun (Flow.measurable_deriv _) ?_
    have m1 : Measurable fun y : (Fin n → Pt d q) × Fin q => ∏ k, f (y.1 k).1 :=
      Finset.measurable_fun_prod _ fun k _ => (hf c).meas.comp
        (measurable_fst.comp ((measurable_pi_apply k).comp measurable_fst))
    exact ((m1.comp measurable_fst).const_mul α).mul ((Flow.measurable_deriv _).comp measurable_snd)
  have h4 := (Measure.ae_prod_iff_ae_ae hm).2 h3
  filter_upwards [h2, h4] with z a1 a2
  rw [← a2, a1]

/-- The derivative of a real function seen as a complex one. -/
lemma deriv_ofReal {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν} {g : Z → ℝ} (h : τ.Reg g) :
    τ.Reg (fun z => (g z : ℂ)) ∧ ∀ᵐ z ∂ν, τ.deriv (fun z => (g z : ℂ)) z = ((τ.deriv g z : ℝ) : ℂ) := by
  have hr : τ.Reg (fun z => (g z : ℂ)) :=
    ⟨Complex.measurable_ofReal.comp h.meas, by simpa only [enorm_ofReal_sq] using h.sq,
      by rw [Flow.energy_ofReal]; exact h.en⟩
  refine ⟨hr, ?_⟩
  filter_upwards [Flow.deriv_comp (S := univ) h (F := fun a : ℝ => (a : ℂ)) (fun _ => mem_univ _) hr] with z hz
  exact hz Complex.ofRealCLM Complex.ofRealCLM.hasFDerivAt.hasFDerivWithinAt

instance RealWave.prob {n : ℕ} {Ψ : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) :
    IsProbabilityMeasure h.comp.μ := by
  show IsProbabilityMeasure (Measure.dirac ()); infer_instance

lemma RealWave.ψ_eq {n : ℕ} {Ψ : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ)
    (z : h.comp.Ω × (Fin n → Pt d q)) : h.comp.ψ z = (Ψ z.2 : ℂ) := rfl

lemma RealWave.deriv_ψ {n : ℕ} {Ψ : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) (hr : ConfReg Ψ)
    (i : Fin n) (c : Fin d) : ∀ᵐ z ∂(h.comp.μ.prod (confMeas d q (Fin n))),
      ((partFlow d q (Fin n) i (coord c)).prodRight h.comp.μ).deriv h.comp.ψ z
        = ((pd i c Ψ z.2 : ℝ) : ℂ) := by
  have hmp : MeasurePreserving (Prod.snd : h.comp.Ω × (Fin n → Pt d q) → (Fin n → Pt d q))
      (h.comp.μ.prod (confMeas d q (Fin n))) (confMeas d q (Fin n)) := measurePreserving_snd
  obtain ⟨h1, h2⟩ := deriv_ofReal (hr i c)
  obtain ⟨h3, h4⟩ := h1.comp_mp (τ' := (partFlow d q (Fin n) i (coord c)).prodRight h.comp.μ) hmp
    (fun t z => rfl)
  filter_upwards [h4, hmp.quasiMeasurePreserving.ae h2] with z a1 a2
  rw [← a2, ← a1]
  rfl

/-- The integrand of the relative Fisher information. -/
noncomputable def fisherI {n : ℕ} (v u : (Fin n → Pt d q) → ℝ) (i : Fin n) (c : Fin d)
    (z : Fin n → Pt d q) : ℝ≥0∞ :=
  ENNReal.ofReal ((u z * pd i c v z - v z * pd i c u z) ^ 2 / u z ^ 2)

lemma measurable_fisherI {n : ℕ} {v u : (Fin n → Pt d q) → ℝ} (hv : Measurable v) (hu : Measurable u)
    (i : Fin n) (c : Fin d) : Measurable (fisherI v u i c) := by
  have m1 := Flow.measurable_deriv (τ := partFlow d q (Fin n) i (coord c)) u
  have m2 := Flow.measurable_deriv (τ := partFlow d q (Fin n) i (coord c)) v
  exact (((hu.mul m2).sub (hv.mul m1)).pow_const 2).div (hu.pow_const 2) |>.ennreal_ofReal

/-- The excess of the state of the amplitudes in one sector, in terms of the Fisher information. -/
lemma GC.section_eq (hk : Γ.ampS.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (hf : SqrtDens f Γ.dens)
    (a : PIdx) (c : Fin d) {u : (Fin (a.1 + 1) → Pt d q) → ℝ} (hu : ConfReg u) {α : ℝ} (hα0 : α ≠ 0)
    (hα : ∀ z, u z = α * ∏ j, f (z j).1) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ z.2 * ‖(Γ.ampS.obF c).deriv Γ.ampS.obV (⟨a, z.1⟩, z.2)
        - Γ.ampS.logD c z.2 • Γ.ampS.obV (⟨a, z.1⟩, z.2)‖ₑ ^ 2
        ∂((restM d q a.1 (Γ.ampS (a.1 + 1)).μ).prod volume)
      = ∫⁻ z, φ (z a.2).1 * fisherI (Γ (a.1 + 1)).amp u a.2 c z ∂(confMeas d q (Fin (a.1 + 1))) := by
  set Λ := Γ.ampS with hΛ
  have hd' : Λ.dens univ ≠ ∞ := by rw [hΛ, Γ.ampS_dens]; exact hd
  have hw := (Γ (a.1 + 1)).amp_wave
  have hkin : hw.comp.kinetic ≠ ∞ := fun h => hk (tsum_eq_top_of_eq_top ⟨a.1 + 1, h⟩)
  have hvr : ConfReg (Γ (a.1 + 1)).amp := hw.reg hkin
  -- the measure preserving map
  have hmp1 := measurePreserving_ins (d := d) (q := q) a.2 (Λ (a.1 + 1)).μ
  have hprob : IsProbabilityMeasure (Λ (a.1 + 1)).μ := RealWave.prob hw
  have hmp2 : MeasurePreserving (Prod.snd : (Λ (a.1 + 1)).Ω × (Fin (a.1 + 1) → Pt d q) → _)
      ((Λ (a.1 + 1)).μ.prod (confMeas d q (Fin (a.1 + 1)))) (confMeas d q (Fin (a.1 + 1))) :=
    measurePreserving_snd
  have hmp := hmp2.comp hmp1
  have hm1 : Measurable fun z : Fin (a.1 + 1) → Pt d q => φ (z a.2).1 := 
    hφ.comp (measurable_fst.comp (measurable_pi_apply a.2))
  have hm2 : Measurable fun z => φ (z a.2).1 * fisherI (Γ (a.1 + 1)).amp u a.2 c z :=
    hm1.mul (measurable_fisherI hw.meas (hu a.2 c).meas a.2 c)
  rw [← hmp.lintegral_comp hm2]
  refine lintegral_congr_ae ?_
  -- the almost everywhere identities
  have A1 := Λ.ob_deriv hk hd' c a
  have A2 := hmp1.quasiMeasurePreserving.ae (RealWave.deriv_ψ hw hvr a.2 c)
  have hsq := sqrtDens_unique hf (by
    have := Λ.sqrtDens hk hd'
    rwa [hΛ, Γ.ampS_dens] at this)
  have A4 : ∀ᵐ x : X d, Λ.logD c x = (trFlow d (coord c)).deriv f x / f x := by
    filter_upwards [hsq, (hf.reg c).deriv_congr Λ.measurable_sqrtD hsq] with x b1 b2
    unfold GC.logD; rw [b2, b1]
  have hq1 : MeasureTheory.QuasiMeasurePreserving
      (Prod.snd : ((Λ (a.1 + 1)).Ω × ((Fin a.1 → Pt d q) × Fin q)) × X d → X d)
      ((restM d q a.1 (Λ (a.1 + 1)).μ).prod volume) volume := Measure.quasiMeasurePreserving_snd
  have hq2 : MeasureTheory.QuasiMeasurePreserving
      (fun z : ((Λ (a.1 + 1)).Ω × ((Fin a.1 → Pt d q) × Fin q)) × X d => (z.1.2, z.2))
      ((restM d q a.1 (Λ (a.1 + 1)).μ).prod volume)
      (((confMeas d q (Fin a.1)).prod Measure.count).prod volume) :=
    Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_prodAssoc (Λ (a.1 + 1)).μ ((confMeas d q (Fin a.1)).prod Measure.count)
        volume).quasiMeasurePreserving
  have A3 := hq2.ae (deriv_refW a.2 c hu hα hf.reg)
  have hT : MeasurableSet {x : X d | f x = 0} := hf.meas (measurableSet_singleton 0)
  have hT0 : Γ.dens {x : X d | f x = 0} = 0 := by
    rw [hf.dens, withDensity_apply _ hT, setLIntegral_congr_fun hT (g := fun _ => 0)]
    · simp
    · intro x hx
      have : f x = 0 := hx
      simp [this]
  have hT1 : (Γ (a.1 + 1)).dens {x : X d | f x = 0} = 0 := by
    refine le_antisymm (le_trans ?_ hT0.le) zero_le
    exact (Measure.le_iff'.1 (Measure.le_sum (fun n => (Γ n).dens) (a.1 + 1))) _
  have A5 := hmp.quasiMeasurePreserving.ae ((Γ (a.1 + 1)).amp_zero hT hT1)
  have A6 := hmp.quasiMeasurePreserving.ae (hvr a.2 c).deriv_eq_zero
  filter_upwards [A1, A2, hq1.ae A4, A3, A5, A6] with z a1 a2 a4 a3 a5 a6
  have e1 : (Λ.paF a c).deriv (Λ (a.1 + 1)).ψ (ins a.2 z) = ((pd a.2 c (Γ (a.1 + 1)).amp (ins a.2 z).2 : ℝ) : ℂ) :=
    a2
  have e2 : Λ.obV (⟨a, z.1⟩, z.2) = (((Γ (a.1 + 1)).amp (ins a.2 z).2 : ℝ) : ℂ) := rfl
  have e3 : u (ins a.2 z).2 = α * (∏ k, f (z.1.2.1 k).1) * f z.2 := by
    rw [hα, Fin.prod_univ_succAbove _ a.2]
    unfold ins
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  have e4 : pd a.2 c u (ins a.2 z).2 = α * (∏ k, f (z.1.2.1 k).1) * (trFlow d (coord c)).deriv f z.2 := a3
  have e5 : (∃ j, f ((ins a.2 z).2 j).1 = 0) → (Γ (a.1 + 1)).amp (ins a.2 z).2 = 0 := a5
  have e6 : (Γ (a.1 + 1)).amp (ins a.2 z).2 = 0 → pd a.2 c (Γ (a.1 + 1)).amp (ins a.2 z).2 = 0 := a6
  show _ = φ ((ins a.2 z).2 a.2).1 * fisherI (Γ (a.1 + 1)).amp u a.2 c (ins a.2 z).2
  have e7 : ((ins a.2 z).2 a.2).1 = z.2 := by unfold ins; simp
  rw [e7]
  congr 1
  rw [a1]
  refine (show _ = ‖((pd a.2 c (Γ (a.1 + 1)).amp (ins a.2 z).2 : ℝ) : ℂ)
    - (Λ.logD c z.2) • (((Γ (a.1 + 1)).amp (ins a.2 z).2 : ℝ) : ℂ)‖ₑ ^ 2 from by rw [← e1, ← e2]).trans ?_
  rw [a4]
  unfold fisherI
  rw [e3, e4]
  set v := (Γ (a.1 + 1)).amp (ins a.2 z).2
  set v' := pd a.2 c (Γ (a.1 + 1)).amp (ins a.2 z).2
  set f' := (trFlow d (coord c)).deriv f z.2
  set P := ∏ k, f (z.1.2.1 k).1 with hP
  rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, enorm_ofReal_sq, Flow.enorm_real_sq]
  by_cases h0 : P * f z.2 = 0
  · have h1 : ∃ j, f ((ins a.2 z).2 j).1 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.1 h
        refine ⟨a.2.succAbove k, ?_⟩
        unfold ins; simpa using hk
      · refine ⟨a.2, ?_⟩
        unfold ins; simpa using h
    have h2 : v = 0 := e5 h1
    have h3 : v' = 0 := e6 h2
    rw [h2, h3]; simp
  · have h1 : P ≠ 0 := left_ne_zero_of_mul h0
    have h2 : f z.2 ≠ 0 := right_ne_zero_of_mul h0
    congr 1
    field_simp

/-- The excess of the state of the amplitudes, tested against a function of the position. -/
lemma GC.lintegral_theta_ampS (hk : Γ.ampS.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (hf : SqrtDens f Γ.dens)
    {G : GC d q s'} (hG : ∀ n, ConfReg (G n).amp) {α : ℕ → ℝ} (hα0 : ∀ n, α n ≠ 0)
    (hα : ∀ n z, (G n).amp z = α n * ∏ j, f (z j).1) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x * Γ.ampS.theta x
      = ∑' n, ∑ i, ∑ c, ∫⁻ z, φ (z i).1 * fisherI (Γ n).amp (G n).amp i c z ∂(confMeas d q (Fin n)) := by
  set Λ := Γ.ampS with hΛ
  have m1 : ∀ c, Measurable fun z : Λ.Ob × X d =>
      ‖(Λ.obF c).deriv Λ.obV z - Λ.logD c z.2 • Λ.obV z‖ₑ ^ 2 := fun c => by
    have m3 : Measurable (Λ.logD c) := (Flow.measurable_deriv _).div Λ.measurable_sqrtD
    exact ((Flow.measurable_deriv _).sub ((m3.comp measurable_snd).smul Λ.measurable_obV)).eNorm.pow_const 2
  have m2 : ∀ c, Measurable fun z : Λ.Ob × X d =>
      φ z.2 * ‖(Λ.obF c).deriv Λ.obV z - Λ.logD c z.2 • Λ.obV z‖ₑ ^ 2 := fun c =>
    (hφ.comp measurable_snd).mul (m1 c)
  have h1 : ∀ c, ∫⁻ x, φ x * Λ.thetaC c x
      = ∑' a : PIdx, ∫⁻ z, φ (z a.2).1 * fisherI (Γ (a.1 + 1)).amp (G (a.1 + 1)).amp a.2 c z
        ∂(confMeas d q (Fin (a.1 + 1))) := by
    intro c
    have e1 : ∫⁻ x, φ x * Λ.thetaC c x = ∫⁻ z : Λ.Ob × X d,
        φ z.2 * ‖(Λ.obF c).deriv Λ.obV z - Λ.logD c z.2 • Λ.obV z‖ₑ ^ 2 ∂(Λ.obM.prod volume) := by
      rw [lintegral_prod_symm' _ (m2 c)]
      refine lintegral_congr fun x => ?_
      unfold GC.thetaC
      have m4 : Measurable fun p => ‖(Λ.obF c).deriv Λ.obV (p, x) - Λ.logD c x • Λ.obV (p, x)‖ₑ ^ 2 :=
        (m1 c).comp measurable_prodMk_right
      exact (lintegral_const_mul _ m4).symm
    rw [e1]
    refine (lintegral_sigma_prod (fun a : PIdx => restM d q a.1 (Λ (a.1 + 1)).μ) volume (m2 c)).trans ?_
    refine tsum_congr fun a => ?_
    exact Γ.section_eq hk hd hf a c (hG (a.1 + 1)) (hα0 _) (hα _) hφ
  calc _ = ∫⁻ x, ∑ c, φ x * Λ.thetaC c x := lintegral_congr fun x => by unfold GC.theta; rw [Finset.mul_sum]
    _ = ∑ c, ∫⁻ x, φ x * Λ.thetaC c x := lintegral_finsetSum _ fun c _ => hφ.mul (Λ.measurable_thetaC c)
    _ = ∑ c, ∑' a : PIdx, ∫⁻ z, φ (z a.2).1 * fisherI (Γ (a.1 + 1)).amp (G (a.1 + 1)).amp a.2 c z
        ∂(confMeas d q (Fin (a.1 + 1))) := Finset.sum_congr rfl fun c _ => h1 c
    _ = ∑' a : PIdx, ∑ c, ∫⁻ z, φ (z a.2).1 * fisherI (Γ (a.1 + 1)).amp (G (a.1 + 1)).amp a.2 c z
        ∂(confMeas d q (Fin (a.1 + 1))) :=
      (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
    _ = _ := by
      rw [tsum_pidx, tsum_drop (g := fun n => ∑ i, ∑ c, ∫⁻ z, φ (z i).1 * fisherI (Γ n).amp (G n).amp i c z
        ∂(confMeas d q (Fin n))) (by simp)]

/-- `eq:str_identity`: for the probability `P` of a state with density `ρ = f²` and the coherent state `G`,
`∑ ∫ |∇√P_n|² = ∫ |∇√ρ|² + ¼ I(P | G)`. -/
theorem GC.str_identity (hk : Γ.ampS.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (hf : SqrtDens f Γ.dens)
    {G : GC d q s'} (hG : ∀ n, ConfReg (G n).amp) {α : ℕ → ℝ} (hα0 : ∀ n, α n ≠ 0)
    (hα : ∀ n z, (G n).amp z = α n * ∏ j, f (z j).1) :
    Γ.ampS.kinetic = weiz f + Γ.fisher G := by
  have hd' : Γ.ampS.dens univ ≠ ∞ := by rw [Γ.ampS_dens]; exact hd
  have h1 := Γ.ampS.kinetic_eq_weiz_add hk hd'
  have h2 := Γ.lintegral_theta_ampS hk hd hf hG hα0 hα (φ := 1) measurable_one
  simp only [Pi.one_apply, one_mul] at h2
  have hsq := sqrtDens_unique hf (by
    have := Γ.ampS.sqrtDens hk hd'
    rwa [Γ.ampS_dens] at this)
  rw [h1, h2, weiz_congr hsq]
  rfl

end id

end GCOT
