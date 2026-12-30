import GCOT.Split

/-!
# Two independent systems

The product `ψ ⊗ ψ'` of two wave functions, seen as a function of the particles labelled by
`ι₁ ⊕ ι₂`. Expectations factorize and the kinetic energies of the two systems add up.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable {P P' : Type} [MeasurableSpace P] [MeasurableSpace P']

/-- The product of two wave functions. -/
def tens (ψ : P × (ι₁ → Pt d q) → ℂ) (ψ' : P' × (ι₂ → Pt d q) → ℂ)
    (z : (P × P') × (ι₁ ⊕ ι₂ → Pt d q)) : ℂ :=
  ψ (z.1.1, z.2 ∘ Sum.inl) * ψ' (z.1.2, z.2 ∘ Sum.inr)

/-- The variables of the two systems. -/
def unmix (z : (P × P') × (ι₁ ⊕ ι₂ → Pt d q)) : (P × (ι₁ → Pt d q)) × (P' × (ι₂ → Pt d q)) :=
  ((z.1.1, z.2 ∘ Sum.inl), (z.1.2, z.2 ∘ Sum.inr))

variable (μ : Measure P) [SFinite μ] (μ' : Measure P') [SFinite μ']

lemma measurePreserving_unmix :
    MeasurePreserving (unmix (d := d) (q := q) (ι₁ := ι₁) (ι₂ := ι₂))
      ((μ.prod μ').prod (confMeas d q (ι₁ ⊕ ι₂)))
      ((μ.prod (confMeas d q ι₁)).prod (μ'.prod (confMeas d q ι₂))) := by
  have h0 : MeasurePreserving
      (fun z : ι₁ ⊕ ι₂ → Pt d q => ((z ∘ Sum.inl, z ∘ Sum.inr) : (ι₁ → Pt d q) × (ι₂ → Pt d q)))
      (confMeas d q (ι₁ ⊕ ι₂)) ((confMeas d q ι₁).prod (confMeas d q ι₂)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ => ptMeas d q)
  have t0 := (MeasurePreserving.id (μ.prod μ')).prod h0
  have t1 := measurePreserving_prodAssoc μ μ' ((confMeas d q ι₁).prod (confMeas d q ι₂))
  have s2 := (measurePreserving_prodAssoc μ' (confMeas d q ι₁) (confMeas d q ι₂)).symm
  have s3 : MeasurePreserving (Prod.map Prod.swap id)
      ((μ'.prod (confMeas d q ι₁)).prod (confMeas d q ι₂))
      (((confMeas d q ι₁).prod μ').prod (confMeas d q ι₂)) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
  have s4 := measurePreserving_prodAssoc (confMeas d q ι₁) μ' (confMeas d q ι₂)
  have t2 := (MeasurePreserving.id μ).prod ((s4.comp s3).comp s2)
  have t5 := (measurePreserving_prodAssoc μ (confMeas d q ι₁) (μ'.prod (confMeas d q ι₂))).symm
  exact ((t5.comp t2).comp t1).comp t0

lemma lintegral_unmix {H : (P × (ι₁ → Pt d q)) × (P' × (ι₂ → Pt d q)) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ z, H (unmix z) ∂((μ.prod μ').prod (confMeas d q (ι₁ ⊕ ι₂)))
      = ∫⁻ a, ∫⁻ b, H (a, b) ∂(μ'.prod (confMeas d q ι₂)) ∂(μ.prod (confMeas d q ι₁)) := by
  rw [(measurePreserving_unmix μ μ').lintegral_comp hH, lintegral_prod _ hH.aemeasurable]

lemma measurable_tens {ψ : P × (ι₁ → Pt d q) → ℂ} {ψ' : P' × (ι₂ → Pt d q) → ℂ}
    (hψ : Measurable ψ) (hψ' : Measurable ψ') : Measurable (tens ψ ψ') :=
  ((hψ.comp measurable_fst).mul (hψ'.comp measurable_snd)).comp
    (f := unmix) (by unfold unmix; fun_prop)

lemma moveOne_inl_comp (j : ι₁) (v : X d) (z : ι₁ ⊕ ι₂ → Pt d q) :
    moveOne (Sum.inl j) v z ∘ Sum.inl = moveOne j v (z ∘ Sum.inl)
      ∧ moveOne (Sum.inl j) v z ∘ Sum.inr = z ∘ Sum.inr := by
  constructor <;> ext1 k <;> simp [moveOne_apply]

lemma moveOne_inr_comp (j : ι₂) (v : X d) (z : ι₁ ⊕ ι₂ → Pt d q) :
    moveOne (Sum.inr j) v z ∘ Sum.inr = moveOne j v (z ∘ Sum.inr)
      ∧ moveOne (Sum.inr j) v z ∘ Sum.inl = z ∘ Sum.inl := by
  constructor <;> ext1 k <;> simp [moveOne_apply]

lemma kinOne_tens_inl {ψ : P × (ι₁ → Pt d q) → ℂ} {ψ' : P' × (ι₂ → Pt d q) → ℂ}
    (hψ : Measurable ψ) (hψ' : Measurable ψ') (j : ι₁) :
    kinOne (μ.prod μ') (Sum.inl j) (tens ψ ψ') = kinOne μ j ψ * mass μ' ψ' := by
  unfold kinOne Flow.energy
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ENNReal.iSup_mul]
  congr 1; ext k
  unfold Flow.quot Flow.incr
  rw [mul_assoc]; congr 1
  set τ := (partFlow d q ι₁ j (coord c)).prodRight μ
  have hA : Measurable fun a => ‖ψ (τ.act (step k) a) - ψ a‖ₑ ^ 2 :=
    ((hψ.comp (τ.mp _).measurable).sub hψ).eNorm.pow_const 2
  have hB : Measurable fun b => ‖ψ' b‖ₑ ^ 2 := hψ'.eNorm.pow_const 2
  have h1 := lintegral_unmix μ μ' ((hA.comp measurable_fst).fun_mul (hB.comp measurable_snd))
  have h2 : ∫⁻ a, ∫⁻ b, ‖ψ (τ.act (step k) a) - ψ a‖ₑ ^ 2 * ‖ψ' b‖ₑ ^ 2
      ∂(μ'.prod (confMeas d q ι₂)) ∂(μ.prod (confMeas d q ι₁))
      = (∫⁻ a, ‖ψ (τ.act (step k) a) - ψ a‖ₑ ^ 2 ∂(μ.prod (confMeas d q ι₁))) * mass μ' ψ' := by
    simp_rw [lintegral_const_mul _ hB]
    rw [lintegral_mul_const _ hA]; rfl
  rw [← h2]
  refine Eq.trans (lintegral_congr fun z => ?_) h1
  have e := moveOne_inl_comp (ι₂ := ι₂) j (step k • coord c) z.2
  show ‖ψ (z.1.1, moveOne (Sum.inl j) (step k • coord c) z.2 ∘ Sum.inl)
      * ψ' (z.1.2, moveOne (Sum.inl j) (step k • coord c) z.2 ∘ Sum.inr)
      - ψ (z.1.1, z.2 ∘ Sum.inl) * ψ' (z.1.2, z.2 ∘ Sum.inr)‖ₑ ^ 2 = _
  rw [e.1, e.2, ← sub_mul, eNorm_mul, mul_pow]; rfl

lemma kinOne_tens_inr {ψ : P × (ι₁ → Pt d q) → ℂ} {ψ' : P' × (ι₂ → Pt d q) → ℂ}
    (hψ : Measurable ψ) (hψ' : Measurable ψ') (j : ι₂) :
    kinOne (μ.prod μ') (Sum.inr j) (tens ψ ψ') = mass μ ψ * kinOne μ' j ψ' := by
  unfold kinOne Flow.energy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ENNReal.mul_iSup]
  congr 1; ext k
  unfold Flow.quot Flow.incr
  rw [mul_left_comm]; congr 1
  set τ := (partFlow d q ι₂ j (coord c)).prodRight μ'
  have hA : Measurable fun a => ‖ψ' (τ.act (step k) a) - ψ' a‖ₑ ^ 2 :=
    ((hψ'.comp (τ.mp _).measurable).sub hψ').eNorm.pow_const 2
  have hB : Measurable fun b => ‖ψ b‖ₑ ^ 2 := hψ.eNorm.pow_const 2
  have h1 := lintegral_unmix μ μ' ((hB.comp measurable_fst).fun_mul (hA.comp measurable_snd))
  have h2 : ∫⁻ a, ∫⁻ b, ‖ψ a‖ₑ ^ 2 * ‖ψ' (τ.act (step k) b) - ψ' b‖ₑ ^ 2
      ∂(μ'.prod (confMeas d q ι₂)) ∂(μ.prod (confMeas d q ι₁))
      = mass μ ψ * ∫⁻ a, ‖ψ' (τ.act (step k) a) - ψ' a‖ₑ ^ 2 ∂(μ'.prod (confMeas d q ι₂)) := by
    simp_rw [lintegral_const_mul _ hA]
    rw [lintegral_mul_const _ hB]; rfl
  rw [← h2]
  refine Eq.trans (lintegral_congr fun z => ?_) h1
  have e := moveOne_inr_comp (ι₁ := ι₁) j (step k • coord c) z.2
  show ‖ψ (z.1.1, moveOne (Sum.inr j) (step k • coord c) z.2 ∘ Sum.inl)
      * ψ' (z.1.2, moveOne (Sum.inr j) (step k • coord c) z.2 ∘ Sum.inr)
      - ψ (z.1.1, z.2 ∘ Sum.inl) * ψ' (z.1.2, z.2 ∘ Sum.inr)‖ₑ ^ 2 = _
  rw [e.1, e.2, ← mul_sub, eNorm_mul, mul_pow]; rfl

lemma kin_tens {ψ : P × (ι₁ → Pt d q) → ℂ} {ψ' : P' × (ι₂ → Pt d q) → ℂ}
    (hψ : Measurable ψ) (hψ' : Measurable ψ') :
    kin (μ.prod μ') (tens ψ ψ') = kin μ ψ * mass μ' ψ' + mass μ ψ * kin μ' ψ' := by
  unfold kin
  rw [Fintype.sum_sum_type]
  simp_rw [kinOne_tens_inl μ μ' hψ hψ', kinOne_tens_inr μ μ' hψ hψ']
  rw [Finset.sum_mul, Finset.mul_sum]

/-! ### Products of two components -/

section comp

variable {s : Stat} {N K : ℕ} (C : Comp d q s N) (C' : Comp d q s K)

instance : IsFiniteMeasure C.law := ⟨by rw [← C.trace_eq_law]; exact C.trace_ne_top.lt_top⟩

instance : IsFiniteMeasure C.dens := ⟨by
  rw [C.dens_univ]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) C.trace_ne_top.lt_top⟩

lemma expect_tens {F : (Fin N ⊕ Fin K → Pt d q) → ℝ≥0∞} (hF : Measurable F) :
    expect (C.μ.prod C'.μ) (tens C.ψ C'.ψ) F
      = ∫⁻ x, ∫⁻ y, F (Sum.elim x y) ∂C'.law ∂C.law := by
  have hE : Measurable fun p : (Fin N → Pt d q) × (Fin K → Pt d q) => F (Sum.elim p.1 p.2) := by
    refine hF.comp (Measurable.of_eval fun i => ?_)
    cases i
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  have hA : Measurable fun a => ‖C.ψ a‖ₑ ^ 2 := C.measurable_sq
  have hB : Measurable fun a => ‖C'.ψ a‖ₑ ^ 2 := C'.measurable_sq
  have hH : Measurable fun p : (C.Ω × (Fin N → Pt d q)) × (C'.Ω × (Fin K → Pt d q)) =>
      F (Sum.elim p.1.2 p.2.2) * ‖C'.ψ p.2‖ₑ ^ 2 * ‖C.ψ p.1‖ₑ ^ 2 :=
    ((hE.comp (g := fun p : (Fin N → Pt d q) × (Fin K → Pt d q) => F (Sum.elim p.1 p.2))
      (f := fun p : (C.Ω × (Fin N → Pt d q)) × (C'.Ω × (Fin K → Pt d q)) => (p.1.2, p.2.2))
      (by fun_prop)).mul (hB.comp measurable_snd)).mul (hA.comp measurable_fst)
  have h1 := lintegral_unmix C.μ C'.μ hH
  have h2 : expect (C.μ.prod C'.μ) (tens C.ψ C'.ψ) F
      = ∫⁻ z, F (Sum.elim (unmix z).1.2 (unmix z).2.2) * ‖C'.ψ (unmix z).2‖ₑ ^ 2
        * ‖C.ψ (unmix z).1‖ₑ ^ 2 ∂((C.μ.prod C'.μ).prod (confMeas d q (Fin N ⊕ Fin K))) := by
    unfold expect
    refine lintegral_congr fun z => ?_
    have e1 : Sum.elim (unmix z).1.2 (unmix z).2.2 = z.2 := by
      ext1 i; cases i <;> rfl
    rw [e1]
    unfold tens
    rw [eNorm_mul, mul_pow, mul_comm (‖C.ψ _‖ₑ ^ 2), mul_assoc]; rfl
  rw [h2]
  refine h1.trans ?_
  have hin : Measurable fun x => ∫⁻ y, F (Sum.elim x y) ∂C'.law := hE.lintegral_prod_right'
  rw [C.lintegral_law hin]
  unfold Comp.ex expect
  refine lintegral_congr fun a => ?_
  have hEa : Measurable fun y => F (Sum.elim a.2 y) := hE.comp measurable_prodMk_left
  have hb : Measurable fun b : C'.Ω × (Fin K → Pt d q) =>
      F (Sum.elim a.2 b.2) * ‖C'.ψ b‖ₑ ^ 2 := (hEa.comp measurable_snd).mul hB
  show ∫⁻ b, F (Sum.elim a.2 b.2) * ‖C'.ψ b‖ₑ ^ 2 * ‖C.ψ a‖ₑ ^ 2 ∂(C'.μ.prod _)
    = (∫⁻ y, F (Sum.elim a.2 y) ∂C'.law) * ‖C.ψ a‖ₑ ^ 2
  rw [lintegral_mul_const _ hb, C'.lintegral_law hEa]; rfl

lemma expect_tens_left {F : (Fin N → Pt d q) → ℝ≥0∞} (hF : Measurable F) :
    expect (C.μ.prod C'.μ) (tens C.ψ C'.ψ) (fun z => F (z ∘ Sum.inl)) = C.ex F * C'.trace := by
  have hm : Measurable fun z : Fin N ⊕ Fin K → Pt d q => F (z ∘ Sum.inl) :=
    hF.comp (by fun_prop)
  rw [expect_tens C C' hm]
  simp only [Sum.elim_comp_inl, lintegral_const]
  rw [lintegral_mul_const _ hF, C.lintegral_law hF, C'.trace_eq_law]

lemma expect_tens_right {F : (Fin K → Pt d q) → ℝ≥0∞} (hF : Measurable F) :
    expect (C.μ.prod C'.μ) (tens C.ψ C'.ψ) (fun z => F (z ∘ Sum.inr)) = C.trace * C'.ex F := by
  have hm : Measurable fun z : Fin N ⊕ Fin K → Pt d q => F (z ∘ Sum.inr) :=
    hF.comp (by fun_prop)
  rw [expect_tens C C' hm]
  simp only [Sum.elim_comp_inr, lintegral_const]
  rw [C'.lintegral_law hF, C.trace_eq_law, mul_comm]

lemma mass_tens : mass (C.μ.prod C'.μ) (tens C.ψ C'.ψ) = C.trace * C'.trace := by
  rw [mass_eq_expect]
  have := expect_tens_left C C' (F := 1) measurable_one
  rw [← C.trace_eq_ex] at this
  exact this

lemma expect_add {ι : Type} [Fintype ι] (ν : Measure P) [SFinite ν] {f : P × (ι → Pt d q) → ℂ}
    (hf : Measurable f) {F G : (ι → Pt d q) → ℝ≥0∞} (hF : Measurable F) :
    expect ν f (fun z => F z + G z) = expect ν f F + expect ν f G := by
  unfold expect
  have h : Measurable fun z : P × (ι → Pt d q) => F z.2 * ‖f z‖ₑ ^ 2 :=
    (hF.comp measurable_snd).mul (hf.eNorm.pow_const 2)
  rw [← lintegral_add_left h]
  exact lintegral_congr fun z => add_mul _ _ _

lemma expect_tens_oneSum {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    expect (C.μ.prod C'.μ) (tens C.ψ C'.ψ) (oneSum φ Finset.univ)
      = C'.trace * ∫⁻ x, φ x ∂C.dens + C.trace * ∫⁻ x, φ x ∂C'.dens := by
  have h : (oneSum φ Finset.univ : (Fin N ⊕ Fin K → Pt d q) → ℝ≥0∞)
      = fun z => oneSum φ Finset.univ (z ∘ Sum.inl) + oneSum φ Finset.univ (z ∘ Sum.inr) := by
    ext1 z; simp [oneSum, Fintype.sum_sum_type]
  have hm1 := measurable_oneSum (q := q) hφ (Finset.univ : Finset (Fin N))
  have hm2 : Measurable fun z : Fin N ⊕ Fin K → Pt d q =>
      oneSum φ Finset.univ (z ∘ Sum.inl) := hm1.comp (by fun_prop)
  rw [h, expect_add _ (measurable_tens C.meas C'.meas) hm2,
    expect_tens_left C C' hm1, expect_tens_right C C' (measurable_oneSum hφ _),
    C.lintegral_dens hφ, C'.lintegral_dens hφ, mul_comm]

/-- The interaction between the two systems only involves their densities. -/
lemma expect_tens_cross {H : X d × X d → ℝ≥0∞} (hH : Measurable H) :
    expect (C.μ.prod C'.μ) (tens C.ψ C'.ψ)
      (fun z => ∑ j, ∑ k, H ((z (Sum.inl j)).1, (z (Sum.inr k)).1))
      = ∫⁻ x, ∫⁻ y, H (x, y) ∂C'.dens ∂C.dens := by
  rw [expect_tens C C' (by fun_prop)]
  have h1 : ∀ x, ∫⁻ y, H (x, y) ∂C'.dens = ∑ k, ∫⁻ y, H (x, (y k).1) ∂C'.law := by
    intro x
    have hx : Measurable fun y => H (x, y) := hH.comp measurable_prodMk_left
    unfold Comp.dens
    rw [lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun k _ => lintegral_map hx (by fun_prop)
  have hm : Measurable fun x => ∫⁻ y, H (x, y) ∂C'.dens := hH.lintegral_prod_right'
  have h2 : ∫⁻ x, ∫⁻ y, H (x, y) ∂C'.dens ∂C.dens
      = ∑ j, ∫⁻ x, ∫⁻ y, H ((x j).1, y) ∂C'.dens ∂C.law := by
    conv_lhs => rw [Comp.dens]
    rw [lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun k _ => lintegral_map hm (by fun_prop)
  have hm' : ∀ j : Fin N, Measurable fun x : Fin N → Pt d q => ∫⁻ y, H ((x j).1, y) ∂C'.dens :=
    fun j => hm.comp (by fun_prop)
  rw [h2, ← lintegral_finsetSum _ fun j _ => hm' j]
  refine lintegral_congr fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [lintegral_finsetSum _ fun j _ => by fun_prop]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1, lintegral_finsetSum _ fun j _ => by fun_prop]

end comp
end GCOT
