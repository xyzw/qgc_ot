import GCOT.ExcIMS
import GCOT.Pauli
import GCOT.Transfer
import GCOT.MultState

/-!
# Removal and insertion of a particle: the ingredients

The pieces of the proof of `lem:exc_transfer`: the variational inequality for a finite family of components
(`replace_family`), the one-particle component with the wave function `√ρ` (`oneComp`), the localization of a small part for
one particle (`sum_kinOne_smallG_le`), the kinetic energy of the removed particles (`GC.sum_kinOne_loc`) and that of the
inserted particle (`kinOne_insert`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-! ### The variational inequality -/

/-- If a finite family of components has the same total mass and density as `∑ₙ eₙ Γ_n`, then its energy is at least
`∑ₙ eₙ E(Γ_n)`. -/
theorem GC.IsMinimizer.replace_family {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ : GC d q s}
    (h : Γ.IsMinimizer ħ w) {A : Type*} [Fintype A] (n : A → ℕ) (C : (a : A) → Comp d q s (n a)) {e : ℕ → ℝ≥0}
    {M : ℝ≥0} (he : ∀ k, e k ≤ M) (htot : ∑ a, (C a).trace = ∑' k, (e k : ℝ≥0∞) * (Γ k).trace)
    (hdens : ∀ φ : X d → ℝ≥0∞, Measurable φ →
      ∑ a, ∫⁻ x, φ x ∂(C a).dens = ∑' k, (e k : ℝ≥0∞) * ∫⁻ x, φ x ∂(Γ k).dens) :
    ∑' k, (e k : ℝ≥0∞) * (Γ k).energy ħ w ≤ ∑ a, (C a).energy ħ w := by
  classical
  set c : ℝ≥0 := (1 + M)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero (by positivity)
  have hc1 : ∀ k, c * e k ≤ 1 := fun k => by
    rw [hc, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (he k).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨R, h1, h2, h3⟩ := GC.exists_finite_sum ħ hw Finset.univ n fun a => (C a).smul c
  have k1 : R.tot = (Γ.smul fun k => c * e k).tot := by
    rw [h1]
    simp_rw [Comp.trace_smul]
    rw [← Finset.mul_sum, htot, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← mul_assoc, ← ENNReal.coe_mul]
    exact (Comp.trace_smul _ _).symm
  have k2 : R.dens = (Γ.smul fun k => c * e k).dens := by
    refine Comp.measure_ext_lintegral fun φ hφ => ?_
    rw [h2, lintegral_finsetSum_measure, GC.lintegral_dens]
    have e1 : ∀ a, ∫⁻ x, φ x ∂((C a).smul c).dens = c * ∫⁻ x, φ x ∂(C a).dens := fun a => by
      rw [Comp.dens_smul, lintegral_smul_measure]; rfl
    have e2 : ∀ k, ∫⁻ x, φ x ∂((Γ.smul fun k => c * e k) k).dens = c * (e k * ∫⁻ x, φ x ∂(Γ k).dens) := fun k => by
      have : ((Γ.smul fun k => c * e k) k).dens = (c * e k) • (Γ k).dens := Comp.dens_smul _ _
      rw [this, lintegral_smul_measure, ← mul_assoc, ← ENNReal.coe_mul]; rfl
    simp_rw [e1, e2]
    rw [← Finset.mul_sum, hdens φ hφ, ENNReal.tsum_mul_left]
  have key := h.replace hw (c := fun k => 1 - c * e k) (e := fun k => c * e k)
    (fun k => tsub_add_cancel_of_le (hc1 k)) k1 k2
  have k3 : (Γ.smul fun k => c * e k).energy ħ w = c * ∑' k, (e k : ℝ≥0∞) * (Γ k).energy ħ w := by
    rw [GC.energy_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← mul_assoc, ← ENNReal.coe_mul]
    exact Comp.energy_smul ħ w _ _
  have k4 : ∑ a, ((C a).smul c).energy ħ w = c * ∑ a, (C a).energy ħ w := by
    simp_rw [Comp.energy_smul]; rw [Finset.mul_sum]
  rw [k3] at key
  have := key.trans (h3.trans_eq k4)
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hc0) ENNReal.coe_ne_top).1 this

lemma BL.congr' {E : Type*} [PseudoMetricSpace E] {f g : E → ℝ} (hf : BL f) (h : ∀ x, f x = g x) : BL g := by
  rwa [funext h] at hf

/-! ### The component with one particle -/

/-- The wave function `√ρ(x) 1(σ = σ₀)` of one particle. -/
noncomputable def oneψ (r : X d → ℝ) (σ₀ : Fin q) (z : Unit × (Fin 1 → Pt d q)) : ℂ :=
  if (z.2 0).2 = σ₀ then (r (z.2 0).1 : ℂ) else 0

lemma measurable_oneψ {r : X d → ℝ} (hr : Measurable r) (σ₀ : Fin q) : Measurable (oneψ r σ₀) := by
  have h1 : Measurable fun z : Unit × (Fin 1 → Pt d q) => z.2 0 := (measurable_pi_apply 0).comp measurable_snd
  exact Measurable.ite ((measurable_snd.comp h1) (measurableSet_singleton σ₀))
    (Complex.measurable_ofReal.comp (hr.comp (measurable_fst.comp h1))) measurable_const

/-- Integrals over the variables of one particle. -/
lemma lintegral_one {F : Pt d q → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : Unit × (Fin 1 → Pt d q), F (z.2 0) ∂((Measure.dirac ()).prod (confMeas d q (Fin 1)))
      = ∑ σ, ∫⁻ x, F (x, σ) := by
  have h1 : Measurable fun z : Unit × (Fin 1 → Pt d q) => F (z.2 0) :=
    hF.comp ((measurable_pi_apply 0).comp measurable_snd)
  rw [lintegral_prod _ h1.aemeasurable, lintegral_dirac]
  have h2 : MeasurePreserving (fun z : Fin 1 → Pt d q => z 0) (confMeas d q (Fin 1)) (ptMeas d q) :=
    measurePreserving_funUnique (ptMeas d q) (Fin 1)
  have h3 := h2.lintegral_comp hF
  refine h3.trans ?_
  unfold ptMeas
  rw [lintegral_prod_symm' _ hF, lintegral_count, tsum_fintype]

/-- The component with one particle of wave function `√ρ`. -/
noncomputable def oneComp (s : Stat) {r : X d → ℝ} (hr : Measurable r) (hr2 : ∫⁻ x, ‖r x‖ₑ ^ 2 ≠ ∞) (σ₀ : Fin q) :
    Comp d q s 1 where
  Ω := Unit
  mΩ := inferInstance
  μ := Measure.dirac ()
  sf := inferInstance
  ψ := oneψ r σ₀
  meas := measurable_oneψ hr σ₀
  symm := by
    intro π ω z
    have : π = 1 := Subsingleton.elim _ _
    subst this
    cases s <;> simp [Stat.sgn]
  fin := by
    unfold mass
    have hF : Measurable fun p : Pt d q => ‖(if p.2 = σ₀ then (r p.1 : ℂ) else 0)‖ₑ ^ 2 :=
      (Measurable.ite (measurable_snd (measurableSet_singleton σ₀))
        (Complex.measurable_ofReal.comp (hr.comp measurable_fst)) measurable_const).eNorm.pow_const 2
    have h := lintegral_one hF
    unfold oneψ
    rw [h]
    refine ENNReal.sum_ne_top.2 fun σ _ => ?_
    by_cases hσ : σ = σ₀
    · simp only [hσ, ite_true, enorm_ofReal']; exact hr2
    · simp [hσ]

section one

variable {r : X d → ℝ} (hr : Measurable r) (hr2 : ∫⁻ x, ‖r x‖ₑ ^ 2 ≠ ∞) (σ₀ : Fin q)

lemma oneComp_ex {F : Pt d q → ℝ≥0∞} (hF : Measurable F) :
    (oneComp s hr hr2 σ₀).ex (fun z => F (z 0)) = ∫⁻ x, F (x, σ₀) * ‖r x‖ₑ ^ 2 := by
  have hG : Measurable fun p : Pt d q => F p * ‖(if p.2 = σ₀ then (r p.1 : ℂ) else 0)‖ₑ ^ 2 :=
    hF.mul ((Measurable.ite (measurable_snd (measurableSet_singleton σ₀))
        (Complex.measurable_ofReal.comp (hr.comp measurable_fst)) measurable_const).eNorm.pow_const 2)
  refine (lintegral_one hG).trans ?_
  rw [Finset.sum_eq_single σ₀]
  · simp only [ite_true, enorm_ofReal']
  · intro σ _ hσ; simp [hσ]
  · simp

lemma oneComp_plaw {H : (Fin 1 → X d) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x ∂(oneComp s hr hr2 σ₀).plaw = ∫⁻ x, H (fun _ => x) * ‖r x‖ₑ ^ 2 := by
  unfold Comp.plaw
  have hm : Measurable fun z : Fin 1 → Pt d q => H (pos z) := hH.comp measurable_pos
  rw [lintegral_map hH measurable_pos, Comp.lintegral_law _ hm]
  have e : ∀ z : Fin 1 → Pt d q, H (pos z) = H (fun _ => (z 0).1) := fun z => by
    congr 1; ext1 i; rw [Subsingleton.elim i 0]; rfl
  simp_rw [e]
  have hF : Measurable fun p : Pt d q => H fun _ => p.1 := hH.comp (Measurable.of_eval fun _ => measurable_fst)
  exact oneComp_ex hr hr2 σ₀ hF

lemma oneComp_trace : (oneComp s hr hr2 σ₀).trace = ∫⁻ x, ‖r x‖ₑ ^ 2 := by
  rw [← Comp.plaw_univ, ← setLIntegral_one, Measure.restrict_univ, oneComp_plaw _ _ _ measurable_const]
  simp

lemma oneComp_dens {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂(oneComp s hr hr2 σ₀).dens = ∫⁻ x, φ x * ‖r x‖ₑ ^ 2 := by
  rw [Comp.lintegral_dens _ hφ]
  have e : (oneSum φ Finset.univ : (Fin 1 → Pt d q) → ℝ≥0∞) = fun z => φ (z 0).1 := by
    ext1 z; unfold oneSum; simp
  rw [e]
  exact oneComp_ex (F := fun p => φ p.1) hr hr2 σ₀ (hφ.comp measurable_fst)

end one

/-! ### The localization of a small part, for one particle -/

section small

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [Fintype A] {P : Type} [MeasurableSpace P]
  (μ : Measure P) [SFinite μ] {u : A → (ι → X d) → ℝ} {t M : ℝ} {L : ℝ≥0}

lemma bl_smallG (hu : ∀ a, BL (u a)) (hM : ∀ a x, |u a x| ≤ M) (ht : 0 ≤ t)
    (htM : t * (Fintype.card A * M ^ 2) ≤ 1 / 2) (o : Option A) : BL (smallG u t o) := by
  cases o with
  | none =>
    have h1 : BL fun x => 1 - t * ∑ a, u a x ^ 2 := by
      have h2 := (BL.const (E := ι → X d) 1).add ((BL.sum Finset.univ fun a => (hu a).pow 2).const_mul (-t))
      refine h2.congr' fun x => ?_
      ring
    exact h1.sqrt fun x => half_le_one_sub hM ht htM x
  | some a => exact (hu a).const_mul _

/-- The kinetic energy of the particle `i` after the localization of a small part. -/
theorem sum_kinOne_smallG_le (hL : ∀ a, LipschitzWith L (u a)) (hM : ∀ a x, |u a x| ≤ M) (hM0 : 0 ≤ M) (ht : 0 ≤ t)
    (htM : t * (Fintype.card A * M ^ 2) ≤ 1 / 2) {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f) (hfin : mass μ f ≠ ∞)
    (i : ι) (hk : kinOne μ i f ≠ ∞) :
    ∑ o, kinOne μ i (fun z => (smallG u t o (pos z.2) : ℂ) * f z)
      ≤ kinOne μ i f + ENNReal.ofReal t * ∑ a, expect μ f (fun z => gradOne (u a) i (pos z))
        + ENNReal.ofReal t * (ENNReal.ofReal t * (d * ENNReal.ofReal ((2 * Fintype.card A * M * L) ^ 2) * mass μ f)) := by
  have hu : ∀ a, BL (u a) := fun a => ⟨⟨L, hL a⟩, M, hM a⟩
  have key := kinOne_polarize μ hf hfin i hk (p := fun _ : Option A => 1) (fun _ => zero_le_one)
    (bl_smallG hu hM ht htM) (BL.const 1) (fun x => by simpa using sum_smallG_sq hM ht htM x)
  simp only [ENNReal.ofReal_one, one_mul, Complex.ofReal_one] at key
  have h1 := (le_self_add.trans_eq key)
  refine h1.trans ?_
  rw [Fintype.sum_option, add_assoc]
  refine add_le_add le_rfl ?_
  rw [add_comm]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← expect_const_mul μ ENNReal.ofReal_ne_top]
    congr 1; ext1 z
    unfold gradOne
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : lineDeriv ℝ (smallG u t (some a)) (pos z) (dirP i c) = √t * lineDeriv ℝ (u a) (pos z) (dirP i c) := by
      unfold lineDeriv smallG
      exact deriv_const_mul_field _
    rw [this, eNorm_mul, mul_pow, Flow.enorm_real_sq √t, Real.sq_sqrt ht]
  · have hlip : LipschitzWith ((t * (2 * Fintype.card A * M * L)).toNNReal) (smallG u t none) := by
      refine LipschitzWith.of_dist_le_mul fun y x => ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
      have h2 := smallG_none_sub_le hM hM0 ht htM (x := x) (y := y) (δ := L * dist y x) fun a => by
        rw [← Real.dist_eq]; exact (hL a).dist_le_mul y x
      have h3 : (smallG u t none y - smallG u t none x) ^ 2 ≤ (t * (2 * Fintype.card A * M * L) * dist y x) ^ 2 := by
        refine h2.trans (le_of_eq ?_); ring
      exact abs_le_of_sq_le_sq h3 (by positivity)
    have hpt : ∀ z : ι → Pt d q, gradOne (smallG u t none) i (pos z)
        ≤ ENNReal.ofReal t * (ENNReal.ofReal t * (d * ENNReal.ofReal ((2 * Fintype.card A * M * L) ^ 2))) := by
      intro z
      unfold gradOne
      have h4 : ∀ c : Fin d, ‖lineDeriv ℝ (smallG u t none) (pos z) (dirP i c)‖ₑ ^ 2
          ≤ ENNReal.ofReal t * (ENNReal.ofReal t * ENNReal.ofReal ((2 * Fintype.card A * M * L) ^ 2)) := by
        intro c
        have h5 := norm_lineDeriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := pos z) (v := dirP i c) hlip
        rw [Real.coe_toNNReal _ (by positivity)] at h5
        have h6 := h5.trans (mul_le_of_le_one_right (by positivity) (norm_dirP i c))
        rw [Flow.enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_mul ht]
        refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) h6 2).trans (le_of_eq ?_))
        ring
      refine (Finset.sum_le_sum fun c _ => h4 c).trans (le_of_eq ?_)
      simp; ring
    calc _ ≤ expect μ f (fun _ => ENNReal.ofReal t * (ENNReal.ofReal t
          * (d * ENNReal.ofReal ((2 * Fintype.card A * M * L) ^ 2)))) :=
          lintegral_mono fun z => mul_le_mul_left (hpt z.2) _
      _ = _ := by
          unfold expect mass
          rw [lintegral_const_mul _ (hf.eNorm.pow_const 2)]; ring

end small

end GCOT
