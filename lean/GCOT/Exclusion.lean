import GCOT.Pauli
import GCOT.Excess
import GCOT.FisherId

/-!
# The exclusion principle for the excess (`thm:exc_exclusion`)

For a function `r` (later `r = √ρ`) and a set `B`, `gap r B` is the spectral gap of `-ρ⁻¹ div(ρ ∇ ·)` in `B` with
Neumann boundary conditions, written in terms of `v = √ρ f`: it is the infimum of
`∫_B |∇v - (∇√ρ/√ρ) v|² / ∫_B |v|²` over `v ∈ H¹(ℝ^d)` with `∫_B √ρ v = 0`. For every fermionic state with `q` spin states
`∫_B Θ_Γ ≥ gap(√ρ, B) E[(n_B - q)_+] ≥ gap(√ρ, B) (ρ(B) - q)_+`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ}

/-- The form `∫_B ρ |∇f|²`, with `v = √ρ f`. -/
noncomputable def gapNum (r : X d → ℝ) (B : Set (X d)) (v : X d → ℂ) : ℝ≥0∞ :=
  ∑ c, ∫⁻ x in B, ‖(trFlow d (coord c)).deriv v x - ((trFlow d (coord c)).deriv r x / r x) • v x‖ₑ ^ 2

/-- The functions which are tested in the definition of the gap. -/
structure GapTest (r : X d → ℝ) (B : Set (X d)) (v : X d → ℂ) : Prop where
  reg : ∀ c, (trFlow d (coord c)).Reg v
  ortho : ∫ x in B, (r x : ℂ) * v x = 0
  ne : ∫⁻ x in B, ‖v x‖ₑ ^ 2 ≠ 0

/-- The spectral gap in `B`, with Neumann boundary conditions. -/
noncomputable def gap (r : X d → ℝ) (B : Set (X d)) : ℝ≥0∞ :=
  ⨅ v : {v : X d → ℂ // GapTest r B v}, gapNum r B v.1 / ∫⁻ x in B, ‖v.1 x‖ₑ ^ 2

lemma gap_mul_le [NeZero d] {r : X d → ℝ} {B : Set (X d)} {v : X d → ℂ} (hv : ∀ c, (trFlow d (coord c)).Reg v)
    (h : ∫ x in B, (r x : ℂ) * v x = 0) : gap r B * ∫⁻ x in B, ‖v x‖ₑ ^ 2 ≤ gapNum r B v := by
  by_cases h0 : ∫⁻ x in B, ‖v x‖ₑ ^ 2 = 0
  · rw [h0]; simp
  have ht : ∫⁻ x in B, ‖v x‖ₑ ^ 2 ≠ ∞ := ne_top_of_le_ne_top (hv 0).sq (setLIntegral_le_lintegral _ _)
  rw [← ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ht)]
  exact iInf_le (fun v : {v : X d → ℂ // GapTest r B v} => gapNum r B v.1 / ∫⁻ x in B, ‖v.1 x‖ₑ ^ 2) ⟨v, ⟨hv, h, h0⟩⟩

/-- Multiplication of a real function by a complex constant. -/
lemma reg_smul_vec {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν} {g : Z → ℝ} (h : τ.Reg g) (b : ℂ) :
    τ.Reg (fun z => g z • b) ∧ ∀ᵐ z ∂ν, τ.deriv (fun z => g z • b) z = τ.deriv g z • b := by
  set L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight b with hL
  have hr : τ.Reg (L ∘ g) := h.comp (S := univ) L.continuous.measurable (fun _ => mem_univ _) (mem_univ _) (map_zero L)
    (K := ‖L‖₊) L.lipschitzWith.lipschitzOnWith
  refine ⟨hr, ?_⟩
  filter_upwards [Flow.deriv_comp (S := univ) h (F := L) (fun _ => mem_univ _) hr] with z hz
  exact hz L L.hasFDerivAt.hasFDerivWithinAt

section slice

variable [NeZero d] {r : X d → ℝ} (hr : ∀ c, (trFlow d (coord c)).Reg r) {B : Set (X d)} (hB : MeasurableSet B)
  (hne : ∫⁻ x in B, ‖r x‖ₑ ^ 2 ≠ 0)

/-- The normalized function `1_B √ρ / √ρ(B)`. -/
noncomputable def uB (r : X d → ℝ) (B : Set (X d)) : X d → ℝ :=
  B.indicator fun x => (√(∫⁻ x in B, ‖r x‖ₑ ^ 2).toReal)⁻¹ * r x

include hr hB hne

lemma uB_pos : 0 < √(∫⁻ x in B, ‖r x‖ₑ ^ 2).toReal :=
  Real.sqrt_pos.2 (ENNReal.toReal_pos hne (ne_top_of_le_ne_top (hr 0).sq (setLIntegral_le_lintegral _ _)))

lemma measurable_uB : Measurable (uB r B) := ((hr 0).meas.const_mul _).indicator hB

lemma uB_sq : ∫⁻ x, ‖uB r B x‖ₑ ^ 2 = 1 := by
  have h0 := uB_pos hr hB hne
  have ht : ∫⁻ x in B, ‖r x‖ₑ ^ 2 ≠ ∞ := ne_top_of_le_ne_top (hr 0).sq (setLIntegral_le_lintegral _ _)
  have h1 : ∀ x, ‖uB r B x‖ₑ ^ 2
      = B.indicator (fun x => ‖(√(∫⁻ x in B, ‖r x‖ₑ ^ 2).toReal)⁻¹‖ₑ ^ 2 * ‖r x‖ₑ ^ 2) x := by
    intro x
    unfold uB
    by_cases h : x ∈ B
    · rw [indicator_of_mem h, indicator_of_mem h, eNorm_mul, mul_pow]
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  simp_rw [h1]
  rw [lintegral_indicator hB, lintegral_const_mul _ ((hr 0).meas.eNorm.pow_const 2), Flow.enorm_real_sq, inv_pow,
    Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hne ht),
    ENNReal.ofReal_toReal ht, ENNReal.inv_mul_cancel hne ht]

/-- The inequality on each slice. -/
lemma gap_slice {v : X d → ℂ} (hv : ∀ c, (trFlow d (coord c)).Reg v) {γ : ℝ≥0∞} (hγ : γ ≤ gap r B) :
    γ * ∫⁻ x in B, ‖v x‖ₑ ^ 2 ≤ gapNum r B v + γ * ‖∫ x, (uB r B x : ℂ) * v x‖ₑ ^ 2 := by
  set R : ℝ := √(∫⁻ x in B, ‖r x‖ₑ ^ 2).toReal with hR
  have h0 : 0 < R := uB_pos hr hB hne
  have ht : ∫⁻ x in B, ‖r x‖ₑ ^ 2 ≠ ∞ := ne_top_of_le_ne_top (hr 0).sq (setLIntegral_le_lintegral _ _)
  set b : ℂ := ∫ x, (uB r B x : ℂ) * v x with hb
  set b' : ℂ := -((R⁻¹ : ℝ) : ℂ) * b with hb'
  set w : X d → ℂ := fun x => v x + r x • b' with hw
  have hrb := fun c => reg_smul_vec (hr c) b'
  have hwr : ∀ c, (trFlow d (coord c)).Reg w := fun c => (hv c).add (hrb c).1
  -- everything is in `L²(B)`
  have Lr : MemLp (fun x => (r x : ℂ)) 2 (volume.restrict B) := by
    refine Flow.memLp_two (Complex.measurable_ofReal.comp (hr 0).meas) ?_
    simp_rw [enorm_ofReal']; exact ht
  have Lv : MemLp v 2 (volume.restrict B) := Flow.memLp_two (hv 0).meas
    (ne_top_of_le_ne_top (hv 0).sq (setLIntegral_le_lintegral _ _))
  have Lw : MemLp w 2 (volume.restrict B) := Flow.memLp_two (hwr 0).meas
    (ne_top_of_le_ne_top (hwr 0).sq (setLIntegral_le_lintegral _ _))
  have Lrb : MemLp (fun x => r x • b') 2 (volume.restrict B) := Flow.memLp_two (hrb 0).1.meas
    (ne_top_of_le_ne_top (hrb 0).1.sq (setLIntegral_le_lintegral _ _))
  have irv : Integrable (fun x => (r x : ℂ) * v x) (volume.restrict B) := by
    have := integrable_conj_mul Lr Lv
    simpa only [Complex.conj_ofReal] using this
  have irr : Integrable (fun x => (r x : ℂ) * (r x : ℂ)) (volume.restrict B) := by
    have := integrable_conj_mul Lr Lr
    simpa only [Complex.conj_ofReal] using this
  have err : ∫ x in B, (r x : ℂ) * (r x : ℂ) = ((R ^ 2 : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    congr 1
    rw [hR, Real.sq_sqrt ENNReal.toReal_nonneg, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => mul_self_nonneg _) ((hr 0).meas.mul (hr 0).meas).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [Flow.enorm_real_sq, sq]
  have eb : b = ((R⁻¹ : ℝ) : ℂ) * ∫ x in B, (r x : ℂ) * v x := by
    rw [hb, ← integral_const_mul, ← integral_indicator hB]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    unfold uB
    by_cases h : x ∈ B
    · rw [indicator_of_mem h, indicator_of_mem h, ← hR]; push_cast; ring
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have horth : ∫ x in B, (r x : ℂ) * w x = 0 := by
    have e1 : ∀ x, (r x : ℂ) * w x = (r x : ℂ) * v x + ((r x : ℂ) * (r x : ℂ)) * b' := fun x => by
      rw [hw]; dsimp only; rw [Complex.real_smul]; ring
    simp_rw [e1]
    rw [integral_add irv (irr.mul_const b'), integral_mul_const, err, hb', eb]
    push_cast
    field_simp
    ring
  -- Pythagoras
  have hP : ∫⁻ x in B, ‖v x‖ₑ ^ 2 = (∫⁻ x in B, ‖w x‖ₑ ^ 2) + ‖b‖ₑ ^ 2 := by
    have e1 : Lv.toLp v = Lw.toLp w - Lrb.toLp _ := by
      rw [← MemLp.toLp_sub]
      refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
      rw [hw]; simp
    have e2 : ⟪Lw.toLp w, Lrb.toLp _⟫_ℂ = 0 := by
      rw [inner_toLp Lw Lrb]
      have : ∀ x, (starRingEnd ℂ) (w x) * r x • b' = (starRingEnd ℂ) ((r x : ℂ) * w x) * b' := fun x => by
        rw [map_mul, Complex.conj_ofReal, Complex.real_smul]; ring
      simp_rw [this]
      rw [integral_mul_const, integral_conj, horth]; simp
    have e3 := @norm_sub_sq ℂ _ _ _ _ (Lw.toLp w) (Lrb.toLp _)
    rw [← e1, e2] at e3
    simp only [map_zero, mul_zero, sub_zero] at e3
    rw [← Flow.norm_toLp_two Lv, e3, ENNReal.ofReal_add (by positivity) (by positivity), Flow.norm_toLp_two Lw,
      Flow.norm_toLp_two Lrb]
    congr 1
    simp_rw [eNorm_smul, mul_pow]
    rw [lintegral_mul_const _ ((hr 0).meas.eNorm.pow_const 2), hb', eNorm_mul, mul_pow, ← mul_assoc, eNorm_neg,
      enorm_ofReal', Flow.enorm_real_sq R⁻¹, inv_pow, hR, Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hne ht), ENNReal.ofReal_toReal ht, ENNReal.mul_inv_cancel hne ht,
      one_mul]
  -- the form is the same
  have hN : gapNum r B w = gapNum r B v := by
    unfold gapNum
    refine Finset.sum_congr rfl fun c _ => lintegral_congr_ae ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [(hv c).deriv_add (hrb c).1, (hrb c).2, (hr c).deriv_eq_zero] with x a1 a2 a3
    rw [hw]
    dsimp only
    rw [a1, a2]
    congr 2
    by_cases hx : r x = 0
    · rw [a3 hx, hx]; simp
    · simp only [Complex.real_smul]
      push_cast
      have : (r x : ℂ) ≠ 0 := by exact_mod_cast hx
      field_simp
      ring
  rw [hP, mul_add, ← hN]
  gcongr
  exact (mul_le_mul_left hγ _).trans (gap_mul_le hwr horth)

end slice

/-! ### The exclusion principle -/

section main

variable {s : Stat}

/-- The average `E_Γ[F(n_B)]`. -/
noncomputable def GC.exN (Γ : GC d q s) (B : Set (X d)) (F : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n, (Γ n).ex fun τ => F (numIn B τ)

lemma GC.exN_id (Γ : GC d q s) {B : Set (X d)} (hB : MeasurableSet B) :
    Γ.exN B (fun n => n) = Γ.dens B := by
  rw [← setLIntegral_one, ← lintegral_indicator hB, Γ.lintegral_dens]
  refine tsum_congr fun n => ?_
  have hm : Measurable (B.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hB
  refine Eq.trans ?_ ((Γ n).lintegral_dens hm).symm
  unfold Comp.ex expect
  refine lintegral_congr fun z => ?_
  dsimp only
  rw [numIn_cast]; rfl

lemma GC.exN_add (Γ : GC d q s) {B : Set (X d)} (hB : MeasurableSet B) (F G : ℕ → ℝ≥0∞) :
    Γ.exN B (fun n => F n + G n) = Γ.exN B F + Γ.exN B G := by
  unfold GC.exN
  rw [← tsum_add]
  refine tsum_congr fun n => ?_
  unfold Comp.ex expect
  have hm : Measurable fun z : (Γ n).Ω × (Fin n → Pt d q) => F (numIn B z.2) * ‖(Γ n).ψ z‖ₑ ^ 2 :=
    ((measurable_of_countable F).comp ((measurable_numIn hB).comp measurable_snd)).mul (Γ n).measurable_sq
  rw [← lintegral_add_left hm]
  refine lintegral_congr fun z => ?_
  rw [add_mul]

lemma GC.exN_mono (Γ : GC d q s) (B : Set (X d)) {F G : ℕ → ℝ≥0∞} (h : ∀ n, F n ≤ G n) : Γ.exN B F ≤ Γ.exN B G :=
  tsum_le_tsum fun _ => lintegral_mono fun z => mul_le_mul_left (h (numIn B z.2)) _

lemma GC.exN_const (Γ : GC d q s) (B : Set (X d)) (c : ℝ≥0∞) : Γ.exN B (fun _ => c) = c * Γ.tot := by
  unfold GC.exN GC.tot
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold Comp.ex expect Comp.trace mass
  rw [lintegral_const_mul _ (Γ n).measurable_sq]

lemma lintegral_sigmaMeas {ι : Type} {A : ι → Type} [∀ a, MeasurableSpace (A a)] (m : ∀ a, Measure (A a))
    {F : (Σ a, A a) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(sigmaMeas m) = ∑' a, ∫⁻ y, F ⟨a, y⟩ ∂(m a) := by
  unfold sigmaMeas
  rw [lintegral_sum_measure]
  exact tsum_congr fun a => lintegral_map hF (measurable_sigma_mk a)

variable [NeZero d] (Γ : GC d q .fermion) (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞)
include hk hd

/-- The average number of particles in the state `√ρ 1_B`. -/
lemma GC.lintegral_coef_le {B : Set (X d)} (hB : MeasurableSet B) (hne : ∫⁻ x in B, ‖Γ.sqrtD x‖ₑ ^ 2 ≠ 0) :
    ∫⁻ p, ‖∫ x, (uB Γ.sqrtD B x : ℂ) * Γ.obV (p, x)‖ₑ ^ 2 ∂Γ.obM ≤ Γ.exN B fun n => ((min n q : ℕ) : ℝ≥0∞) := by
  have hr := Γ.reg_sqrtD hk hd
  have hu := measurable_uB hr hB hne
  have hu1 := uB_sq hr hB hne
  have hm : Measurable fun p => ‖∫ x, (uB Γ.sqrtD B x : ℂ) * Γ.obV (p, x)‖ₑ ^ 2 := by
    have h : Measurable fun z : Γ.Ob × X d => (uB Γ.sqrtD B z.2 : ℂ) * Γ.obV z :=
      (Complex.measurable_ofReal.comp (hu.comp measurable_snd)).mul Γ.measurable_obV
    exact h.stronglyMeasurable.integral_prod_right'.measurable.eNorm.pow_const 2
  unfold GC.obM
  rw [lintegral_sigmaMeas _ hm, tsum_pidx]
  unfold GC.exN
  have h1 : ∀ n, ∑ i : Fin (n + 1), ∫⁻ y, ‖compU (uB Γ.sqrtD B) (Γ (n + 1)).ψ i y‖ₑ ^ 2
      ∂(restM d q n (Γ (n + 1)).μ) ≤ (Γ (n + 1)).ex fun τ => ((min (numIn B τ) q : ℕ) : ℝ≥0∞) := by
    intro n
    have ha : ∀ i j : Fin (n + 1), i ≠ j → ∀ ω z, (Γ (n + 1)).ψ (ω, z ∘ Equiv.swap i j) = - (Γ (n + 1)).ψ (ω, z) := by
      intro i j hij ω z
      rw [(Γ (n + 1)).symm (Equiv.swap i j) ω z]
      show ((Equiv.Perm.sign (Equiv.swap i j) : ℤ) : ℂ) * _ = _
      rw [Equiv.Perm.sign_swap hij]; simp
    exact pauli_min (Γ (n + 1)).μ hu hu1 hB (fun x hx => indicator_of_notMem hx _) (Γ (n + 1)).meas (Γ (n + 1)).fin ha
  refine (tsum_le_tsum h1).trans ?_
  exact tsum_comp_le_tsum_of_injective (f := fun n => n + 1) (add_left_injective 1)
    fun n => (Γ n).ex fun τ => ((min (numIn B τ) q : ℕ) : ℝ≥0∞)

/-- The inequality for the one-body functions, integrated over the other particles. -/
lemma GC.gap_integrated {B : Set (X d)} (hB : MeasurableSet B) (hne : ∫⁻ x in B, ‖Γ.sqrtD x‖ₑ ^ 2 ≠ 0) {γ : ℝ≥0}
    (hγ : (γ : ℝ≥0∞) ≤ gap Γ.sqrtD B) :
    γ * Γ.dens B ≤ (∫⁻ x in B, Γ.theta x) + γ * Γ.exN B fun n => ((min n q : ℕ) : ℝ≥0∞) := by
  have hr := Γ.reg_sqrtD hk hd
  have hV := Γ.measurable_obV
  have hu := measurable_uB hr hB hne
  -- the density in `B`
  have e1 : Γ.dens B = ∫⁻ p, (∫⁻ x in B, ‖Γ.obV (p, x)‖ₑ ^ 2) ∂Γ.obM := by
    have h := Γ.ob_density (φ := B.indicator fun _ => 1) (measurable_const.indicator hB)
    have hm : Measurable fun z : Γ.Ob × X d => B.indicator (fun _ => (1 : ℝ≥0∞)) z.2 * ‖Γ.obV z‖ₑ ^ 2 :=
      ((measurable_const.indicator hB).comp measurable_snd).mul (hV.eNorm.pow_const 2)
    rw [lintegral_indicator hB, setLIntegral_one, lintegral_prod _ hm.aemeasurable] at h
    rw [← h]
    refine lintegral_congr fun p => ?_
    rw [← lintegral_indicator hB]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ B <;> simp [hx]
  -- the excess in `B`
  have mD : ∀ c, Measurable fun z : Γ.Ob × X d => ‖(Γ.obF c).deriv Γ.obV z - Γ.logD c z.2 • Γ.obV z‖ₑ ^ 2 := by
    intro c
    have m1 := Flow.measurable_deriv (τ := Γ.obF c) Γ.obV
    have m2 := Flow.measurable_deriv (τ := trFlow d (coord c)) Γ.sqrtD
    have m3 : Measurable (Γ.logD c) := m2.div Γ.measurable_sqrtD
    exact (m1.sub ((m3.comp measurable_snd).smul hV)).eNorm.pow_const 2
  have e2 : ∫⁻ x in B, Γ.theta x = ∫⁻ p, (∑ c, ∫⁻ x in B,
      ‖(Γ.obF c).deriv Γ.obV (p, x) - Γ.logD c x • Γ.obV (p, x)‖ₑ ^ 2) ∂Γ.obM := by
    rw [lintegral_finsetSum _ fun c _ => (mD c).lintegral_prod_right']
    unfold GC.theta
    rw [lintegral_finsetSum _ fun c _ => Γ.measurable_thetaC c]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold GC.thetaC
    exact lintegral_lintegral_swap (f := fun x p => ‖(Γ.obF c).deriv Γ.obV (p, x) - Γ.logD c x • Γ.obV (p, x)‖ₑ ^ 2)
      ((mD c).comp measurable_swap).aemeasurable
  -- the coefficients
  have mb : Measurable fun p => ‖∫ x, (uB Γ.sqrtD B x : ℂ) * Γ.obV (p, x)‖ₑ ^ 2 := by
    have h : Measurable fun z : Γ.Ob × X d => (uB Γ.sqrtD B z.2 : ℂ) * Γ.obV z :=
      (Complex.measurable_ofReal.comp (hu.comp measurable_snd)).mul hV
    exact h.stronglyMeasurable.integral_prod_right'.measurable.eNorm.pow_const 2
  have mV : Measurable fun p => ∫⁻ x in B, ‖Γ.obV (p, x)‖ₑ ^ 2 :=
    Measurable.lintegral_prod_right' (f := fun z : Γ.Ob × X d => ‖Γ.obV z‖ₑ ^ 2) (hV.eNorm.pow_const 2)
  have hsl := ae_all_iff.2 fun c => (Γ.reg_ob hk hd c).slice Γ.obM
  calc _ = ∫⁻ p, γ * (∫⁻ x in B, ‖Γ.obV (p, x)‖ₑ ^ 2) ∂Γ.obM := by rw [e1, lintegral_const_mul _ mV]
    _ ≤ ∫⁻ p, (∑ c, ∫⁻ x in B, ‖(Γ.obF c).deriv Γ.obV (p, x) - Γ.logD c x • Γ.obV (p, x)‖ₑ ^ 2)
        + γ * ‖∫ x, (uB Γ.sqrtD B x : ℂ) * Γ.obV (p, x)‖ₑ ^ 2 ∂Γ.obM := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsl] with p hp
        have h := gap_slice hr hB hne (fun c => (hp c).1) hγ
        have h2 : gapNum Γ.sqrtD B (fun x => Γ.obV (p, x))
            = ∑ c, ∫⁻ x in B, ‖(Γ.obF c).deriv Γ.obV (p, x) - Γ.logD c x • Γ.obV (p, x)‖ₑ ^ 2 := by
          unfold gapNum
          refine Finset.sum_congr rfl fun c _ => lintegral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [(hp c).2] with x hx
          rw [← hx]; rfl
        rw [← h2]
        exact h
    _ = (∫⁻ x in B, Γ.theta x) + γ * ∫⁻ p, ‖∫ x, (uB Γ.sqrtD B x : ℂ) * Γ.obV (p, x)‖ₑ ^ 2 ∂Γ.obM := by
        rw [lintegral_add_right _ (mb.const_mul _), lintegral_const_mul _ mb, e2]
    _ ≤ _ := by gcongr; exact Γ.lintegral_coef_le hk hd hB hne

/-- **Exclusion principle for the excess** (`thm:exc_exclusion`). -/
theorem GC.exclusion {B : Set (X d)} (hB : MeasurableSet B) :
    gap Γ.sqrtD B * Γ.exN B (fun n => ((n - q : ℕ) : ℝ≥0∞)) ≤ ∫⁻ x in B, Γ.theta x := by
  have hsum : Γ.exN B (fun n => ((n - q : ℕ) : ℝ≥0∞)) + Γ.exN B (fun n => ((min n q : ℕ) : ℝ≥0∞)) = Γ.dens B := by
    rw [← Γ.exN_add hB, ← Γ.exN_id hB]
    congr 1
    ext1 n
    rw [← Nat.cast_add]
    congr 1
    omega
  have hdB : Γ.dens B ≠ ∞ := ne_top_of_le_ne_top hd (measure_mono (subset_univ _))
  have hfin : Γ.exN B (fun n => ((min n q : ℕ) : ℝ≥0∞)) ≠ ∞ := ne_top_of_le_ne_top hdB (hsum ▸ le_add_self)
  by_cases hne : ∫⁻ x in B, ‖Γ.sqrtD x‖ₑ ^ 2 = 0
  · have h0 : Γ.dens B = 0 := by
      rw [Γ.dens_eq hd, withDensity_apply _ hB, ← hne]
      exact lintegral_congr fun x => (Flow.enorm_real_sq _).symm
    have : Γ.exN B (fun n => ((n - q : ℕ) : ℝ≥0∞)) = 0 := by
      rw [h0] at hsum; exact (add_eq_zero.1 hsum).1
    rw [this]; simp
  refine ENNReal.mul_le_of_forall_lt fun γ hγ e he => ?_
  lift γ to ℝ≥0 using hγ.ne_top
  refine le_trans (mul_le_mul_right he.le _) ?_
  have h := Γ.gap_integrated hk hd hB hne hγ.le
  rw [← hsum, mul_add] at h
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin)).1 h

/-- Jensen's inequality. -/
lemma GC.le_exN_sub (htot : Γ.tot = 1) {B : Set (X d)} (hB : MeasurableSet B) :
    Γ.dens B - q ≤ Γ.exN B (fun n => ((n - q : ℕ) : ℝ≥0∞)) := by
  rw [tsub_le_iff_right, ← Γ.exN_id hB]
  calc _ ≤ Γ.exN B (fun n => ((n - q : ℕ) : ℝ≥0∞) + q) := Γ.exN_mono B fun n => by
        rw [← Nat.cast_add]; exact_mod_cast (by omega : n ≤ n - q + q)
    _ = _ := by rw [Γ.exN_add hB, Γ.exN_const, htot, mul_one]

/-- **Exclusion principle for the excess**, in terms of the density. -/
theorem GC.exclusion' (htot : Γ.tot = 1) {B : Set (X d)} (hB : MeasurableSet B) :
    gap Γ.sqrtD B * (Γ.dens B - q) ≤ ∫⁻ x in B, Γ.theta x :=
  (mul_le_mul_right (Γ.le_exN_sub hk hd htot hB) _).trans (Γ.exclusion hk hd hB)

/-- **The combination of the von Weizsäcker and of the Thomas-Fermi lower bounds** (`eq:exc_vW_TF`). -/
theorem GC.vW_TF (htot : Γ.tot = 1) {J : Type*} [Countable J] {Q : J → Set (X d)} (hQ : ∀ j, MeasurableSet (Q j))
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) {g : J → ℝ≥0∞} (hg : ∀ j, g j ≤ gap Γ.sqrtD (Q j)) :
    weiz Γ.sqrtD + ∑' j, g j * (Γ.dens (Q j) - q) ≤ Γ.kinetic := by
  rw [Γ.kinetic_eq_weiz_add hk hd]
  gcongr
  calc _ ≤ ∑' j, ∫⁻ x in Q j, Γ.theta x := tsum_le_tsum fun j =>
        (mul_le_mul_left (hg j) _).trans (Γ.exclusion' hk hd htot (hQ j))
    _ = ∫⁻ x in ⋃ j, Q j, Γ.theta x := (lintegral_iUnion hQ hdisj _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

end main

end GCOT
