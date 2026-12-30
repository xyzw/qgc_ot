import GCOT.Nodes

/-!
# Stability of the bosonic optimizers

`Comp.amp C` is the amplitude `√P` of the classical probability `P` of the component `C`. For a bosonic
minimizer `Γ` and any bosonic state `Γ'` with the same density,
`E(Γ') ≥ E(Γ) + ħ²/4 I(P_Γ' | P_Γ)` (`stability`), with `I` the relative Fisher information.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat} {n : ℕ}

/-! ### The amplitude -/

/-- The amplitude `√P` of the classical probability of a component. -/
noncomputable def Comp.amp (C : Comp d q s n) : (Fin n → Pt d q) → ℝ := Flow.marg C.μ C.ψ

lemma Comp.amp_nonneg (C : Comp d q s n) (z : Fin n → Pt d q) : 0 ≤ C.amp z := by
  unfold Comp.amp Flow.marg; positivity

lemma Comp.ae_fin (C : Comp d q s n) :
    ∀ᵐ z ∂(confMeas d q (Fin n)), ∫⁻ ω, ‖C.ψ (ω, z)‖ₑ ^ 2 ∂C.μ ≠ ∞ := by
  have h : ∫⁻ z, ∫⁻ ω, ‖C.ψ (ω, z)‖ₑ ^ 2 ∂C.μ ∂(confMeas d q (Fin n)) ≠ ∞ := by
    rw [← lintegral_prod_symm' _ C.measurable_sq]; exact C.fin
  have hm : Measurable fun z => ∫⁻ ω, ‖C.ψ (ω, z)‖ₑ ^ 2 ∂C.μ := C.measurable_sq.lintegral_prod_left'
  filter_upwards [ae_lt_top hm h] with z hz using hz.ne

lemma Comp.amp_sq (C : Comp d q s n) :
    ∀ᵐ z ∂(confMeas d q (Fin n)), ‖C.amp z‖ₑ ^ 2 = ∫⁻ ω, ‖C.ψ (ω, z)‖ₑ ^ 2 ∂C.μ := by
  filter_upwards [C.ae_fin] with z hz using Flow.enorm_marg_sq _ _ _ hz

lemma Comp.lintegral_amp_mul (C : Comp d q s n) {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z * ‖C.amp z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) = C.ex F := by
  unfold Comp.ex expect
  have hm : Measurable fun z : C.Ω × (Fin n → Pt d q) => F z.2 * ‖C.ψ z‖ₑ ^ 2 :=
    (hF.comp measurable_snd).mul C.measurable_sq
  rw [lintegral_prod_symm' _ hm]
  refine lintegral_congr_ae ?_
  filter_upwards [C.amp_sq] with z hz
  have h1 : Measurable fun ω => ‖C.ψ (ω, z)‖ₑ ^ 2 := C.measurable_sq.comp measurable_prodMk_right
  rw [hz, ← lintegral_const_mul _ h1]

/-- The amplitude is a bosonic wave function. -/
lemma Comp.amp_wave (C : Comp d q s n) : RealWave .boson C.amp where
  meas := Flow.measurable_marg _ C.meas
  sym := fun π z => by
    have e : C.amp (z ∘ π) = C.amp z := by
      unfold Comp.amp Flow.marg
      have h1 : ∀ ω, ‖C.ψ (ω, z ∘ π)‖ₑ = ‖C.ψ (ω, z)‖ₑ := fun ω => by
        rw [C.symm, eNorm_mul, Stat.enorm_sgn, one_mul]
      simp only [h1]
    show (C.amp (z ∘ π) : ℂ) = 1 * (C.amp z : ℂ)
    rw [e, one_mul]
  fin := by
    have h := C.lintegral_amp_mul (F := 1) measurable_one
    simp only [Pi.one_apply, one_mul] at h
    rw [h, ← C.trace_eq_ex]; exact C.trace_ne_top

lemma Comp.amp_law (C : Comp d q s n) : C.amp_wave.comp.law = C.law := by
  refine Comp.measure_ext_lintegral fun F hF => ?_
  rw [Comp.lintegral_law _ hF, Comp.lintegral_law _ hF, ← C.lintegral_amp_mul hF]
  unfold RealWave.comp
  rw [Comp.ex_pure _ _ _ hF]
  simp only [enorm_ofReal_sq]

/-- The **Hoffmann-Ostenhof inequality**: the kinetic energy of the amplitude. -/
lemma Comp.amp_kinetic_le (C : Comp d q s n) : C.amp_wave.comp.kinetic ≤ C.kinetic := by
  rw [C.amp_wave.kinetic]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ =>
    Flow.energy_marg_le _ C.μ C.meas C.fin

lemma Comp.amp_reg (C : Comp d q s n) (hk : C.kinetic ≠ ∞) : ConfReg C.amp :=
  C.amp_wave.reg (ne_top_of_le_ne_top hk C.amp_kinetic_le)

/-! ### Relative Fisher information -/

/-- `∑ ∫ (u ∂v - v ∂u)² / (u² + κ v²)`. -/
noncomputable def fisherK (κ : ℝ) (v u : (Fin n → Pt d q) → ℝ) : ℝ≥0∞ :=
  ∑ i, ∑ c, ∫⁻ z, ENNReal.ofReal
    ((u z * pd i c v z - v z * pd i c u z) ^ 2 / (u z ^ 2 + κ * v z ^ 2)) ∂(confMeas d q (Fin n))

/-- A quarter of the relative Fisher information, `∑ ∫_{u > 0} |∇v - (v/u) ∇u|² = ¼ I(v² | u²)`. -/
noncomputable def fisher (v u : (Fin n → Pt d q) → ℝ) : ℝ≥0∞ :=
  ∑ i, ∑ c, ∫⁻ z, ENNReal.ofReal
    ((u z * pd i c v z - v z * pd i c u z) ^ 2 / u z ^ 2) ∂(confMeas d q (Fin n))

/-- A quarter of the relative Fisher information `I(P_Γ' | P_Γ)` of two grand-canonical states. -/
noncomputable def GC.fisher {s' : Stat} (Γ' : GC d q s') (Γ : GC d q s) : ℝ≥0∞ :=
  ∑' n, GCOT.fisher (Γ' n).amp (Γ n).amp

lemma Flow.Reg.deriv_const_mul {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν}
    {f : Z → ℝ} (h : τ.Reg f) (c : ℝ) :
    τ.Reg (fun z => c * f z) ∧ ∀ᵐ z ∂ν, τ.deriv (fun z => c * f z) z = c * τ.deriv f z := by
  have hL : LipschitzWith ‖c‖₊ fun x : ℝ => c * x := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]; rfl
  have hr : τ.Reg (fun z => c * f z) :=
    h.comp (F := fun x : ℝ => c * x) (measurable_const_mul c) (S := univ) (fun _ => mem_univ _)
      (mem_univ _) (mul_zero c) hL.lipschitzOnWith
  refine ⟨hr, ?_⟩
  filter_upwards [Flow.deriv_comp (S := univ) h (F := fun x : ℝ => c * x) (fun _ => mem_univ _) hr]
    with z hz
  have := hz (c • ContinuousLinearMap.id ℝ ℝ)
    ((hasFDerivAt_id (𝕜 := ℝ) (f z)).const_mul c).hasFDerivWithinAt
  have e : (fun z => c * f z) = (fun x : ℝ => c * x) ∘ f := rfl
  rw [e, this]; simp

lemma RealWave.const_mul {Ψ : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) (c : ℝ) :
    RealWave s fun z => c * Ψ z where
  meas := h.meas.const_mul c
  sym := fun π z => by
    have := h.sym π z
    push_cast
    dsimp only at this ⊢
    rw [this]; ring
  fin := by
    have e : ∫⁻ z, ‖c * Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) = ‖c‖ₑ ^ 2 * ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) := by
      rw [← lintegral_const_mul _ (h.meas.eNorm.pow_const 2)]
      exact lintegral_congr fun z => by rw [eNorm_mul, mul_pow]
    rw [e]
    exact ENNReal.mul_ne_top (by simp) h.fin

lemma RealWave.const_mul_same {Ψ : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) (a : ℝ≥0) :
    (h.const_mul (√a)).comp.Same (h.comp.smul a) := by
  have e : ∀ z, ENNReal.ofReal ((√a * Ψ z) ^ 2) = a * ENNReal.ofReal (Ψ z ^ 2) := fun z => by
    rw [mul_pow, Real.sq_sqrt a.coe_nonneg, ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  constructor
  · rw [RealWave.law, Comp.law_smul, RealWave.law]
    simp only [e]
    exact withDensity_smul (a : ℝ≥0∞) (by have := h.meas; fun_prop)
  · rw [RealWave.kinetic, Comp.kinetic_smul, RealWave.kinetic, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Flow.energy_ofReal, ← Flow.energy_ofReal]
    have h1 := (partFlow d q (Fin n) i (coord c)).energy_const_mul ((√a : ℝ) : ℂ) fun z => (Ψ z : ℂ)
    rw [enorm_ofReal_sq, Flow.enorm_real_sq, Real.sq_sqrt a.coe_nonneg, ENNReal.ofReal_coe_nnreal] at h1
    rw [← h1]
    push_cast
    rfl

lemma Comp.dens_of_law {s s' : Stat} {C : Comp d q s n} {C' : Comp d q s' n} (h : C.law = C'.law) :
    C.dens = C'.dens := by
  unfold Comp.dens; rw [h]

/-- Interpolation between two bosonic components. -/
lemma Comp.interp (C : Comp d q s n) (C' : Comp d q s n) (hk : C.kinetic ≠ ∞)
    (hk' : C'.kinetic ≠ ∞) {a b : ℝ≥0} (ha : a ≠ 0) (ħ : ℝ) {w : X d → ℝ≥0∞}
    (hw : Measurable w) : ∃ R : Comp d q .boson n, R.trace = a * C.trace + b * C'.trace ∧
      R.dens = a • C.dens + b • C'.dens ∧
      R.energy ħ w + ENNReal.ofReal (ħ ^ 2) * (b * fisherK (b / a) C'.amp C.amp)
        ≤ a * C.energy ħ w + b * C'.energy ħ w := by
  have ha0 : (0 : ℝ) < a := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
  have hu := C.amp_reg hk
  have hv := C'.amp_reg hk'
  have Hu := C.amp_wave.const_mul (√a)
  have Hv := C'.amp_wave.const_mul (√b)
  have hp : ∀ z, 0 ≤ (√a * C.amp z) * (√b * C'.amp z) := fun z => by
    have := C.amp_nonneg z
    have := C'.amp_nonneg z
    positivity
  have Su := C.amp_wave.const_mul_same a
  have Sv := C'.amp_wave.const_mul_same b
  have hlaw : (Hu.pol Hv hp).comp.law = a • C.law + b • C'.law := by
    rw [Hu.pol_law Hv hp, Su.1, Sv.1, Comp.law_smul, Comp.law_smul, C.amp_law, C'.amp_law]
  have hru : ConfReg fun z => √a * C.amp z := fun i c => ((hu i c).deriv_const_mul _).1
  have hrv : ConfReg fun z => √b * C'.amp z := fun i c => ((hv i c).deriv_const_mul _).1
  have hkin := Hu.pol_kinetic Hv hp hru hrv
  have hdef : totDefect (fun z => √a * C.amp z) (fun z => √b * C'.amp z)
      = b * fisherK (b / a) C'.amp C.amp := by
    unfold totDefect fisherK
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hm : Measurable fun z => ENNReal.ofReal ((C.amp z * pd i c C'.amp z - C'.amp z * pd i c C.amp z) ^ 2
        / (C.amp z ^ 2 + b / a * C'.amp z ^ 2)) := by
      have m1 := Flow.measurable_deriv (τ := partFlow d q (Fin n) i (coord c)) C.amp
      have m2 := Flow.measurable_deriv (τ := partFlow d q (Fin n) i (coord c)) C'.amp
      have m3 := C.amp_wave.meas
      have m4 := C'.amp_wave.meas
      exact ((((m3.mul m2).sub (m4.mul m1)).pow_const 2).div
        ((m3.pow_const 2).add ((m4.pow_const 2).const_mul _))).ennreal_ofReal
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr_ae ?_
    filter_upwards [((hu i c).deriv_const_mul (√a)).2, ((hv i c).deriv_const_mul (√b)).2] with z a1 a2
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul b.coe_nonneg]
    congr 1
    unfold Flow.defect
    rw [a1, a2]
    have e1 : √(a : ℝ) ^ 2 = a := Real.sq_sqrt a.coe_nonneg
    have e2 : √(b : ℝ) ^ 2 = b := Real.sq_sqrt b.coe_nonneg
    have e3 : (√a * C.amp z * (√b * (partFlow d q (Fin n) i (coord c)).deriv C'.amp z)
        - √b * C'.amp z * (√a * (partFlow d q (Fin n) i (coord c)).deriv C.amp z)) ^ 2
        = a * (b * (C.amp z * pd i c C'.amp z - C'.amp z * pd i c C.amp z) ^ 2) := by
      have e : √a * C.amp z * (√b * (partFlow d q (Fin n) i (coord c)).deriv C'.amp z)
          - √b * C'.amp z * (√a * (partFlow d q (Fin n) i (coord c)).deriv C.amp z)
          = √a * √b * (C.amp z * pd i c C'.amp z - C'.amp z * pd i c C.amp z) := by ring
      rw [e, mul_pow, mul_pow, e1, e2, mul_assoc]
    have e4 : (√a * C.amp z) ^ 2 + (√b * C'.amp z) ^ 2
        = a * (C.amp z ^ 2 + b / a * C'.amp z ^ 2) := by
      rw [mul_pow, mul_pow, e1, e2]; field_simp
    rw [e3, e4, mul_div_mul_left _ _ ha0.ne', mul_div_assoc]
  refine ⟨(Hu.pol Hv hp).comp, ?_, ?_, ?_⟩
  · rw [Comp.trace_eq_law, hlaw, C.trace_eq_law, C'.trace_eq_law]; rfl
  · have h1 : (Hu.pol Hv hp).comp.law
        = ((C.amp_wave.comp.smul a).add (C'.amp_wave.comp.smul b)).law := by
      rw [hlaw, Comp.law_add, Comp.law_smul, Comp.law_smul, C.amp_law, C'.amp_law]
    rw [Comp.dens_congr h1, Comp.dens_add, Comp.dens_smul, Comp.dens_smul,
      Comp.dens_of_law C.amp_law, Comp.dens_of_law C'.amp_law]
  · have hcost : (Hu.pol Hv hp).comp.cost w = a * C.cost w + b * C'.cost w := by
      unfold Comp.cost
      rw [← Comp.lintegral_law _ (Comp.measurable_cost hw), hlaw, lintegral_add_measure,
        lintegral_smul_measure, lintegral_smul_measure, Comp.lintegral_law _ (Comp.measurable_cost hw),
        Comp.lintegral_law _ (Comp.measurable_cost hw)]
      rfl
    unfold Comp.energy
    rw [hcost, ← hdef]
    calc _ = ENNReal.ofReal (ħ ^ 2) * ((Hu.pol Hv hp).comp.kinetic
          + totDefect (fun z => √a * C.amp z) (fun z => √b * C'.amp z))
          + (a * C.cost w + b * C'.cost w) := by ring
      _ = ENNReal.ofReal (ħ ^ 2) * (a * C.amp_wave.comp.kinetic + b * C'.amp_wave.comp.kinetic)
          + (a * C.cost w + b * C'.cost w) := by
          rw [hkin, Su.2, Sv.2, Comp.kinetic_smul, Comp.kinetic_smul]
      _ ≤ ENNReal.ofReal (ħ ^ 2) * (a * C.kinetic + b * C'.kinetic)
          + (a * C.cost w + b * C'.cost w) := by
          gcongr
          · exact C.amp_kinetic_le
          · exact C'.amp_kinetic_le
      _ = _ := by ring

/-! ### The stability theorem -/

lemma tsum_liminf_le {ι : Type*} [Countable ι] (a : ι → ℕ → ℝ≥0∞) :
    ∑' i, liminf (a i) atTop ≤ liminf (fun j => ∑' i, a i j) atTop := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have h : ∫⁻ i, liminf (fun j => a i j) atTop ∂(Measure.count : Measure ι)
      ≤ liminf (fun j => ∫⁻ i, a i j ∂(Measure.count : Measure ι)) atTop :=
    lintegral_liminf_le fun j => measurable_of_countable _
  simpa only [lintegral_count] using h

lemma sum_liminf_le {ι : Type*} [Fintype ι] (a : ι → ℕ → ℝ≥0∞) :
    ∑ i, liminf (a i) atTop ≤ liminf (fun j => ∑ i, a i j) atTop := by
  simpa only [tsum_fintype] using tsum_liminf_le a

/-- Lower semi-continuity as `κ → 0`. -/
lemma fisher_le_liminf {u v : (Fin n → Pt d q) → ℝ} (hu : Measurable u) (hv : Measurable v) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 0)) :
    fisher v u ≤ liminf (fun j => fisherK (κ j) v u) atTop := by
  unfold fisher fisherK
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_liminf_le _)
  refine le_trans (Finset.sum_le_sum fun c _ => ?_) (sum_liminf_le _)
  have m1 := Flow.measurable_deriv (τ := partFlow d q (Fin n) i (coord c)) u
  have m2 := Flow.measurable_deriv (τ := partFlow d q (Fin n) i (coord c)) v
  refine le_trans (lintegral_mono fun z => ?_) (lintegral_liminf_le fun j =>
    ((((hu.mul m2).sub (hv.mul m1)).pow_const 2).div
        ((hu.pow_const 2).add ((hv.pow_const 2).const_mul _))).ennreal_ofReal)
  by_cases h0 : u z = 0
  · rw [h0]; simp
  · have h1 : Tendsto (fun j => ENNReal.ofReal ((u z * pd i c v z - v z * pd i c u z) ^ 2
        / (u z ^ 2 + κ j * v z ^ 2))) atTop (𝓝 (ENNReal.ofReal
        ((u z * pd i c v z - v z * pd i c u z) ^ 2 / (u z ^ 2 + 0 * v z ^ 2)))) := by
      refine ENNReal.tendsto_ofReal (tendsto_const_nhds.div (tendsto_const_nhds.add (hκ.mul_const _)) ?_)
      rw [zero_mul, add_zero]; positivity
    rw [zero_mul, add_zero] at h1
    exact h1.liminf_eq.ge

/-- **Stability for bosons** (`thm:str_stability`). For a bosonic minimizer `Γ` and any bosonic state `Γ'` of the same density,
`E(Γ') ≥ E(Γ) + ħ² ¼ I(P_Γ' | P_Γ)`. -/
theorem GC.IsMinimizer.stability {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w)
    {Γ Γ' : GC d q .boson} (h : Γ.IsMinimizer ħ w) (h1 : Γ'.tot = 1) (h2 : Γ'.dens = Γ.dens) :
    Γ.energy ħ w + ENNReal.ofReal (ħ ^ 2) * Γ'.fisher Γ ≤ Γ'.energy ħ w := by
  by_cases hfin : Γ'.energy ħ w = ∞
  · rw [hfin]; exact le_top
  have hk : ∀ n, (Γ n).kinetic ≠ ∞ := fun n =>
    Comp.kinetic_ne_top_of_energy hħ (h.comp_energy_ne_top n)
  have hk' : ∀ n, (Γ' n).kinetic ≠ ∞ := fun n => by
    refine Comp.kinetic_ne_top_of_energy hħ (w := w) fun h3 => hfin ?_
    rw [GC.energy_eq_tsum]
    exact tsum_eq_top_of_eq_top ⟨n, h3⟩
  -- the inequality before the limit
  have key : ∀ a b : ℝ≥0, a ≠ 0 → b ≠ 0 → a + b = 1 →
      Γ.energy ħ w + ENNReal.ofReal (ħ ^ 2) * ∑' n, fisherK (b / a) (Γ' n).amp (Γ n).amp
        ≤ Γ'.energy ħ w := by
    intro a b ha hb hab
    obtain ⟨R, hR1, hR2, hR3⟩ : ∃ R : GC d q .boson, (∀ n, (R n).trace = a * (Γ n).trace + b * (Γ' n).trace) ∧
        (∀ n, (R n).dens = a • (Γ n).dens + b • (Γ' n).dens) ∧
        ∀ n, (R n).energy ħ w + ENNReal.ofReal (ħ ^ 2) * (b * fisherK (b / a) (Γ' n).amp (Γ n).amp)
          ≤ a * (Γ n).energy ħ w + b * (Γ' n).energy ħ w := by
      choose R hR1 hR2 hR3 using fun n => Comp.interp (Γ n) (Γ' n) (hk n) (hk' n) ha ħ hw
      exact ⟨R, hR1, hR2, hR3⟩
    have hab' : (a : ℝ≥0∞) + b = 1 := by rw [← ENNReal.coe_add, hab]; rfl
    have t1 : R.tot = 1 := by
      have : R.tot = a * Γ.tot + b * Γ'.tot := by
        unfold GC.tot
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
        exact tsum_congr hR1
      rw [this, h.tot_eq, h1, mul_one, mul_one, hab']
    have t2 : R.dens = Γ.dens := by
      have : R.dens = a • Γ.dens + b • Γ'.dens := by
        refine Measure.ext fun S hS => ?_
        rw [add_apply, smul_apply, smul_apply]
        unfold GC.dens
        rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS, Measure.sum_apply _ hS, ENNReal.smul_def,
          ENNReal.smul_def, smul_eq_mul, smul_eq_mul, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
          ← tsum_add]
        exact tsum_congr fun n => by rw [hR2 n]; rfl
      rw [this, h2, ← add_smul, hab, one_smul]
    have t3 := h.min R t1 t2
    set D := ∑' n, fisherK (b / a) (Γ' n).amp (Γ n).amp with hD
    have t4 : R.energy ħ w + ENNReal.ofReal (ħ ^ 2) * (b * D) ≤ a * Γ.energy ħ w + b * Γ'.energy ħ w := by
      rw [GC.energy_eq_tsum, GC.energy_eq_tsum, GC.energy_eq_tsum, hD, ← ENNReal.tsum_mul_left,
        ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add]
      exact tsum_le_tsum hR3
    have t5 : a * Γ.energy ħ w + b * (Γ.energy ħ w + ENNReal.ofReal (ħ ^ 2) * D)
        ≤ a * Γ.energy ħ w + b * Γ'.energy ħ w := by
      calc _ = (a + b) * Γ.energy ħ w + ENNReal.ofReal (ħ ^ 2) * (b * D) := by ring
        _ ≤ R.energy ħ w + ENNReal.ofReal (ħ ^ 2) * (b * D) := by rw [hab', one_mul]; gcongr
        _ ≤ _ := t4
    have t6 := (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.coe_ne_top h.energy_fin)).1 t5
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hb) ENNReal.coe_ne_top).1 t6
  -- the limit
  set κ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hκdef
  have hκ : Tendsto κ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have key' : ∀ j, Γ.energy ħ w + ENNReal.ofReal (ħ ^ 2) * ∑' n, fisherK (κ j) (Γ' n).amp (Γ n).amp
      ≤ Γ'.energy ħ w := by
    intro j
    have hj : ((j : ℝ≥0) + 2) ≠ 0 := by positivity
    have := key ((j + 1) / (j + 2)) (1 / (j + 2)) (by positivity) (by positivity)
      (by rw [← add_div, div_eq_one_iff_eq hj]; ring)
    have e : (((1 / (j + 2) : ℝ≥0) : ℝ) / (((j + 1) / (j + 2) : ℝ≥0) : ℝ)) = κ j := by
      rw [hκdef]; push_cast; field_simp
    rwa [e] at this
  have hlim : ENNReal.ofReal (ħ ^ 2) * Γ'.fisher Γ
      ≤ liminf (fun j => ENNReal.ofReal (ħ ^ 2) * ∑' n, fisherK (κ j) (Γ' n).amp (Γ n).amp) atTop := by
    have h3 : Γ'.fisher Γ ≤ liminf (fun j => ∑' n, fisherK (κ j) (Γ' n).amp (Γ n).amp) atTop := by
      unfold GC.fisher
      exact (tsum_le_tsum fun n => fisher_le_liminf (Γ n).amp_wave.meas (Γ' n).amp_wave.meas hκ).trans
        (tsum_liminf_le _)
    calc _ ≤ ENNReal.ofReal (ħ ^ 2) * liminf (fun j => ∑' n, fisherK (κ j) (Γ' n).amp (Γ n).amp) atTop := by
          gcongr
      _ ≤ _ := by
          rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  calc Γ.energy ħ w + ENNReal.ofReal (ħ ^ 2) * Γ'.fisher Γ
      ≤ Γ.energy ħ w + liminf (fun j => ENNReal.ofReal (ħ ^ 2) * ∑' n, fisherK (κ j) (Γ' n).amp (Γ n).amp) atTop := by
        gcongr
    _ ≤ liminf (fun j => Γ.energy ħ w
        + ENNReal.ofReal (ħ ^ 2) * ∑' n, fisherK (κ j) (Γ' n).amp (Γ n).amp) atTop := by
        nth_rewrite 1 [← liminf_const (f := (atTop : Filter ℕ)) (Γ.energy ħ w)]
        exact ENNReal.le_liminf_add _ _
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨j, hj⟩ := hb.exists
        exact hj.trans (key' j)

end GCOT
