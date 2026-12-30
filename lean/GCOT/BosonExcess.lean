import GCOT.Unique

/-!
# The excess of a bosonic minimizer (`prop:exc_theta` (ii))

* `GC.lintegral_tau_mul`: the kinetic energy density, tested against a function of the position;
* `GC.theta_eq_ampS`: if there is equality in the Hoffmann-Ostenhof inequality, then `Θ_Γ` is the excess of the state of
  the amplitudes `√P_n`;
* `GC.IsMinimizer.lintegral_theta`: `∫ φ Θ_{Γ*} = ¼ ∑_n ∑_i ∫ φ(x_i) P_n |∇_i log (P_n / ρ^{⊗ n})|²`, which is the weak form of
  `eq:exc_bosons`, and `∫ Θ_{Γ*} = ¼ I(P | G_ρ)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat} (Γ : GC d q s)

/-- The kinetic energy density, tested against a function of the position. -/
lemma GC.lintegral_tau_mul (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x * Γ.tau x = ∑' n, ∑ i, ∑ c, ∫⁻ z, φ (z.2 i).1 *
      ‖((partFlow d q (Fin n) i (coord c)).prodRight (Γ n).μ).deriv (Γ n).ψ z‖ₑ ^ 2
        ∂((Γ n).μ.prod (confMeas d q (Fin n))) := by
  have m1 : ∀ c, Measurable fun z : Γ.Ob × X d => ‖(Γ.obF c).deriv Γ.obV z‖ₑ ^ 2 := fun c =>
    (Flow.measurable_deriv _).eNorm.pow_const 2
  have m2 : ∀ c, Measurable fun z : Γ.Ob × X d => φ z.2 * ‖(Γ.obF c).deriv Γ.obV z‖ₑ ^ 2 := fun c =>
    (hφ.comp measurable_snd).mul (m1 c)
  have h1 : ∀ c, ∫⁻ x, φ x * ∫⁻ p, ‖(Γ.obF c).deriv Γ.obV (p, x)‖ₑ ^ 2 ∂Γ.obM
      = ∑' a : PIdx, ∫⁻ z, φ (z.2 a.2).1 * ‖(Γ.paF a c).deriv (Γ (a.1 + 1)).ψ z‖ₑ ^ 2
        ∂((Γ (a.1 + 1)).μ.prod (confMeas d q (Fin (a.1 + 1)))) := by
    intro c
    have e1 : ∫⁻ x, φ x * ∫⁻ p, ‖(Γ.obF c).deriv Γ.obV (p, x)‖ₑ ^ 2 ∂Γ.obM = ∫⁻ z : Γ.Ob × X d,
        φ z.2 * ‖(Γ.obF c).deriv Γ.obV z‖ₑ ^ 2 ∂(Γ.obM.prod volume) := by
      rw [lintegral_prod_symm' _ (m2 c)]
      refine lintegral_congr fun x => ?_
      have m4 : Measurable fun p => ‖(Γ.obF c).deriv Γ.obV (p, x)‖ₑ ^ 2 := (m1 c).comp measurable_prodMk_right
      exact (lintegral_const_mul _ m4).symm
    rw [e1]
    refine (lintegral_sigma_prod (fun a : PIdx => restM d q a.1 (Γ (a.1 + 1)).μ) volume (m2 c)).trans ?_
    refine tsum_congr fun a => ?_
    have m5 : Measurable fun z : (Γ (a.1 + 1)).Ω × (Fin (a.1 + 1) → Pt d q) =>
        φ (z.2 a.2).1 * ‖(Γ.paF a c).deriv (Γ (a.1 + 1)).ψ z‖ₑ ^ 2 := by
      have m6 : Measurable fun z : (Γ (a.1 + 1)).Ω × (Fin (a.1 + 1) → Pt d q) => (z.2 a.2).1 :=
        measurable_fst.comp ((measurable_pi_apply a.2).comp measurable_snd)
      exact (hφ.comp m6).mul ((Flow.measurable_deriv _).eNorm.pow_const 2)
    rw [← (measurePreserving_ins a.2 (Γ (a.1 + 1)).μ).lintegral_comp m5]
    refine lintegral_congr_ae ?_
    filter_upwards [Γ.ob_deriv hk hd c a] with z hz
    have e7 : ((ins a.2 z).2 a.2).1 = z.2 := by unfold ins; simp
    rw [hz, e7]
  calc _ = ∫⁻ x, ∑ c, φ x * ∫⁻ p, ‖(Γ.obF c).deriv Γ.obV (p, x)‖ₑ ^ 2 ∂Γ.obM :=
        lintegral_congr fun x => by unfold GC.tau; rw [Finset.mul_sum]
    _ = ∑ c, ∫⁻ x, φ x * ∫⁻ p, ‖(Γ.obF c).deriv Γ.obV (p, x)‖ₑ ^ 2 ∂Γ.obM :=
        lintegral_finsetSum _ fun c _ => hφ.mul (m1 c).lintegral_prod_left'
    _ = ∑ c, ∑' a : PIdx, _ := Finset.sum_congr rfl fun c _ => h1 c
    _ = ∑' a : PIdx, ∑ c, ∫⁻ z, φ (z.2 a.2).1 * ‖(Γ.paF a c).deriv (Γ (a.1 + 1)).ψ z‖ₑ ^ 2
        ∂((Γ (a.1 + 1)).μ.prod (confMeas d q (Fin (a.1 + 1)))) :=
      (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
    _ = _ := by
      rw [tsum_pidx, tsum_drop (g := fun n => ∑ i, ∑ c, ∫⁻ z, φ (z.2 i).1 *
        ‖((partFlow d q (Fin n) i (coord c)).prodRight (Γ n).μ).deriv (Γ n).ψ z‖ₑ ^ 2
          ∂((Γ n).μ.prod (confMeas d q (Fin n)))) (by simp)]

lemma GC.measurable_tau : Measurable Γ.tau :=
  Finset.measurable_fun_sum _ fun c _ => Measurable.lintegral_prod_left'
    (f := fun z : Γ.Ob × X d => ‖(Γ.obF c).deriv Γ.obV z‖ₑ ^ 2) ((Flow.measurable_deriv _).eNorm.pow_const 2)

/-- Two functions with the same integrals against all the test functions coincide. -/
lemma ae_eq_of_lintegral_mul {f g : X d → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hfin : ∫⁻ x, f x ≠ ∞)
    (h : ∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x * f x = ∫⁻ x, φ x * g x) : f =ᵐ[volume] g := by
  refine (withDensity_eq_iff hf.aemeasurable hg.aemeasurable hfin).1 ?_
  refine Comp.measure_ext_lintegral fun φ hφ => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hφ, lintegral_withDensity_eq_lintegral_mul _ hg hφ]
  simpa only [Pi.mul_apply, mul_comm] using h φ hφ

/-- The derivative of a component for which there is equality in the Hoffmann-Ostenhof inequality. -/
lemma Comp.deriv_sq_eq {n : ℕ} (C : Comp d q s n) (hk : C.kinetic ≠ ∞) (he : C.kinetic ≤ C.amp_wave.comp.kinetic)
    (i : Fin n) (c : Fin d) : ∀ᵐ z ∂(confMeas d q (Fin n)),
      ∫⁻ ω, ‖((partFlow d q (Fin n) i (coord c)).prodRight C.μ).deriv C.ψ (ω, z)‖ₑ ^ 2 ∂C.μ
        = ‖pd i c C.amp z‖ₑ ^ 2 := by
  have h1 := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (C.parallel hk he i c))
  have hz := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (C.kinetic_reg hk i c).deriv_eq_zero)
  have hz' := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae C.ψ_zero)
  filter_upwards [h1, hz, hz', C.amp_sq, (C.amp_reg hk i c).deriv_eq_zero] with z a1 a2 a3 a4 a5
  by_cases h0 : C.amp z = 0
  · rw [show pd i c C.amp z = 0 from a5 h0, lintegral_congr_ae (g := fun _ => 0)]
    · simp
    · filter_upwards [a2, a3] with ω b1 b2
      have b3 : C.ψ (ω, z) = 0 := b2 h0
      have b4 : ((partFlow d q (Fin n) i (coord c)).prodRight C.μ).deriv C.ψ (ω, z) = 0 := b1 b3
      simp [b4]
  · have hm1 : Measurable fun ω => ‖((partFlow d q (Fin n) i (coord c)).prodRight C.μ).deriv C.ψ (ω, z)‖ₑ ^ 2 :=
      ((Flow.measurable_deriv _).comp measurable_prodMk_right).eNorm.pow_const 2
    have hm2 : Measurable fun ω => ‖C.ψ (ω, z)‖ₑ ^ 2 := C.measurable_sq.comp measurable_prodMk_right
    have h2 : ‖C.amp z‖ₑ ^ 2 * ∫⁻ ω, ‖((partFlow d q (Fin n) i (coord c)).prodRight C.μ).deriv C.ψ (ω, z)‖ₑ ^ 2 ∂C.μ
        = ‖C.amp z‖ₑ ^ 2 * ‖pd i c C.amp z‖ₑ ^ 2 := by
      rw [← lintegral_const_mul _ hm1]
      calc _ = ∫⁻ ω, ‖pd i c C.amp z‖ₑ ^ 2 * ‖C.ψ (ω, z)‖ₑ ^ 2 ∂C.μ := by
            refine lintegral_congr_ae ?_
            filter_upwards [a1] with ω b1
            rw [← mul_pow, ← mul_pow, ← eNorm_smul, ← eNorm_smul]
            exact congrArg (fun v => ‖v‖ₑ ^ 2) b1
        _ = _ := by rw [lintegral_const_mul _ hm2, ← a4, mul_comm]
    exact (ENNReal.mul_right_inj (by simpa using h0) (by simp)).1 h2

/-- Equality in the Hoffmann-Ostenhof inequality holds locally: the kinetic energy densities coincide. -/
theorem GC.tau_eq_ampS (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞)
    (he : ∀ n, (Γ n).amp_wave.comp.kinetic = (Γ n).kinetic) : Γ.tau =ᵐ[volume] Γ.ampS.tau := by
  have hk' : Γ.ampS.kinetic ≠ ∞ := ne_top_of_le_ne_top hk Γ.ampS_kinetic_le
  have hd' : Γ.ampS.dens univ ≠ ∞ := by rw [Γ.ampS_dens]; exact hd
  refine ae_eq_of_lintegral_mul Γ.measurable_tau Γ.ampS.measurable_tau (by rw [Γ.lintegral_tau hk hd]; exact hk)
    fun φ hφ => ?_
  rw [Γ.lintegral_tau_mul hk hd hφ, Γ.ampS.lintegral_tau_mul hk' hd' hφ]
  refine tsum_congr fun n => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  have hkn : (Γ n).kinetic ≠ ∞ := fun h => hk (tsum_eq_top_of_eq_top ⟨n, h⟩)
  have hφi : Measurable fun z : Fin n → Pt d q => φ (z i).1 :=
    hφ.comp (measurable_fst.comp (measurable_pi_apply i))
  -- both sides are integrals over the configurations
  have key : ∀ C : Comp d q s n, C.kinetic ≠ ∞ → C.kinetic ≤ C.amp_wave.comp.kinetic →
      ∫⁻ z, φ (z.2 i).1 * ‖((partFlow d q (Fin n) i (coord c)).prodRight C.μ).deriv C.ψ z‖ₑ ^ 2
        ∂(C.μ.prod (confMeas d q (Fin n))) = ∫⁻ z, φ (z i).1 * ‖pd i c C.amp z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) := by
    intro C hC1 hC2
    have hm1 : Measurable fun z => ‖((partFlow d q (Fin n) i (coord c)).prodRight C.μ).deriv C.ψ z‖ₑ ^ 2 :=
      (Flow.measurable_deriv _).eNorm.pow_const 2
    have hm : Measurable fun z : C.Ω × (Fin n → Pt d q) => φ (z.2 i).1 *
        ‖((partFlow d q (Fin n) i (coord c)).prodRight C.μ).deriv C.ψ z‖ₑ ^ 2 := (hφi.comp measurable_snd).mul hm1
    rw [lintegral_prod_symm' _ hm]
    refine lintegral_congr_ae ?_
    filter_upwards [C.deriv_sq_eq hC1 hC2 i c] with z hz
    have hm2 : Measurable fun ω => ‖((partFlow d q (Fin n) i (coord c)).prodRight C.μ).deriv C.ψ (ω, z)‖ₑ ^ 2 :=
      hm1.comp measurable_prodMk_right
    rw [← hz]
    exact lintegral_const_mul _ hm2
  rw [key (Γ n) hkn (he n).ge]
  -- the state of the amplitudes
  have hw := (Γ n).amp_wave
  have hwk : hw.comp.kinetic ≠ ∞ := ne_top_of_le_ne_top hkn (Γ n).amp_kinetic_le
  have hm1 : Measurable fun z => ‖((partFlow d q (Fin n) i (coord c)).prodRight hw.comp.μ).deriv hw.comp.ψ z‖ₑ ^ 2 :=
    (Flow.measurable_deriv _).eNorm.pow_const 2
  have hp : IsProbabilityMeasure hw.comp.μ := hw.prob
  have hmp : MeasurePreserving (Prod.snd : hw.comp.Ω × (Fin n → Pt d q) → _)
    (hw.comp.μ.prod (confMeas d q (Fin n))) (confMeas d q (Fin n)) := measurePreserving_snd
  have hm3 : Measurable fun z => φ (z i).1 * ‖pd i c (Γ n).amp z‖ₑ ^ 2 :=
    hφi.mul ((Flow.measurable_deriv _).eNorm.pow_const 2)
  rw [← hmp.lintegral_comp hm3]
  refine lintegral_congr_ae ?_
  filter_upwards [RealWave.deriv_ψ hw (hw.reg hwk) i c] with z hz
  have hz' : ((partFlow d q (Fin n) i (coord c)).prodRight (Γ.ampS n).μ).deriv (Γ.ampS n).ψ z
    = ((pd i c (Γ n).amp z.2 : ℝ) : ℂ) := hz
  rw [hz', enorm_ofReal_sq]

/-- The excess of a state with equality in the Hoffmann-Ostenhof inequality. -/
theorem GC.theta_eq_ampS (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞)
    (he : ∀ n, (Γ n).amp_wave.comp.kinetic = (Γ n).kinetic) : Γ.theta =ᵐ[volume] Γ.ampS.theta := by
  have hk' : Γ.ampS.kinetic ≠ ∞ := ne_top_of_le_ne_top hk Γ.ampS_kinetic_le
  have hd' : Γ.ampS.dens univ ≠ ∞ := by rw [Γ.ampS_dens]; exact hd
  have hsq : Γ.sqrtD =ᵐ[volume] Γ.ampS.sqrtD := sqrtDens_unique (Γ.sqrtDens hk hd) (by
    have := Γ.ampS.sqrtDens hk' hd'
    rwa [Γ.ampS_dens] at this)
  have h1 := ae_all_iff.2 fun c => (Γ.reg_sqrtD hk hd c).deriv_congr Γ.ampS.measurable_sqrtD hsq
  have hfin : ∀ᵐ x : X d, ∀ c, ‖(trFlow d (coord c)).deriv Γ.sqrtD x‖ₑ ^ 2 ≠ ∞ :=
    Eventually.of_forall fun x c => by simp
  filter_upwards [Γ.tau_eq_ampS hk hd he, Γ.tau_eq hk hd, Γ.ampS.tau_eq hk' hd', h1, hfin] with x a1 a2 a3 a4 a5
  rw [a2, a3] at a1
  simp only [← a4] at a1
  exact (ENNReal.add_left_inj (ENNReal.sum_ne_top.2 fun c _ => a5 c)).1 a1

section min

variable {Γ : GC d q .boson} {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) {f : X d → ℝ} {ρ : Measure (X d)}
include hħ hw

/-- **The excess of a bosonic minimizer** (`eq:exc_bosons`), in the weak form: for `φ ≥ 0`,
`∫ φ Θ_{Γ*} = ¼ ∑_n ∑_i ∫ φ(x_i) P_n |∇_i log (P_n / G_{ρ, n})|²`, where `¼ P |∇ log (P / G)|² = |∇√P - √(P/G) ∇√G|²`. -/
theorem GC.IsMinimizer.lintegral_theta_mul (h : Γ.IsMinimizer ħ w) (hf : SqrtDens f ρ) (hd : Γ.dens = ρ)
    {G : GC d q .boson} (hG : G.IsCoherent f ρ) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x * Γ.theta x
      = ∑' n, ∑ i, ∑ c, ∫⁻ z, φ (z i).1 * fisherI (Γ n).amp (G n).amp i c z ∂(confMeas d q (Fin n)) := by
  subst hd
  have hk := h.kinetic_ne_top hħ
  rw [← Γ.lintegral_theta_ampS (ne_top_of_le_ne_top hk Γ.ampS_kinetic_le) h.dens_fin hf (hG.amp_reg hf)
    (fun n => (hG.pos n).ne') hG.amp hφ]
  refine lintegral_congr_ae ?_
  filter_upwards [Γ.theta_eq_ampS hk h.dens_fin (h.kinetic_amp hħ hw)] with x hx
  rw [hx]

/-- `∫ Θ_{Γ*} = ¼ I(P | G_ρ)` for a bosonic minimizer. -/
theorem GC.IsMinimizer.lintegral_theta (h : Γ.IsMinimizer ħ w) (hf : SqrtDens f ρ) (hd : Γ.dens = ρ)
    {G : GC d q .boson} (hG : G.IsCoherent f ρ) : ∫⁻ x, Γ.theta x = Γ.fisher G := by
  have h1 := h.lintegral_theta_mul hħ hw hf hd hG (φ := 1) measurable_one
  simp only [Pi.one_apply, one_mul] at h1
  exact h1

end min

end GCOT
