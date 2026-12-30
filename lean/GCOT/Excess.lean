import GCOT.Slice

/-!
# The excess kinetic energy density

Let `Γ` be a state with a finite kinetic energy, `V = √ρ Υ` its one-body data and `r = √ρ`.

* `GC.tau`: the kinetic energy density `τ_Γ`;
* `GC.theta`: the excess `Θ_Γ = ∑_c ∫ |∂_c V - (∂_c r / r) V|² = ρ |∇Υ|²`;
* `GC.tau_eq`: `τ_Γ = Θ_Γ + |∇√ρ|²` almost everywhere, and `Θ_Γ = 0` almost everywhere on `{ρ = 0}`;
* `GC.kinetic_eq_weiz_add`: `𝒯(Γ) = ∫ |∇√ρ|² + ∫ Θ_Γ`, in particular the Hoffmann-Ostenhof inequality;
* `GC.current_le`: `|j_Γ|² ≤ ρ Θ_Γ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat} (Γ : GC d q s)

/-- The function `√ρ`. -/
noncomputable def GC.sqrtD : X d → ℝ := Flow.marg Γ.obM Γ.obV

/-- The kinetic energy density. -/
noncomputable def GC.tau (x : X d) : ℝ≥0∞ := ∑ c, ∫⁻ p, ‖(Γ.obF c).deriv Γ.obV (p, x)‖ₑ ^ 2 ∂Γ.obM

/-- The logarithmic derivative of `√ρ`. -/
noncomputable def GC.logD (c : Fin d) (x : X d) : ℝ := (trFlow d (coord c)).deriv Γ.sqrtD x / Γ.sqrtD x

/-- The excess kinetic energy density in the direction `c`. -/
noncomputable def GC.thetaC (c : Fin d) (x : X d) : ℝ≥0∞ :=
  ∫⁻ p, ‖(Γ.obF c).deriv Γ.obV (p, x) - Γ.logD c x • Γ.obV (p, x)‖ₑ ^ 2 ∂Γ.obM

/-- **The excess** `Θ_Γ` of the kinetic energy density. -/
noncomputable def GC.theta (x : X d) : ℝ≥0∞ := ∑ c, Γ.thetaC c x

/-- The current, in the direction `c`. -/
noncomputable def GC.current (c : Fin d) (x : X d) : ℝ :=
  ∫ p, ((starRingEnd ℂ) (Γ.obV (p, x)) * (Γ.obF c).deriv Γ.obV (p, x)).im ∂Γ.obM

lemma GC.sqrtD_nonneg (x : X d) : 0 ≤ Γ.sqrtD x := Flow.marg_nonneg _ _ _

lemma GC.measurable_sqrtD : Measurable Γ.sqrtD := Flow.measurable_marg _ Γ.measurable_obV

lemma GC.measurable_thetaC (c : Fin d) : Measurable (Γ.thetaC c) := by
  have m1 := Flow.measurable_deriv (τ := Γ.obF c) Γ.obV
  have m2 := Flow.measurable_deriv (τ := trFlow d (coord c)) Γ.sqrtD
  have m3 : Measurable (Γ.logD c) := m2.div Γ.measurable_sqrtD
  exact Measurable.lintegral_prod_left' (f := fun z : Γ.Ob × X d =>
    ‖(Γ.obF c).deriv Γ.obV z - Γ.logD c z.2 • Γ.obV z‖ₑ ^ 2)
    ((m1.sub ((m3.comp measurable_snd).smul Γ.measurable_obV)).eNorm.pow_const 2)

lemma GC.measurable_theta : Measurable Γ.theta :=
  Finset.measurable_fun_sum _ fun c _ => Γ.measurable_thetaC c

lemma GC.obV_sq (hd : Γ.dens univ ≠ ∞) : ∫⁻ z, ‖Γ.obV z‖ₑ ^ 2 ∂(Γ.obM.prod volume) ≠ ∞ := by
  have := Γ.ob_density (φ := 1) measurable_one
  simp only [Pi.one_apply, one_mul, lintegral_const] at this
  rw [this]; exact hd

/-- The density is the square of `sqrtD`. -/
lemma GC.dens_eq (hd : Γ.dens univ ≠ ∞) :
    Γ.dens = volume.withDensity fun x => ENNReal.ofReal (Γ.sqrtD x ^ 2) := by
  have hV : Measurable fun z => ‖Γ.obV z‖ₑ ^ 2 := Γ.measurable_obV.eNorm.pow_const 2
  refine Comp.measure_ext_lintegral fun φ hφ => ?_
  have hm : Measurable fun z : Γ.Ob × X d => φ z.2 * ‖Γ.obV z‖ₑ ^ 2 := (hφ.comp measurable_snd).mul hV
  rw [← Γ.ob_density hφ, lintegral_withDensity_eq_lintegral_mul _
    (by have := Γ.measurable_sqrtD; fun_prop) hφ,
    lintegral_prod_symm' _ hm]
  refine lintegral_congr_ae ?_
  filter_upwards [(Flow.lintegral_marg_sq Γ.obM Γ.measurable_obV (Γ.obV_sq hd)).1] with x hx
  have h1 : Measurable fun p => ‖Γ.obV (p, x)‖ₑ ^ 2 := hV.comp measurable_prodMk_right
  show ∫⁻ p, φ x * ‖Γ.obV (p, x)‖ₑ ^ 2 ∂Γ.obM = ENNReal.ofReal (Γ.sqrtD x ^ 2) * φ x
  rw [lintegral_const_mul _ h1, ← Flow.enorm_marg_sq _ _ _ hx, Flow.enorm_real_sq, mul_comm]
  rfl

section fin

variable (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞)
include hk hd

lemma GC.reg_sqrtD (c : Fin d) : (trFlow d (coord c)).Reg Γ.sqrtD := (Γ.reg_ob hk hd c).marg Γ.obM

/-- The function `√ρ` of a state of finite kinetic energy is in `H¹(ℝ^d)`. -/
lemma GC.sqrtDens : SqrtDens Γ.sqrtD Γ.dens where
  nonneg := Γ.sqrtD_nonneg
  reg := Γ.reg_sqrtD hk hd
  dens := Γ.dens_eq hd
  meas := Γ.measurable_sqrtD
  sq := by
    rw [show ∫⁻ x, ‖Γ.sqrtD x‖ₑ ^ 2 = _ from
      (Flow.lintegral_marg_sq Γ.obM Γ.measurable_obV (Γ.obV_sq hd)).2]
    exact Γ.obV_sq hd

lemma GC.tauC_eq (c : Fin d) : ∀ᵐ x, ∫⁻ p, ‖(Γ.obF c).deriv Γ.obV (p, x)‖ₑ ^ 2 ∂Γ.obM
    = Γ.thetaC c x + ‖(trFlow d (coord c)).deriv Γ.sqrtD x‖ₑ ^ 2 := by
  filter_upwards [(Γ.reg_ob hk hd c).marg_deriv Γ.obM] with x hx
  exact hx.2.2

/-- **Interpretation of the excess** (`prop:exc_theta` (i)): `τ_Γ = Θ_Γ + |∇√ρ|²`. -/
theorem GC.tau_eq : ∀ᵐ x, Γ.tau x
    = Γ.theta x + ∑ c, ‖(trFlow d (coord c)).deriv Γ.sqrtD x‖ₑ ^ 2 := by
  filter_upwards [ae_all_iff.2 fun c => Γ.tauC_eq hk hd c] with x hx
  unfold GC.tau GC.theta
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => hx c

/-- `V = 0` and `∂V = 0` where `ρ = 0`. -/
lemma GC.obV_zero : ∀ᵐ x, Γ.sqrtD x = 0 → ∀ᵐ p ∂Γ.obM, Γ.obV (p, x) = 0 := by
  have hV : Measurable fun z => ‖Γ.obV z‖ₑ ^ 2 := Γ.measurable_obV.eNorm.pow_const 2
  filter_upwards [(Flow.lintegral_marg_sq Γ.obM Γ.measurable_obV (Γ.obV_sq hd)).1] with x hx h0
  have h1 : ∫⁻ p, ‖Γ.obV (p, x)‖ₑ ^ 2 ∂Γ.obM = 0 := by
    rw [← Flow.enorm_marg_sq _ _ _ hx]
    show ‖Γ.sqrtD x‖ₑ ^ 2 = 0
    rw [h0]; simp
  have h1m : Measurable fun p => ‖Γ.obV (p, x)‖ₑ ^ 2 := hV.comp measurable_prodMk_right
  rw [lintegral_eq_zero_iff h1m] at h1
  filter_upwards [h1] with p hp
  simpa using hp

/-- The excess vanishes where the density vanishes. -/
theorem GC.theta_zero : ∀ᵐ x, Γ.sqrtD x = 0 → Γ.theta x = 0 := by
  have h1 : ∀ c, ∀ᵐ x, ∀ᵐ p ∂Γ.obM, Γ.obV (p, x) = 0 → (Γ.obF c).deriv Γ.obV (p, x) = 0 := fun c =>
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (Γ.reg_ob hk hd c).deriv_eq_zero)
  filter_upwards [ae_all_iff.2 h1, Γ.obV_zero hk hd] with x a1 a2 h0
  unfold GC.theta
  refine Finset.sum_eq_zero fun c _ => ?_
  unfold GC.thetaC
  have h2 : ∀ᵐ p ∂Γ.obM, ‖(Γ.obF c).deriv Γ.obV (p, x) - Γ.logD c x • Γ.obV (p, x)‖ₑ ^ 2 = 0 := by
    filter_upwards [a1 c, a2 h0] with p b1 b2
    rw [b1 b2, b2]; simp
  rw [lintegral_congr_ae h2]; simp

lemma GC.lintegral_tau : ∫⁻ x, Γ.tau x = Γ.kinetic := by
  unfold GC.tau
  have hm : ∀ c, Measurable fun z : Γ.Ob × X d => ‖(Γ.obF c).deriv Γ.obV z‖ₑ ^ 2 := fun c =>
    (Flow.measurable_deriv _).eNorm.pow_const 2
  rw [lintegral_finsetSum _ fun c _ => (hm c).lintegral_prod_left', ← Γ.ob_kinetic]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← (Γ.reg_ob hk hd c).lintegral_deriv, lintegral_prod_symm' _ (hm c)]

/-- `𝒯(Γ) = ∫ |∇√ρ|² + ∫ Θ_Γ`. -/
theorem GC.kinetic_eq_weiz_add : Γ.kinetic = weiz Γ.sqrtD + ∫⁻ x, Γ.theta x := by
  have hm : ∀ c, Measurable fun x => ‖(trFlow d (coord c)).deriv Γ.sqrtD x‖ₑ ^ 2 := fun c =>
    (Flow.measurable_deriv _).eNorm.pow_const 2
  rw [← Γ.lintegral_tau hk hd, lintegral_congr_ae (Γ.tau_eq hk hd), lintegral_add_left Γ.measurable_theta,
    lintegral_finsetSum _ fun c _ => hm c, add_comm]
  congr 1
  unfold weiz
  exact Finset.sum_congr rfl fun c _ => (Γ.reg_sqrtD hk hd c).lintegral_deriv

/-- The **Hoffmann-Ostenhof inequality** `∫ |∇√ρ|² ≤ 𝒯(Γ)`. -/
theorem GC.weiz_le : weiz Γ.sqrtD ≤ Γ.kinetic := by
  rw [Γ.kinetic_eq_weiz_add hk hd]; exact le_self_add

/-- The current is controlled by the excess (`prop:exc_theta` (i)): `|j_Γ|² ≤ ρ Θ_Γ`. -/
theorem GC.current_le : ∀ᵐ x, ∑ c, ENNReal.ofReal (Γ.current c x ^ 2)
    ≤ ENNReal.ofReal (Γ.sqrtD x ^ 2) * Γ.theta x := by
  have hV : Measurable fun z => ‖Γ.obV z‖ₑ ^ 2 := Γ.measurable_obV.eNorm.pow_const 2
  filter_upwards [(Flow.lintegral_marg_sq Γ.obM Γ.measurable_obV (Γ.obV_sq hd)).1] with x hx
  unfold GC.theta
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  set l := Γ.logD c x
  set A : Γ.Ob → ℂ := fun p => Γ.obV (p, x) with hA
  set B : Γ.Ob → ℂ := fun p => (Γ.obF c).deriv Γ.obV (p, x) - l • Γ.obV (p, x) with hB
  have hAm : Measurable A := Γ.measurable_obV.comp measurable_prodMk_right
  have hBm : Measurable B := by
    have m1 : Measurable fun p => (Γ.obF c).deriv Γ.obV (p, x) :=
      (Flow.measurable_deriv _).comp measurable_prodMk_right
    exact m1.sub (hAm.const_smul l)
  have e1 : ∀ p, ((starRingEnd ℂ) (Γ.obV (p, x)) * (Γ.obF c).deriv Γ.obV (p, x)).im
      = ((starRingEnd ℂ) (A p) * B p).im := by
    intro p
    rw [hA, hB]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_im, Complex.sub_re,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h1 : ‖Γ.current c x‖ₑ ≤ ∫⁻ p, ‖A p‖ₑ * ‖B p‖ₑ ∂Γ.obM := by
    unfold GC.current
    simp only [e1]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun p => ?_)
    refine (show ‖((starRingEnd ℂ) (A p) * B p).im‖ₑ ≤ ‖(starRingEnd ℂ) (A p) * B p‖ₑ from ?_).trans
      (le_of_eq ?_)
    · rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm _)
    · rw [eNorm_mul, ← ofReal_norm ((starRingEnd ℂ) (A p)), Complex.norm_conj, ofReal_norm]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq Γ.obM (Real.HolderConjugate.two_two)
    hAm.eNorm.aemeasurable hBm.eNorm.aemeasurable
  have h3 : ‖Γ.current c x‖ₑ ^ 2 ≤ (∫⁻ p, ‖A p‖ₑ ^ 2 ∂Γ.obM) * ∫⁻ p, ‖B p‖ₑ ^ 2 ∂Γ.obM := by
    have h4 := h1.trans h2
    have h5 := pow_le_pow_left h4 2
    refine h5.trans (le_of_eq ?_)
    simp only [ENNReal.rpow_two, mul_pow]
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [← Flow.enorm_real_sq, ← Flow.enorm_real_sq, show ‖Γ.sqrtD x‖ₑ ^ 2 = ∫⁻ p, ‖A p‖ₑ ^ 2 ∂Γ.obM from
    Flow.enorm_marg_sq _ _ _ hx]
  exact h3

end fin

end GCOT
