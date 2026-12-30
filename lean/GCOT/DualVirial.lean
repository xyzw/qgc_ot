import GCOT.RemovalCost
import GCOT.FisherId
import GCOT.Hardy
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# From the weak force equation to separation of the energies

The analytic input in `IsMinimizer.dual_virial` is that two optimizers have
the same force distribution, as follows from `eq:dual_force` for a common
dual variable. We test against compactly supported dilations and pass to
the limit in both terms of that equation. The tagged one-body data define
the stress directly, without dividing by the density in the integral.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace GCOT.GC

variable {d q : ℕ} {s : Stat} {ħ : ℝ}

namespace Virial

/-- Smooth fields with uniformly bounded derivatives, eventually the identity
in a neighbourhood of each point. -/
lemma exists_cutoffs (d : ℕ) :
    ∃ (Y : ℕ → X d → X d) (L : ℝ≥0),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (Y n)) ∧ (∀ n, HasCompactSupport (Y n)) ∧
      (∀ n, LipschitzWith L (Y n)) ∧ ∀ x, ∀ᶠ n in atTop, Y n =ᶠ[𝓝 x] id := by
  let β : ContDiffBump (0 : X d) := ⟨1, 2, one_pos, one_lt_two⟩
  let Z : X d → X d := fun x => β x • x
  have hZ : ContDiff ℝ (⊤ : ℕ∞) Z := β.contDiff.smul contDiff_id
  have hc : HasCompactSupport Z := β.hasCompactSupport.smul_right (f' := id)
  obtain ⟨L, hL⟩ := hZ.lipschitzWith_of_hasCompactSupport hc (by simp)
  let R (n : ℕ) : ℝ := n + 1
  have hR (n : ℕ) : 0 < R n := by unfold R; positivity
  let Y (n : ℕ) (x : X d) := R n • Z ((R n)⁻¹ • x)
  refine ⟨Y, L, fun n => ?_, fun n => ?_, fun n => ?_, fun x => ?_⟩
  · have hi : ContDiff ℝ (⊤ : ℕ∞) (fun x : X d => (R n)⁻¹ • x) := by fun_prop
    exact (contDiff_const (c := R n)).smul (hZ.comp hi)
  · exact (hc.comp_smul (inv_ne_zero (hR n).ne')).smul_left (f := fun _ => R n)
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    unfold Y
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hR n).le]
    refine (mul_le_mul_of_nonneg_left (hL.norm_sub_le _ _) (hR n).le).trans_eq ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hR n)).le]
    field_simp [(hR n).ne']
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖)] with n hn
    have hx : ‖x‖ < R n := by unfold R; exact lt_add_of_lt_of_nonneg hn zero_le_one
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hx] with y hy
    have hb : (R n)⁻¹ • y ∈ Metric.closedBall (0 : X d) β.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hR n)).le]
      change (R n)⁻¹ * ‖y‖ ≤ 1
      rw [inv_mul_le_iff₀ (hR n), mul_one]
      exact le_of_lt hy
    simp [Y, Z, β.one_of_mem_closedBall hb, smul_inv_smul₀ (hR n).ne']

/-- The negative symmetrized Coulomb derivative before the factor 1/2. -/
def pairTerm (Y : X d → X d) (p : X d × X d) : ℝ :=
  inner ℝ (Y p.1 - Y p.2) (p.1 - p.2) / ‖p.1 - p.2‖ ^ 3

lemma pairTerm_id (p : X d × X d) : pairTerm id p = (coul (p.1 - p.2)).toReal := by
  simp only [pairTerm, id_eq, real_inner_self_eq_norm_sq, coul, ENNReal.toReal_inv,
    toReal_eNorm]
  by_cases h : ‖p.1 - p.2‖ = 0
  · simp [h]
  field_simp

lemma pairTerm_bound {L : ℝ≥0} {Y : X d → X d} (h : LipschitzWith L Y) (p : X d × X d) :
    ‖pairTerm Y p‖ ≤ L * (coul (p.1 - p.2)).toReal := by
  rw [← pairTerm_id, pairTerm, pairTerm, id_eq, id_eq, real_inner_self_eq_norm_sq,
    norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ ‖p.1 - p.2‖ ^ 3), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.norm_sub_le _ _) (norm_nonneg _)

variable (Γ : GC d q s) {Y : ℕ → X d → X d} {L : ℝ≥0}

/-- Dominated convergence for the interaction part of the weak force. -/
lemma pair_limit (hc : Γ.cost coul ≠ ∞) (hL : ∀ n, LipschitzWith L (Y n))
    (he : ∀ x, ∀ᶠ n in atTop, Y n =ᶠ[𝓝 x] id) :
    Tendsto (fun n => ∫ p, pairTerm (Y n) p ∂Γ.pairS) atTop (𝓝 (2 * (Γ.cost coul).toReal)) := by
  have hm : Measurable fun p : X d × X d => coul (p.1 - p.2) :=
    measurable_coul.comp (measurable_fst.sub measurable_snd)
  have hf : ∫⁻ p, coul (p.1 - p.2) ∂Γ.pairS ≠ ∞ := by
    rw [← Γ.two_mul_cost_eq_pairS measurable_coul coul_neg]; finiteness
  have ih := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf
  have iv : (∫ p, (coul (p.1 - p.2)).toReal ∂Γ.pairS) = 2 * (Γ.cost coul).toReal := by
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm hf),
      ← Γ.two_mul_cost_eq_pairS measurable_coul coul_neg, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  rw [← iv]
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (ih.const_mul (L : ℝ))
    (fun n => Eventually.of_forall (pairTerm_bound (hL n))) (Eventually.of_forall fun p => ?_)
  · have h := (hL n).continuous.measurable
    unfold pairTerm
    exact ((((h.comp measurable_fst).sub (h.comp measurable_snd)).inner
      (measurable_fst.sub measurable_snd)).div
      ((measurable_fst.sub measurable_snd).norm.pow_const 3)).aestronglyMeasurable
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [he p.1, he p.2] with n h1 h2
    rw [← pairTerm_id, pairTerm, pairTerm, h1.eq_of_nhds, h2.eq_of_nhds]

/-- The inverse distance derivative for an affine deformation, including
a diagonal pair (for which both the difference and the velocity vanish).
The constant is uniform in the two positions. -/
lemma inverse_distance_deriv {x v : X d} {t : ℝ}
    (hv : ‖v‖ ≤ L * ‖x‖) (ht : ‖t‖ * L < 1 / 2) :
    let a := -(inner ℝ v (x + t • v) / ‖x + t • v‖ ^ 3)
    HasDerivAt (fun s : ℝ => ‖x + s • v‖⁻¹) a t ∧
      ‖a‖ ≤ (4 * L) * ‖x‖⁻¹ := by
  dsimp only
  by_cases hx : x = 0
  · have hz : v = 0 := norm_le_zero_iff.mp (by simpa [hx] using hv)
    simp [hx, hz, hasDerivAt_const]
  have h0 := norm_pos_iff.mpr hx
  have hb : ‖x‖ < 2 * ‖x + t • v‖ := by
    have h₁ := norm_sub_le (x + t • v) (t • v)
    rw [add_sub_cancel_right, norm_smul] at h₁
    have h₂ := (mul_le_mul_of_nonneg_left hv (norm_nonneg t)).trans_lt
      (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right ht h0)
    linarith
  have hp : 0 < ‖x + t • v‖ := by linarith
  constructor
  · have ha : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have hd := ha.norm_sq.sqrt (pow_ne_zero 2 hp.ne')
    simp only [Real.sqrt_sq (norm_nonneg _)] at hd
    have hi := hd.inv hp.ne'
    rw [real_inner_comm] at hi
    convert hi using 1
    field_simp
  · rw [norm_neg, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x + t • v‖ ^ 3)]
    refine (div_le_div_of_nonneg_right (norm_inner_le_norm _ _) (by positivity)).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv hp.le) (by positivity)).trans ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hb.le 2) (NNReal.coe_nonneg L)]

/-- Differentiating the transported Coulomb term of `prop:dual_force`.
The only integrability requirement on the pair law is finite Coulomb cost. -/
theorem coulomb_variation (hc : Γ.cost coul ≠ ∞) {Y : X d → X d}
    (hL : LipschitzWith L Y) :
    HasDerivAt (fun t : ℝ => ∫ p, ‖p.1 - p.2 + t • (Y p.1 - Y p.2)‖⁻¹ ∂Γ.pairS)
      (-(∫ p, pairTerm Y p ∂Γ.pairS)) 0 := by
  let v (p : X d × X d) := Y p.1 - Y p.2
  let z (t : ℝ) (p : X d × X d) := p.1 - p.2 + t • v p
  let F (t : ℝ) (p : X d × X d) := ‖z t p‖⁻¹
  let D (t : ℝ) (p : X d × X d) := -(inner ℝ (v p) (z t p) / ‖z t p‖ ^ 3)
  have hm : Measurable fun p : X d × X d => coul (p.1 - p.2) :=
    measurable_coul.comp (measurable_fst.sub measurable_snd)
  have hf : ∫⁻ p, coul (p.1 - p.2) ∂Γ.pairS ≠ ∞ := by
    rw [← Γ.two_mul_cost_eq_pairS measurable_coul coul_neg]; finiteness
  have hi : Integrable (fun p => ‖p.1 - p.2‖⁻¹) Γ.pairS := by
    simpa only [coul, ENNReal.toReal_inv, toReal_eNorm] using
      integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf
  have hv : Measurable v :=
    (hL.continuous.measurable.comp measurable_fst).sub (hL.continuous.measurable.comp measurable_snd)
  have hz (t : ℝ) : Measurable (z t) :=
    (measurable_fst.sub measurable_snd).add ((measurable_const (a := t)).smul hv)
  have hs : {t : ℝ | ‖t‖ * L < 1 / 2} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt (continuous_norm.mul continuous_const) continuous_const).mem_nhds (by simp)
  have hvar := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hs
    (Eventually.of_forall fun t => (hz t).norm.inv.aestronglyMeasurable)
    (by simpa only [F, z, zero_smul, add_zero] using hi)
    (((hv.inner (hz 0)).div ((hz 0).norm.pow_const 3)).neg.aestronglyMeasurable)
    (Eventually.of_forall fun p _ ht => (inverse_distance_deriv (hL.norm_sub_le p.1 p.2) ht).2)
    (hi.const_mul (4 * (L : ℝ)))
    (Eventually.of_forall fun p _ ht => (inverse_distance_deriv (hL.norm_sub_le p.1 p.2) ht).1)
  simpa only [F, D, z, v, pairTerm, zero_smul, add_zero, integral_neg] using hvar.2

/-- The relative derivative of the tagged one-body data. -/
def rel (i : Fin d) (z : Γ.Ob × X d) : ℂ :=
  (Γ.obF i).deriv Γ.obV z - Γ.logD i z.2 • Γ.obV z

lemma measurable_rel (i : Fin d) : Measurable (rel Γ i) := by
  have hm : Measurable (Γ.logD i) :=
    (Flow.measurable_deriv (τ := trFlow d (coord i)) Γ.sqrtD).div Γ.measurable_sqrtD
  exact (Flow.measurable_deriv Γ.obV).sub ((hm.comp measurable_snd).smul Γ.measurable_obV)

lemma lintegral_rel (i : Fin d) :
    ∫⁻ z, ‖rel Γ i z‖ₑ ^ 2 ∂Γ.obM.prod volume = ∫⁻ x, Γ.thetaC i x := by
  rw [lintegral_prod_symm' _ ((measurable_rel Γ i).eNorm.pow_const 2)]
  rfl

lemma thetaC_fin (hθ : (∫⁻ x, Γ.theta x) ≠ ∞) (i : Fin d) :
    (∫⁻ x, Γ.thetaC i x) ≠ ∞ :=
  ne_top_of_le_ne_top hθ (lintegral_mono fun x =>
    Finset.single_le_sum (f := fun j => Γ.thetaC j x) (fun _ _ => zero_le) (Finset.mem_univ i))

lemma integrable_rel_sq (hθ : (∫⁻ x, Γ.theta x) ≠ ∞) (i : Fin d) :
    Integrable (fun z => ‖rel Γ i z‖ ^ 2) (Γ.obM.prod volume) := by
  have hm := (measurable_rel Γ i).eNorm.pow_const 2
  have hf := integrable_toReal_of_lintegral_ne_top (μ := Γ.obM.prod volume) hm.aemeasurable
    (by rw [lintegral_rel]; exact thetaC_fin Γ hθ i)
  simpa only [ENNReal.toReal_pow, toReal_eNorm] using hf

/-- The (i,j) term in the pairing of the stress tensor with the Jacobian. -/
def stressTerm (Y : X d → X d) (i j : Fin d) (z : Γ.Ob × X d) : ℝ :=
  inner ℝ (fderiv ℝ Y z.2 (coord i)) (coord j) * inner ℝ (rel Γ i z) (rel Γ j z)

/-- The weak stress term is the integral of the real Gram matrix of relative
derivatives contracted with the Jacobian of the test field. -/
def stress (Y : X d → X d) : ℝ :=
  ∑ i, ∑ j, ∫ z, stressTerm Γ Y i j z ∂Γ.obM.prod volume

lemma stressTerm_bound {Y : X d → X d} (h : LipschitzWith L Y) (i j : Fin d) (z : Γ.Ob × X d) :
    ‖stressTerm Γ Y i j z‖ ≤ (L : ℝ) * (‖rel Γ i z‖ ^ 2 + ‖rel Γ j z‖ ^ 2) := by
  rw [stressTerm, norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (NNReal.coe_nonneg _)
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_coord, mul_one]
    refine ((fderiv ℝ Y z.2).le_opNorm _).trans ?_
    rw [norm_coord, mul_one]
    exact norm_fderiv_le_of_lipschitz ℝ h
  · refine (norm_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖rel Γ i z‖ - ‖rel Γ j z‖)]

lemma stress_id (hθ : (∫⁻ x, Γ.theta x) ≠ ∞) :
    stress Γ id = (∫⁻ x, Γ.theta x).toReal := by
  unfold stress theta
  rw [lintegral_finsetSum _ (fun i _ => Γ.measurable_thetaC i),
    ENNReal.toReal_sum (fun i _ => thetaC_fin Γ hθ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · have hm := (measurable_rel Γ i).eNorm.pow_const 2
    have hf : (∫⁻ z, ‖rel Γ i z‖ₑ ^ 2 ∂Γ.obM.prod volume) ≠ ∞ := by
      rw [lintegral_rel]; exact thetaC_fin Γ hθ i
    rw [← lintegral_rel, ← integral_toReal hm.aemeasurable (ae_lt_top hm hf)]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    simp [stressTerm, fderiv_id]
  · intro j _ hji
    simp [stressTerm, fderiv_id, inner_coord, coord, hji]
  · simp

/-- Dominated convergence for the relative kinetic part of the weak force. -/
lemma stress_limit (hθ : (∫⁻ x, Γ.theta x) ≠ ∞)
    (hy : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (Y n)) (hL : ∀ n, LipschitzWith L (Y n))
    (he : ∀ x, ∀ᶠ n in atTop, Y n =ᶠ[𝓝 x] id) :
    Tendsto (fun n => stress Γ (Y n)) atTop (𝓝 (∫⁻ x, Γ.theta x).toReal) := by
  rw [← stress_id Γ hθ]
  unfold stress
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have ih := ((integrable_rel_sq Γ hθ i).add (integrable_rel_sq Γ hθ j)).const_mul (L : ℝ)
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) ih
    (fun n => Eventually.of_forall (stressTerm_bound Γ (hL n) i j))
    (Eventually.of_forall fun z => ?_)
  · have hm : Continuous fun x => inner ℝ (fderiv ℝ (Y n) x (coord i)) (coord j) :=
      (((hy n).continuous_fderiv (by simp)).clm_apply continuous_const).inner continuous_const
    exact ((hm.measurable.comp measurable_snd).mul
      ((measurable_rel Γ i).inner (measurable_rel Γ j))).aestronglyMeasurable
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [he z.2] with n hn
    rw [stressTerm, stressTerm, hn.fderiv_eq]

end Virial

open Virial

/-- Negative of the weak action of the right side of `eq:dual_force` on a
test field. The factor 1/2 compensates for the ordered pair measure. -/
def weakForce (Γ : GC d q s) (ħ : ℝ) (Y : X d → X d) : ℝ :=
  2 * ħ ^ 2 * stress Γ Y + (∫ p, pairTerm Y p ∂Γ.pairS) / 2

/-- A sequence of smooth compactly supported tests independent of the state
recovers the excess virial from the force distribution. -/
theorem exists_virial_tests (d : ℕ) (ħ : ℝ) :
    ∃ Y : ℕ → X d → X d, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (Y n)) ∧
      (∀ n, HasCompactSupport (Y n)) ∧
      ∀ {q : ℕ} {s : Stat} (Γ : GC d q s), Γ.dens univ ≠ ∞ → Γ.kinetic ≠ ∞ →
        Γ.cost coul ≠ ∞ → Tendsto (fun n => Γ.weakForce ħ (Y n)) atTop
          (𝓝 (2 * ħ ^ 2 * (∫⁻ x, Γ.theta x).toReal + (Γ.cost coul).toReal)) := by
  obtain ⟨Y, L, hy, hs, hL, he⟩ := exists_cutoffs d
  refine ⟨Y, hy, hs, ?_⟩
  intro q s Γ hd hk hc
  have hθ : (∫⁻ x, Γ.theta x) ≠ ∞ := by
    rw [Γ.kinetic_eq_weiz_add hk hd] at hk
    exact (ENNReal.add_ne_top.mp hk).2
  have ht := (stress_limit Γ hθ hy hL he).const_mul (2 * ħ ^ 2)
  have hw := (pair_limit Γ hc hL he).div_const 2
  rw [show 2 * (Γ.cost coul).toReal / 2 = (Γ.cost coul).toReal by ring] at hw
  exact ht.add hw

/-- Separation of energies (`cor:dual_virial`) assuming the weak force
identity for the two minimizers. It suffices to know that the left sides
of `eq:dual_force` agree, without any growth control on the dual variable
at infinity. -/
theorem IsMinimizer.dual_virial {Γ Λ : GC d q s} (h : Γ.IsMinimizer ħ coul)
    (h' : Λ.IsMinimizer ħ coul) (hħ : ħ ≠ 0) (hd : Γ.dens = Λ.dens)
    (hf : ∀ Y : X d → X d, ContDiff ℝ (⊤ : ℕ∞) Y → HasCompactSupport Y →
      Γ.weakForce ħ Y = Λ.weakForce ħ Y) :
    Γ.kinetic = Λ.kinetic ∧ Γ.cost coul = Λ.cost coul := by
  have hk := h.kinetic_ne_top hħ
  have hk' := h'.kinetic_ne_top hħ
  have hc : Γ.cost coul ≠ ∞ := (ENNReal.add_ne_top.mp h.energy_fin).2
  have hc' : Λ.cost coul ≠ ∞ := (ENNReal.add_ne_top.mp h'.energy_fin).2
  obtain ⟨Y, hy, hs, hlim⟩ := exists_virial_tests d ħ
  have hv := tendsto_nhds_unique (hlim Γ h.dens_fin hk hc)
    ((hlim Λ h'.dens_fin hk' hc').congr' (Eventually.of_forall fun n => (hf _ (hy n) (hs n)).symm))
  have he : Γ.energy ħ coul = Λ.energy ħ coul := by rw [h.energy_eq, h'.energy_eq, hd]
  have ht := congrArg ENNReal.toReal he
  rw [energy, energy, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk) hc,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk') hc',
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at ht
  have hw : weiz Γ.sqrtD = weiz Λ.sqrtD :=
    weiz_congr (sqrtDens_unique (Γ.sqrtDens hk h.dens_fin) (by
      rw [hd]; exact Λ.sqrtDens hk' h'.dens_fin))
  have aux (Δ : GC d q s) (h1 : Δ.dens univ ≠ ∞) (h2 : Δ.kinetic ≠ ∞) :
      Δ.kinetic.toReal = (weiz Δ.sqrtD).toReal + (∫⁻ x, Δ.theta x).toReal := by
    have heq := Δ.kinetic_eq_weiz_add h2 h1
    rw [heq] at h2 ⊢
    exact ENNReal.toReal_add (ENNReal.add_ne_top.mp h2).1 (ENNReal.add_ne_top.mp h2).2
  have hv' : 2 * ħ ^ 2 * Γ.kinetic.toReal + (Γ.cost coul).toReal =
      2 * ħ ^ 2 * Λ.kinetic.toReal + (Λ.cost coul).toReal := by
    rw [aux Γ h.dens_fin hk, aux Λ h'.dens_fin hk', hw]
    linarith only [hv]
  have ht' : Γ.kinetic.toReal = Λ.kinetic.toReal := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hħ)
    linarith only [ht, hv']
  have he' : (Γ.cost coul).toReal = (Λ.cost coul).toReal := by
    rw [ht'] at ht
    exact add_left_cancel ht
  constructor
  · rw [← ENNReal.ofReal_toReal hk, ← ENNReal.ofReal_toReal hk', ht']
  · rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_toReal hc', he']

end GCOT.GC
