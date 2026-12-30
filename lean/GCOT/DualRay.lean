import GCOT.FinFermi
import GCOT.RemovalExpansion

/-!
# Mass variations for quantum Kantorovich potentials

The finite-ray assumption `eq:dual_ray` in the companion note
`_spinoffs/quantum_kantorovich.tex` holds along the entire positive ray
if the direct energy is finite. This includes the Coulomb cost. A supporting
line for the functional restricted to this ray controls the interaction
energy of every minimizer at the given density. The final part identifies
ground states in an external potential with ordinary supporting inequalities
for the universal functional.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)}
  {f : X d → ℝ}

lemma SqrtDens.scale (hf : SqrtDens f ρ) {a : ℝ} (ha : 0 ≤ a) :
    SqrtDens (fun x => Real.sqrt a * f x) (ENNReal.ofReal a • ρ) := by
  refine ⟨fun x => mul_nonneg (Real.sqrt_nonneg _) (hf.nonneg x), fun i => ?_,
    ?_, hf.meas.const_mul _, ?_⟩
  · exact (hf.reg i).smul_bl (G := fun _ => Real.sqrt a) measurable_const
      (L := 0) (M := |Real.sqrt a|) (fun _ => le_rfl) (by simp)
  · have hm : Measurable fun x => ENNReal.ofReal (f x ^ 2) := (hf.meas.pow_const 2).ennreal_ofReal
    rw [hf.dens, ← withDensity_smul _ hm]
    simp only [mul_pow, Real.sq_sqrt ha, ENNReal.ofReal_mul ha]
    rfl
  · simp_rw [eNorm_mul, mul_pow]
    rw [lintegral_const_mul _ (hf.meas.eNorm.pow_const 2)]
    exact ENNReal.mul_ne_top (by finiteness) hf.sq

lemma SqrtH1.scale [IsFiniteMeasure ρ] (h : SqrtH1 ρ) {a : ℝ} (ha : 0 ≤ a) :
    SqrtH1 (ENNReal.ofReal a • ρ) := by
  obtain ⟨_, hf⟩ := h.sqrtDens
  exact (hf.scale ha).sqrtH1

lemma dirD_smul (a b : ℝ≥0∞) (hb : b ≠ ∞) (μ ν : Measure (X d)) :
    dirD w (a • μ) (b • ν) = a * b * dirD w μ ν := by
  unfold dirD
  simp_rw [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ hb, mul_assoc]

namespace GC

/-- The finite-ray condition `eq:dual_ray`. -/
def FiniteRay (q : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞) (ρ : Measure (X d)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ universalF d q s ħ w (ENNReal.ofReal (1 + δ) • ρ) ≠ ∞

/-- The ray inequality with intercept e. When F(ρ) is finite this expresses
support at mass factor 1. Only finite competitor energies need to be tested. -/
def RaySupport (q : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞) (ρ : Measure (X d)) (e : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → universalF d q s ħ w (ENNReal.ofReal a • ρ) ≠ ∞ →
    e + a * ((universalF d q s ħ w ρ).toReal - e) ≤
      (universalF d q s ħ w (ENNReal.ofReal a • ρ)).toReal

/-- Finiteness for all mass factors if the direct energy is finite. -/
theorem universalF_scale_lt_top [NeZero d] [NeZero q] [IsFiniteMeasure ρ]
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (h : SqrtH1 ρ)
    (hD : dirD w ρ ρ ≠ ∞) {a : ℝ} (ha : 0 ≤ a) :
    universalF d q s ħ w (ENNReal.ofReal a • ρ) < ∞ := by
  have : IsFiniteMeasure (ENNReal.ofReal a • ρ) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ρ _))⟩
  apply universalF_lt_top_of_dirD ħ hw hwe (h.scale ha)
  rw [dirD_smul _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top (by finiteness) hD

theorem finiteRay_of_dirD [NeZero d] [NeZero q] [IsFiniteMeasure ρ]
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (h : SqrtH1 ρ)
    (hD : dirD w ρ ρ ≠ ∞) : FiniteRay q s ħ w ρ :=
  ⟨1, one_pos, (universalF_scale_lt_top hw hwe h hD (by norm_num : (0 : ℝ) ≤ 1 + 1)).ne⟩

theorem finiteRay_coul [NeZero q] [IsFiniteMeasure ρ] (hd : 2 ≤ d) (h : SqrtH1 ρ) :
    FiniteRay q s ħ coul ρ := by
  have : NeZero d := ⟨by omega⟩
  apply finiteRay_of_dirD measurable_coul coul_neg h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (coulSup_lt_top hd h).ne)
    (coulD_le ρ ρ)

variable {e δ : ℝ} {Γ : GC d q s}

/-- Uniform independent removal multiplies the kinetic energy by (1 − t)
and the interaction energy by (1 − t)². This gives the first-order term. -/
lemma removalFirst_one (Γ : GC d q s) (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) :
    Γ.removalFirst ħ w (fun _ => 1) = ħ^2 * Γ.kinetic.toReal + 2 * (Γ.cost w).toReal := by
  have hr := Γ.reg_sqrtD hk hd
  have hwz : (weiz Γ.sqrtD).toReal =
      ∑ i, ∫ x, ((trFlow d (coord i)).deriv Γ.sqrtD x) ^ 2 := by
    rw [weiz, ENNReal.toReal_sum (fun i _ => (hr i).en)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (hr i).lintegral_deriv, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      ((Flow.measurable_deriv _).pow_const 2).aestronglyMeasurable]
    simp only [Flow.enorm_real_sq]
  have he := Γ.kinetic_eq_weiz_add hk hd
  obtain ⟨hW,hΘ⟩ := ENNReal.add_ne_top.mp (he ▸ hk : weiz Γ.sqrtD + (∫⁻ x, Γ.theta x) ≠ ∞)
  have hz (v : X d) : (0 : X d →L[ℝ] ℝ) v = 0 := rfl
  simp only [removalFirst, ENNReal.ofReal_one, one_mul, fderiv_const_apply,
    hz, zero_mul, add_zero, ← sq]
  rw [← Γ.two_mul_cost_eq_pairS hw hwe, ENNReal.toReal_mul, ENNReal.toReal_ofNat, he,
    ENNReal.toReal_add hW hΘ, hwz, add_comm (∫⁻ x, Γ.theta x).toReal]

/-- A supporting line bounds all finite left secant slopes at 1. -/
theorem RaySupport.removalRate_one_le (hs : RaySupport q s ħ w ρ e) :
    removalRate q s ħ w ρ (fun _ => 1) ≤ (((universalF d q s ħ w ρ).toReal - e : ℝ) : EReal) := by
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun h1 => iSup_le fun hf => ?_
  have h1' : t ≤ 1 := by simpa using h1 0
  rw [EReal.coe_le_coe_iff, removalQuot, div_le_iff₀ ht]
  have hd : removedDens ρ (fun _ => 1) t = ENNReal.ofReal (1-t) • ρ := by
    simp only [removedDens, mul_one, withDensity_const]
  rw [hd] at hf ⊢
  linarith [hs (1-t) (sub_nonneg.mpr h1') hf]

/-- The lower bound in `cor:dual_bound` holds for every optimizer. -/
theorem RaySupport.cost_le (hs : RaySupport q s ħ w Γ.dens e) (h : Γ.IsMinimizer ħ w)
    (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) :
    (Γ.cost w).toReal ≤ -e := by
  have hrem := (h.exc_removal hħ hw hwe (BL.const 1) (fun _ => zero_le_one)).1
  have hp := EReal.coe_le_coe_iff.mp (hrem.trans hs.removalRate_one_le)
  have hk := h.kinetic_ne_top hħ
  obtain ⟨ht,hc⟩ := ENNReal.add_ne_top.mp h.energy_fin
  rw [Γ.removalFirst_one hk h.dens_fin hw hwe, ← h.energy_eq, energy,
    ENNReal.toReal_add ht hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hp
  linarith

/-- The upper bound in `cor:dual_bound` for every admissible δ. -/
theorem RaySupport.neg_le_secant (hs : RaySupport q s ħ w ρ e) (hδ : 0 < δ)
    (hF : universalF d q s ħ w (ENNReal.ofReal (1 + δ) • ρ) ≠ ∞) :
    -e ≤ ((universalF d q s ħ w (ENNReal.ofReal (1 + δ) • ρ)).toReal -
      (1 + δ) * (universalF d q s ħ w ρ).toReal) / δ := by
  rw [le_div_iff₀ hδ]
  linarith [hs (1 + δ) (by positivity) hF]

/-- The two-sided estimate on the common constant of `eq:dual_upper`. -/
theorem RaySupport.dual_bound (hs : RaySupport q s ħ w Γ.dens e) (h : Γ.IsMinimizer ħ w)
    (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hδ : 0 < δ)
    (hF : universalF d q s ħ w (ENNReal.ofReal (1 + δ) • Γ.dens) ≠ ∞) :
    (Γ.cost w).toReal ≤ -e ∧
    -e ≤ ((universalF d q s ħ w (ENNReal.ofReal (1 + δ) • Γ.dens)).toReal -
      (1 + δ) * (universalF d q s ħ w Γ.dens).toReal) / δ :=
  ⟨hs.cost_le h hħ hw hwe, hs.neg_le_secant hδ hF⟩

/-- The vacuum fixes the sign of the intercept, without using attainment at ρ. -/
theorem RaySupport.nonpos (hs : RaySupport q s ħ w ρ e) : e ≤ 0 := by
  obtain ⟨A,ha,hd,hk,hc⟩ := exists_vacuum d q s
  have h0 : universalF d q s ħ w 0 = 0 := by
    apply le_antisymm _ zero_le
    exact iInf_le_of_le A (iInf_le_of_le ha (iInf_le_of_le hd (by simp [energy, hk, hc])))
  simpa [h0] using hs 0 le_rfl (by simp [h0])

section Ordinary

variable {v : X d → ℝ}

/-- The grand-canonical variational inequality passes to the infimum
at each admissible competitor density, without requiring its attainment. -/
lemma IsPotMin.le_universalF (h : Γ.IsPotMin ħ w v) (hħ : ħ ≠ 0)
    (hd : ρ univ ≠ ∞) (hv : ∫⁻ x, ‖v x‖ₑ ∂ρ ≠ ∞) :
    Γ.energy ħ w + (∫⁻ x, posV v x ∂Γ.dens) + (∫⁻ x, negV v x ∂ρ) ≤
      universalF d q s ħ w ρ + (∫⁻ x, posV v x ∂ρ) + (∫⁻ x, negV v x ∂Γ.dens) := by
  unfold universalF
  simp only [ENNReal.iInf_add]
  refine le_iInf fun A => le_iInf fun ha => le_iInf fun hρ => ?_
  by_cases hk : A.kinetic = ∞
  · have h0 : ENNReal.ofReal (ħ^2) ≠ 0 := by simpa using hħ
    simp [energy, hk, ENNReal.mul_top h0]
  subst ρ
  exact h.min A ha hd hk hv

/-- A grand-canonical ground state minimizes the constrained functional
at its own density. -/
theorem IsPotMin.isMinimizer (h : Γ.IsPotMin ħ w v) (hħ : ħ ≠ 0) : Γ.IsMinimizer ħ w := by
  refine ⟨h.tot_eq, h.dens_fin, h.energy_fin, fun A ha hd => ?_⟩
  have he := h.le_universalF hħ h.dens_fin h.pot_fin
  have hF := ENNReal.le_of_add_le_add_right h.posV_fin
    (ENNReal.le_of_add_le_add_right h.negV_fin he)
  exact hF.trans (iInf_le_of_le A (iInf_le_of_le ha (iInf_le_of_le hd le_rfl)))

private lemma potential_parts_fin (hi : Integrable v ρ) :
    (∫⁻ x, posV v x ∂ρ) ≠ ∞ ∧ (∫⁻ x, negV v x ∂ρ) ≠ ∞ := by
  have hρ : ∫⁻ x, ‖v x‖ₑ ∂ρ ≠ ∞ := hi.2.ne
  constructor
  · refine ne_top_of_le_ne_top hρ (lintegral_mono fun x => ?_)
    rw [posV, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · refine ne_top_of_le_ne_top hρ (lintegral_mono fun x => ?_)
    rw [negV, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)

private lemma potential_le_iff {E F : ℝ≥0∞} {μ ν : Measure (X d)}
    (hE : E ≠ ∞) (hF : F ≠ ∞) (hμ : Integrable v μ) (hν : Integrable v ν) :
    E + (∫⁻ x, posV v x ∂μ) + (∫⁻ x, negV v x ∂ν) ≤
      F + (∫⁻ x, posV v x ∂ν) + (∫⁻ x, negV v x ∂μ) ↔
      E.toReal + ∫ x, v x ∂μ ≤ F.toReal + ∫ x, v x ∂ν := by
  obtain ⟨hμp,hμn⟩ := potential_parts_fin hμ
  obtain ⟨hνp,hνn⟩ := potential_parts_fin hν
  have he := ENNReal.add_ne_top.mpr ⟨hE,hμp⟩
  have hf := ENNReal.add_ne_top.mpr ⟨hF,hνp⟩
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨he,hνn⟩)
      (ENNReal.add_ne_top.mpr ⟨hf,hμn⟩),
    ENNReal.toReal_add he hνn, ENNReal.toReal_add hf hμn,
    ENNReal.toReal_add hE hμp, ENNReal.toReal_add hF hνp,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hμ,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hν]
  unfold posV negV
  constructor <;> intro h <;> linarith

/-- Equation `eq:dual_ordinary` for the universal functional at any finite
competitor density with finite energy and integrable potential. -/
theorem IsPotMin.support (h : Γ.IsPotMin ħ w v) (hħ : ħ ≠ 0) (hv : Measurable v)
    (hd : ρ univ ≠ ∞) (hi : Integrable v ρ) (hf : universalF d q s ħ w ρ ≠ ∞) :
    (universalF d q s ħ w Γ.dens).toReal + ∫ x, v x ∂Γ.dens ≤
      (universalF d q s ħ w ρ).toReal + ∫ x, v x ∂ρ := by
  have hΓ : Integrable v Γ.dens :=
    ⟨hv.aestronglyMeasurable, lt_top_iff_ne_top.mpr h.pot_fin⟩
  rw [← (h.isMinimizer hħ).energy_eq]
  exact (potential_le_iff h.energy_fin hf hΓ hi).mp (h.le_universalF hħ hd hi.2.ne)

/-- A representing potential is equivalent to an ordinary supporting
inequality on densities. The equivalence applies to every minimizer. -/
theorem IsMinimizer.isPotMin_iff (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hv : Measurable v) (hi : Integrable v Γ.dens) :
    Γ.IsPotMin ħ w v ↔
      ∀ μ : Measure (X d), μ univ ≠ ∞ → Integrable v μ → universalF d q s ħ w μ ≠ ∞ →
        (universalF d q s ħ w Γ.dens).toReal + ∫ x, v x ∂Γ.dens ≤
          (universalF d q s ħ w μ).toReal + ∫ x, v x ∂μ := by
  refine ⟨fun hg _ => hg.support hħ hv, fun hs => ?_⟩
  refine ⟨h.tot_eq, h.dens_fin, h.kinetic_ne_top hħ, hi.2.ne, fun A ha hd _ hA => ?_⟩
  by_cases hE : A.energy ħ w = ∞
  · simp [hE]
  have hF : universalF d q s ħ w A.dens ≤ A.energy ħ w :=
    iInf_le_of_le A (iInf_le_of_le ha (iInf_le_of_le rfl le_rfl))
  have hiA : Integrable v A.dens :=
    ⟨hv.aestronglyMeasurable, lt_top_iff_ne_top.mpr hA⟩
  rw [potential_le_iff h.energy_fin hE hi hiA, h.energy_eq]
  exact (hs _ hd hiA (ne_top_of_le_ne_top hE hF)).trans
    (add_le_add (ENNReal.toReal_mono hE hF) le_rfl)

/-- Every minimizer with this density is a ground state in the same potential. -/
theorem IsPotMin.same_density (h : Γ.IsPotMin ħ w v) (hħ : ħ ≠ 0) (hv : Measurable v)
    {A : GC d q s} (hA : A.IsMinimizer ħ w) (hd : A.dens = Γ.dens) : A.IsPotMin ħ w v := by
  have hi : Integrable v A.dens := hd.symm ▸
    (show Integrable v Γ.dens from ⟨hv.aestronglyMeasurable, lt_top_iff_ne_top.mpr h.pot_fin⟩)
  rw [hA.isPotMin_iff hħ hv hi, hd]
  exact fun _ => h.support hħ hv

/-- Restriction of the ordinary supporting functional to mass variations. -/
theorem IsPotMin.raySupport (h : Γ.IsPotMin ħ w v) (hħ : ħ ≠ 0) (hv : Measurable v) :
    RaySupport q s ħ w Γ.dens
      ((universalF d q s ħ w Γ.dens).toReal + ∫ x, v x ∂Γ.dens) := by
  intro a ha hf
  have hΓ : Integrable v Γ.dens :=
    ⟨hv.aestronglyMeasurable, lt_top_iff_ne_top.mpr h.pot_fin⟩
  have hd : (ENNReal.ofReal a • Γ.dens) univ ≠ ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.dens_fin
  have he := h.support hħ hv hd (hΓ.smul_measure ENNReal.ofReal_ne_top) hf
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal ha] at he
  linarith

end Ordinary
end GC
end GCOT
