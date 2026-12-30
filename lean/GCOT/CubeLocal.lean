import GCOT.CubeFourier
import GCOT.Bumps
import GCOT.FisherId
import GCOT.CompRed

/-!
# The Poincaré inequality on the cubes of the configuration space

`∫_Q |g - b|² ≤ (ℓ/π)² ∫_Q |∇g|²` for a cube `Q` with the side `ℓ` in the space `ℝ^{nd}` of the positions of `n` particles.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### Functions on `ℝ^D` -/

section vec

variable {D : ℕ}

/-- A cut-off which is equal to `1` on a ball. -/
lemma exists_cut (R : ℝ) : ∃ r : X D → ℝ, (∀ c, (trFlow D (coord c)).Reg r) ∧ (∀ x, 0 ≤ r x) ∧ (∀ x, ‖x‖ ≤ R → r x = 1) ∧
    ∀ c, ∀ᵐ x, ‖x‖ ≤ R → (trFlow D (coord c)).deriv r x = 0 := by
  set T : X D → ℝ := fun x => max (|R| + 2 - ‖x‖) 0 with hT
  have hTl : LipschitzWith 1 T := by
    have h1 : LipschitzWith 1 fun x : X D => |R| + 2 - ‖x‖ := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, show |R| + 2 - ‖x‖ - (|R| + 2 - ‖y‖) = ‖y‖ - ‖x‖ by ring, norm_sub_rev]
      exact abs_norm_sub_norm_le y x
    exact h1.max_const 0
  have hTc : HasCompactSupport T := HasCompactSupport.intro (isCompact_closedBall (0 : X D) (|R| + 2)) fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact max_eq_right (by linarith)
  have hT0 : ∀ x, 0 ≤ T x := fun x => le_max_right _ _
  have hF : LipschitzWith 1 fun t : ℝ => min t 1 := LipschitzWith.id.min_const 1
  have hr : ∀ c, (trFlow D (coord c)).Reg ((fun t : ℝ => min t 1) ∘ T) := fun c =>
    (reg_of_lip hTl hTc c).comp (S := univ) (by fun_prop) (fun _ => mem_univ _) (mem_univ _) (by simp) hF.lipschitzOnWith
  have hbig : ∀ x : X D, ‖x‖ ≤ R → 1 < T x := fun x hx => lt_of_lt_of_le (by have := le_abs_self R; linarith) (le_max_left _ _)
  refine ⟨_, hr, fun x => le_min (hT0 x) zero_le_one, fun x hx => min_eq_right (hbig x hx).le, fun c => ?_⟩
  filter_upwards [Flow.deriv_comp (S := univ) (reg_of_lip hTl hTc c) (fun _ => mem_univ _) (hr c)] with x h1 hx
  have h2 : HasFDerivAt (fun t : ℝ => min t 1) (0 : ℝ →L[ℝ] ℝ) (T x) := by
    refine (hasFDerivAt_const (1 : ℝ) (T x)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (hbig x hx)] with t ht using min_eq_right ht.le
  rw [h1 0 h2.hasFDerivWithinAt]; rfl

lemma cube_norm_le (a : X D) {ℓ : ℝ} : ∃ R, ∀ x ∈ cube a ℓ, ‖x‖ ≤ R := by
  have hK : IsCompact ((WithLp.toLp 2 : (Fin D → ℝ) → X D) '' (Set.pi univ fun c => Icc (a c) (a c + ℓ))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨R, fun x hx => hR x ⟨x.ofLp, fun c _ => ⟨(hx c).1.le, (hx c).2.le⟩, rfl⟩⟩

/-- **The Poincaré inequality on the cube** for functions in `H¹`. -/
theorem cube_poincare_reg (a : X D) {ℓ : ℝ} (hℓ : 0 < ℓ) {g : X D → ℝ} (hgm : Measurable g) (hg2 : ∫⁻ x, ‖g x‖ₑ ^ 2 ≠ ∞) (hg : ∀ c, (trFlow D (coord c)).Reg g) :
    ∃ b : ℝ, ENNReal.ofReal ((Real.pi / ℓ) ^ 2) * ∫⁻ x in cube a ℓ, ‖g x - b‖ₑ ^ 2 ≤ ∑ c, ∫⁻ x in cube a ℓ, ‖(trFlow D (coord c)).deriv g x‖ₑ ^ 2 := by
  set Q := cube a ℓ with hQ
  have hQm : MeasurableSet Q := measurableSet_cube a ℓ
  have hvolQ : volume Q ≠ ∞ := volume_cube_ne_top a hℓ
  have : IsFiniteMeasure ((volume : Measure (X D)).restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hvolQ.lt_top⟩
  obtain ⟨R, hR⟩ := cube_norm_le a (ℓ := ℓ)
  obtain ⟨r, hr, hr0, hr1, hr2⟩ := exists_cut (D := D) R
  have Lg : MemLp g 2 (volume.restrict Q) := Flow.memLp_two hgm (ne_top_of_le_ne_top hg2 (setLIntegral_le_lintegral _ _))
  have hgi : Integrable g (volume.restrict Q) := Lg.integrable one_le_two
  set b : ℝ := (volume Q).toReal⁻¹ * ∫ x in Q, g x with hb
  refine ⟨b, ?_⟩
  have hcm := fun c => (hr c).deriv_const_mul (-b)
  set v : X D → ℝ := fun x => g x + -b * r x with hv
  have hvr : ∀ c, (trFlow D (coord c)).Reg v := fun c => (hg c).add (hcm c).1
  have hvd : ∀ c, ∀ᵐ x ∂(volume.restrict Q), (trFlow D (coord c)).deriv v x = (trFlow D (coord c)).deriv g x := fun c => by
    filter_upwards [ae_restrict_of_ae ((hg c).deriv_add (hcm c).1), ae_restrict_of_ae (hcm c).2, ae_restrict_of_ae (hr2 c), ae_restrict_mem hQm] with x h1 h2 h3 hx
    rw [h1, h2, h3 (hR x hx)]; simp
  have hvQ : ∀ x ∈ Q, v x = g x - b := fun x hx => by rw [hv]; simp only [hr1 x (hR x hx)]; ring
  have key := cube_poincare a hℓ (f := fun x => ((g x - b : ℝ) : ℂ)) (E := fun c x => (((trFlow D (coord c)).deriv g x : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp (hgm.sub_const b)) (fun c => Complex.measurable_ofReal.comp (Flow.measurable_deriv g)) (by
      simp_rw [enorm_ofReal']
      have h1 := Lg.sub (memLp_const b)
      have h2 := Flow.eLpNorm_two_sq h1.aestronglyMeasurable
      refine (ne_of_eq_of_ne h2.symm ?_)
      exact ENNReal.pow_ne_top h1.eLpNorm_ne_top) (fun c => by
      simp_rw [enorm_ofReal']
      refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
      rw [(hg c).lintegral_deriv]; exact (hg c).en) (by
      rw [integral_complex_ofReal, integral_sub hgi (integrable_const _), integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, hb]
      by_cases h0 : (volume Q).toReal = 0
      · have h1 : volume Q = 0 := ((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right hvolQ
        rw [Measure.restrict_eq_zero.2 h1]; simp
      · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul, sub_self]; simp) (fun k c => by
      have h1 := cube_ibp (κ := kapT ℓ k) (a := a) (δ := 1 / 2) hℓ c (by
        unfold kapT; rw [div_mul_cancel₀ _ hℓ.ne', mul_comm]; exact Real.sin_int_mul_pi _) (deriv_ofReal (hvr c)).1 (hr c) hr0 (by norm_num)
        (by filter_upwards [ae_restrict_mem hQm] with x hx; rw [hr1 x (hR x hx)]; norm_num)
      refine Eq.trans ?_ (h1.trans ?_)
      · refine integral_congr_ae ?_
        filter_upwards [hvd c, ae_restrict_of_ae (deriv_ofReal (hvr c)).2, ae_restrict_of_ae (hr2 c), ae_restrict_mem hQm] with x g1 g2 g3 hx
        rw [g2, g1, g3 (hR x hx), hr1 x (hR x hx)]; simp
      · congr 1
        refine setIntegral_congr_fun hQm fun x hx => ?_
        simp only [hvQ x hx, hr1 x (hR x hx)]; simp)
  simp_rw [enorm_ofReal'] at key
  exact key

end vec

/-! ### The space of configurations -/

section conf

variable {n d : ℕ}

/-- The positions of `n` particles as a vector of `ℝ^{nd}`. -/
def unflat (x : Fin n → Fin d → ℝ) : Fin (n * d) → ℝ := fun k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- The inverse map. -/
def reflat (y : Fin (n * d) → ℝ) : Fin n → Fin d → ℝ := fun i c => y (finProdFinEquiv (i, c))

lemma unflat_mp : MeasurePreserving (unflat (n := n) (d := d)) volume volume := by
  have hm : Measurable (unflat (n := n) (d := d)) := by unfold unflat; fun_prop
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : unflat (n := n) (d := d) ⁻¹' univ.pi s = univ.pi fun i => univ.pi fun c => s (finProdFinEquiv (i, c)) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, unflat]
    constructor
    · intro h i c; simpa using h (finProdFinEquiv (i, c))
    · intro h k
      have h1 := h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      rw [Prod.mk.eta, Equiv.apply_symm_apply] at h1; exact h1
  rw [e, volume_pi_pi]
  simp_rw [volume_pi_pi]
  rw [← Fintype.prod_prod_type' (f := fun i c => volume (s (finProdFinEquiv (i, c))))]
  exact Fintype.prod_equiv finProdFinEquiv _ _ fun p => rfl

/-- The two maps as an equivalence. -/
def flatE : (Fin n → Fin d → ℝ) ≃ᵐ (Fin (n * d) → ℝ) where
  toFun := unflat
  invFun := reflat
  left_inv x := by ext i c; simp [unflat, reflat]
  right_inv y := by
    ext k
    show y (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)) = y k
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  measurable_toFun := unflat_mp.measurable
  measurable_invFun := by show Measurable reflat; unfold reflat; fun_prop

/-- The configuration of `n` particles without spin given by a vector of `ℝ^{nd}`. -/
def cfg (y : X (n * d)) : Fin n → Pt d 1 := withSpin 0 fun i => WithLp.toLp 2 (reflat y.ofLp i)

lemma cfg_mp : MeasurePreserving (cfg (n := n) (d := d)) volume (confMeas d 1 (Fin n)) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (n * d))
  have h2 : MeasurePreserving (reflat (n := n) (d := d)) volume volume := MeasurePreserving.symm flatE unflat_mp
  have h3 : MeasurePreserving (fun (x : Fin n → Fin d → ℝ) i => (WithLp.toLp 2 (x i) : X d)) volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume) fun _ => PiLp.volume_preserving_toLp (Fin d)
  have h4 := measurePreserving_spin (d := d) (n := n) (q := 1) 0
  have e : {z : Fin n → Pt d 1 | (fun i => (z i).2) = 0} = univ := eq_univ_of_forall fun z => Subsingleton.elim _ _
  rw [e, Measure.restrict_univ] at h4
  exact h4.comp (h3.comp (h2.comp h1))

lemma cfg_act (i : Fin n) (c : Fin d) (t : ℝ) (y : X (n * d)) :
    cfg ((trFlow (n * d) (coord (finProdFinEquiv (i, c)))).act t y) = (partFlow d 1 (Fin n) i (coord c)).act t (cfg y) := by
  show cfg (y + t • coord (finProdFinEquiv (i, c))) = moveOne i (t • coord c) (withSpin 0 _)
  rw [moveOne_withSpin]
  unfold cfg
  congr 1
  ext j c'
  simp only [reflat, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same]
    by_cases hc : c' = c
    · subst hc; simp [coord]
    · simp [coord, hc]
  · rw [Pi.single_eq_of_ne hj]
    have : finProdFinEquiv (j, c') ≠ finProdFinEquiv (i, c) := fun h => hj (congrArg Prod.fst (finProdFinEquiv.injective h))
    simp [coord, this]

/-- **The Poincaré inequality on a cube of configurations.** -/
theorem conf_poincare (a : X (n * d)) {ℓ : ℝ} (hℓ : 0 < ℓ) {g : (Fin n → Pt d 1) → ℝ} (hgm : Measurable g)
    (hg2 : ∫⁻ z, ‖g z‖ₑ ^ 2 ∂(confMeas d 1 (Fin n)) ≠ ∞) (hg : ConfReg g) :
    ∃ b : ℝ, ENNReal.ofReal ((Real.pi / ℓ) ^ 2) * ∫⁻ y in cube a ℓ, ‖g (cfg y) - b‖ₑ ^ 2 ≤ ∑ i, ∑ c, ∫⁻ y in cube a ℓ, ‖pd i c g (cfg y)‖ₑ ^ 2 := by
  have h1 := fun i c => (hg i c).comp_mp cfg_mp (fun t y => cfg_act i c t y)
  obtain ⟨b, hb⟩ := cube_poincare_reg a hℓ (g := g ∘ cfg) (hgm.comp cfg_mp.measurable) (by
    have := (cfg_mp (n := n) (d := d)).lintegral_comp (hgm.eNorm.pow_const 2)
    simp only [Function.comp_apply]
    rw [this]; exact hg2) (fun k => by
      obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective k
      exact (h1 i c).1)
  refine ⟨b, hb.trans (le_of_eq ?_)⟩
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_).symm
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (h1 p.1 p.2).2] with y hy
  rw [hy]

end conf

end GCOT
