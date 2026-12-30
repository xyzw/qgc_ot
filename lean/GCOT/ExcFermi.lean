import GCOT.ExcTransfer

/-!
# Removal and insertion of a particle, for both statistics (`lem:exc_transfer`)

We rewrite `exc_core` with the law `Γ.ilaw S K` of the inserted particle and of a system of `K` particles. For fermions we
localize the inserted particle in a region which contains no other particle, and integrate over the localization.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q K : ℕ} {s : Stat}

lemma Comp.lintegral_plaw {n : ℕ} (C : Comp d q s n) {H : (Fin n → X d) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x ∂C.plaw = C.ex fun z => H (pos z) := by
  unfold Comp.plaw
  rw [lintegral_map hH measurable_pos]
  exact Comp.lintegral_law _ (hH.comp measurable_pos)

/-- The law of the inserted particle, with density `ρ_S`, and of an independent system of `K` particles. -/
noncomputable def GC.ilaw (Γ : GC d q s) (S : Finset ℕ) (K : ℕ) : Measure (Fin 1 ⊕ Fin K → X d) :=
  (((Γ K).plaw.prod (Γ.res S).dens)).map fun p => atP p.2 p.1

section ilaw

variable (Γ : GC d q s) (S : Finset ℕ) (hd : Γ.dens univ ≠ ∞)
include hd

lemma GC.lintegral_ilaw {H : (Fin 1 ⊕ Fin K → X d) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x ∂(Γ.ilaw S K) = ∫⁻ x, ∫⁻ Y, H (atP x Y) ∂(Γ K).plaw ∂(Γ.res S).dens := by
  have : IsFiniteMeasure (Γ.res S).dens := ⟨(Γ.res_dens_ne_top S hd).lt_top⟩
  have hm : Measurable fun p : (Fin K → X d) × X d => H (atP p.2 p.1) := hH.comp measurable_atP
  unfold GC.ilaw
  rw [lintegral_map hH measurable_atP]
  exact lintegral_prod_symm' _ hm

lemma GC.lintegral_ilaw_sqrtD {H : (Fin 1 ⊕ Fin K → X d) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x ∂(Γ.ilaw S K) = ∫⁻ x, (∫⁻ Y, H (atP x Y) ∂(Γ K).plaw) * ‖(Γ.res S).sqrtD x‖ₑ ^ 2 := by
  have hm : Measurable fun x : X d => ∫⁻ Y, H (atP x Y) ∂(Γ K).plaw :=
    ((hH.comp measurable_atP).comp measurable_swap).lintegral_prod_right'
  rw [Γ.lintegral_ilaw S hd hH, (Γ.res S).dens_eq (Γ.res_dens_ne_top S hd), lintegral_withDensity_eq_lintegral_mul _
      (by have := (Γ.res S).measurable_sqrtD; fun_prop) hm]
  refine lintegral_congr fun x => ?_
  rw [Flow.enorm_real_sq, mul_comm]; rfl

lemma GC.isFinite_ilaw : IsFiniteMeasure (Γ.ilaw S K) := by
  have : IsFiniteMeasure (Γ.res S).dens := ⟨(Γ.res_dens_ne_top S hd).lt_top⟩
  unfold GC.ilaw; infer_instance

lemma GC.sqrtD_res_sq : ∫⁻ x, ‖(Γ.res S).sqrtD x‖ₑ ^ 2 ≠ ∞ := by
  rw [show ∫⁻ x, ‖(Γ.res S).sqrtD x‖ₑ ^ 2 = _ from
      (Flow.lintegral_marg_sq (Γ.res S).obM (Γ.res S).measurable_obV ((Γ.res S).obV_sq (Γ.res_dens_ne_top S hd))).2]
  exact (Γ.res S).obV_sq (Γ.res_dens_ne_top S hd)

lemma GC.ilaw_ac [NeZero q] : Γ.ilaw S K ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have hm : Measurable (A.indicator (1 : (Fin 1 ⊕ Fin K → X d) → ℝ≥0∞)) := measurable_one.indicator hA
  rw [← lintegral_indicator_one hA, Γ.lintegral_ilaw_sqrtD S hd hm,
    ← expect_insert (s := s) (Γ.res S).measurable_sqrtD (Γ.sqrtD_res_sq S hd) (0 : Fin q) (Γ K) hm]
  have hae : ∀ᵐ x : Fin 1 ⊕ Fin K → X d, x ∉ A := measure_eq_zero_iff_ae_notMem.1 h0
  unfold expect
  rw [← lintegral_zero]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos (q := q) _ hae] with z hz
  rw [Set.indicator_of_notMem hz, zero_mul]

end ilaw

/-- The **removal and insertion inequality** (`eq:exc_master`). The amplitude `α` vanishes when a particle of the system is
at a distance less than `ℓ(x)` from the inserted particle `x`. For bosons `b = 0` (and `ℓ` plays no role). -/
def GC.ExcBound (ħ : ℝ) (w : X d → ℝ≥0∞) (ℓ : X d → ℝ) (b : ℝ≥0∞) (Γ : GC d q s) : Prop :=
  ∀ (S : Finset ℕ) (K : ℕ) (α : (Fin 1 ⊕ Fin K → X d) → ℝ), BL α →
    (∀ (σ : Equiv.Perm (Fin K)) x, α (x ∘ Equiv.Perm.sumCongr 1 σ) = α x) →
    (∀ x k, dist (x (Sum.inl 0)) (x (Sum.inr k)) < ℓ (x (Sum.inl 0)) → α x = 0) →
    ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, (∫⁻ Y, ENNReal.ofReal (α (atP x Y) ^ 2) ∂(Γ K).plaw) * (Γ.res S).theta x)
        + ∑ n ∈ S, ∑ i, ∫⁻ x, (∫⁻ Y, ENNReal.ofReal (α (atP (x i) Y) ^ 2) ∂(Γ K).plaw) * selfP w i x ∂(Γ n).plaw
      ≤ ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, gradSqP α x
            + b * ENNReal.ofReal (α x ^ 2 / ℓ (x (Sum.inl 0)) ^ 2) ∂(Γ.ilaw S K))
        + ∫⁻ x, ENNReal.ofReal (α x ^ 2) * mutP w (x (Sum.inl 0)) (x ∘ Sum.inr) ∂(Γ.ilaw S K)

section

variable [NeZero q] {ħ : ℝ} {w : X d → ℝ≥0∞}

/-- `exc_core` in terms of the laws. -/
theorem GC.IsMinimizer.exc_core' (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {Γ : GC d q s} (h : Γ.IsMinimizer ħ w) (S : Finset ℕ) (K : ℕ) {α : (Fin 1 ⊕ Fin K → X d) → ℝ} (hα : BL α)
    (hF : ∀ (C₁ : Comp d q s 1), ∃ F, InsF C₁ (Γ K) α F) :
    ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, (∫⁻ Y, ENNReal.ofReal (α (atP x Y) ^ 2) ∂(Γ K).plaw) * (Γ.res S).theta x)
        + ∑ n ∈ S, ∑ i, ∫⁻ x, (∫⁻ Y, ENNReal.ofReal (α (atP (x i) Y) ^ 2) ∂(Γ K).plaw) * selfP w i x ∂(Γ n).plaw
      ≤ ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, gradSqP α x ∂(Γ.ilaw S K))
        + ∫⁻ x, ENNReal.ofReal (α x ^ 2) * mutP w (x (Sum.inl 0)) (x ∘ Sum.inr) ∂(Γ.ilaw S K) := by
  obtain ⟨⟨L, hL⟩, M, hM⟩ := hα
  obtain ⟨F, hF⟩ := hF (oneComp s (Γ.res S).measurable_sqrtD (Γ.sqrtD_res_sq S h.dens_fin) (0 : Fin q))
  have key := h.exc_core hħ hw hwe S K 0 (Γ.res S).measurable_sqrtD (Γ.sqrtD_res_sq S h.dens_fin) rfl hL hM hF
  have hαm := hL.continuous.measurable
  have m2 : Measurable fun x : Fin 1 ⊕ Fin K → X d =>
      ENNReal.ofReal (α x ^ 2) * mutP w (x (Sum.inl 0)) (x ∘ Sum.inr) :=
    ((hαm.pow_const 2).ennreal_ofReal).mul ((measurable_mutP (K := K) hw).comp
      (f := fun x : Fin 1 ⊕ Fin K → X d => (x (Sum.inl 0), x ∘ Sum.inr)) (by fun_prop))
  rw [Γ.lintegral_ilaw_sqrtD S h.dens_fin (measurable_gradSqP hL.continuous), Γ.lintegral_ilaw_sqrtD S h.dens_fin m2]
  refine le_trans (le_of_eq ?_) key
  simp_rw [← ampA'_sq (Γ K).plaw hL hM]
  congr 1
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
  have ham := (ampA'_lip (Γ K).plaw hL hM).continuous.measurable
  have m3 : Measurable fun x : Fin n → X d => ENNReal.ofReal (ampA' (Γ K).plaw α (x i) ^ 2) * selfP w i x :=
    (((ham.comp (measurable_pi_apply i)).pow_const 2).ennreal_ofReal).mul (measurable_selfP hw i)
  exact (Γ n).lintegral_plaw m3

/-- **Removal and insertion of a particle, for bosons**. -/
theorem excBound_boson (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .boson}
    (h : Γ.IsMinimizer ħ w) (ℓ : X d → ℝ) : Γ.ExcBound ħ w ℓ 0 := by
  intro S K α hα _ _
  simp only [zero_mul, add_zero]
  exact h.exc_core' hħ hw hwe S K hα fun C₁ => ⟨_, insF_boson C₁ (Γ K) hα.continuous.measurable⟩

/-- **Removal and insertion of a particle, for fermions**, for a given family of localization functions. -/
theorem LocFam.excBound (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .fermion}
    (h : Γ.IsMinimizer ħ w) {ℓ : X d → ℝ} {b : ℝ≥0∞} {Φ : X d → X d → ℝ} (hΦ : LocFam ℓ b Φ) : Γ.ExcBound ħ w ℓ b := by
  intro S K α hα hs hv
  have := Γ.isFinite_ilaw (K := K) S h.dens_fin
  set J := Γ.ilaw S K with hJ
  set P := (Γ K).plaw with hP
  set v : X d → (Fin 1 ⊕ Fin K → X d) → ℝ := fun z x => Φ (x (Sum.inl 0)) z * α x with hv'
  have hev : LipschitzWith 1 fun x : Fin 1 ⊕ Fin K → X d => x (Sum.inl 0) := LipschitzWith.eval _
  have hvb : ∀ z, BL (v z) := fun z => ((hΦ.bl_left z).comp hev).mul hα
  have key : ∀ z, _ := fun z => h.exc_core' hħ hw hwe S K (hvb z) fun C₁ => ⟨_, insF_fermion C₁ (Γ K)
    (hvb z).continuous.measurable (fun σ x => by
      simp only [hv']
      rw [hs σ x]; rfl)
    (U := fun y => Φ y z ≠ 0)
    (fun x hx => ⟨left_ne_zero_of_mul hx, fun k hk =>
      right_ne_zero_of_mul hx (hv x k (hΦ.excl _ _ z (left_ne_zero_of_mul hx) hk))⟩)⟩
  -- measurability
  have hΦc := hΦ.bl.continuous
  have hαc := hα.continuous
  have hA2 : Measurable fun x => ENNReal.ofReal (α x ^ 2) := (hαc.measurable.pow_const 2).ennreal_ofReal
  have hvc : Continuous fun p : X d × (Fin 1 ⊕ Fin K → X d) => v p.1 p.2 :=
    (hΦc.comp (f := fun p : X d × (Fin 1 ⊕ Fin K → X d) => (p.2 (Sum.inl 0), p.1)) (by fun_prop)).mul
      (hαc.comp continuous_snd)
  have hΦ2 : Measurable fun p : X d × X d => ENNReal.ofReal (Φ p.1 p.2 ^ 2) :=
    (hΦc.measurable.pow_const 2).ennreal_ofReal
  have hΦx : ∀ x, Measurable fun z => ENNReal.ofReal (Φ x z ^ 2) := fun x => hΦ2.comp measurable_prodMk_left
  set A : X d → ℝ≥0∞ := fun x => ∫⁻ Y, ENNReal.ofReal (α (atP x Y) ^ 2) ∂P with hA
  have hAm : Measurable A := ((hA2.comp measurable_atP).comp measurable_swap).lintegral_prod_right'
  have hAz : ∀ z x, ∫⁻ Y, ENNReal.ofReal (v z (atP x Y) ^ 2) ∂P = ENNReal.ofReal (Φ x z ^ 2) * A x := by
    intro z x
    rw [hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun Y => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]; rfl
  -- averaging over the localization
  have havg : ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] (p : Y → X d) (_ : Measurable p)
      (H : Y → ℝ≥0∞), Measurable H →
      ∫⁻ z, ∫⁻ y, ENNReal.ofReal (Φ (p y) z ^ 2) * H y ∂ν = ∫⁻ y, H y ∂ν := by
    intro Y _ ν _ p hp H hH
    have hm : Measurable fun a : X d × Y => ENNReal.ofReal (Φ (p a.2) a.1 ^ 2) * H a.2 :=
      (hΦ2.comp ((hp.comp measurable_snd).prodMk measurable_fst)).mul (hH.comp measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun y => ?_
    rw [lintegral_mul_const _ (hΦx (p y)), hΦ.norm, one_mul]
  have havm : ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] (p : Y → X d) (_ : Measurable p)
      (H : Y → ℝ≥0∞), Measurable H →
      Measurable fun z => ∫⁻ y, ENNReal.ofReal (Φ (p y) z ^ 2) * H y ∂ν := by
    intro Y _ ν _ p hp H hH
    have hm : Measurable fun a : X d × Y => ENNReal.ofReal (Φ (p a.2) a.1 ^ 2) * H a.2 :=
      (hΦ2.comp ((hp.comp measurable_snd).prodMk measurable_fst)).mul (hH.comp measurable_snd)
    exact hm.lintegral_prod_right'
  have mgr : Measurable fun p : X d × (Fin 1 ⊕ Fin K → X d) => gradSqP (v p.1) p.2 := by
    unfold gradSqP
    refine Finset.measurable_fun_sum _ fun m _ => Finset.measurable_fun_sum _ fun c _ => ?_
    have h4 := measurable_lineDeriv (𝕜 := ℝ) (v := ((0, dirP m c) : X d × (Fin 1 ⊕ Fin K → X d))) hvc
    have e : (fun p : X d × (Fin 1 ⊕ Fin K → X d) => lineDeriv ℝ (v p.1) p.2 (dirP m c))
        = (lineDeriv ℝ (fun p : X d × (Fin 1 ⊕ Fin K → X d) => v p.1 p.2) · (0, dirP m c)) := by
      ext1 p; simp [lineDeriv]
    rw [← e] at h4
    exact h4.eNorm.pow_const 2
  have hgrad : ∫⁻ z, ∫⁻ x, gradSqP (v z) x ∂J
      ≤ ∫⁻ x, gradSqP α x + b * ENNReal.ofReal (α x ^ 2 / ℓ (x (Sum.inl 0)) ^ 2) ∂J := by
    rw [lintegral_lintegral_swap mgr.aemeasurable]
    exact lintegral_mono_ae ((Γ.ilaw_ac S h.dens_fin).ae_le (hΦ.loc_grad hα (Sum.inl 0)))
  have m2 : Measurable fun x : Fin 1 ⊕ Fin K → X d =>
      ENNReal.ofReal (α x ^ 2) * mutP w (x (Sum.inl 0)) (x ∘ Sum.inr) :=
    hA2.mul ((measurable_mutP (K := K) hw).comp
      (f := fun x : Fin 1 ⊕ Fin K → X d => (x (Sum.inl 0), x ∘ Sum.inr)) (by fun_prop))
  -- rewriting the terms
  have r1 : ∀ z, ∫⁻ x, (∫⁻ Y, ENNReal.ofReal (v z (atP x Y) ^ 2) ∂P) * (Γ.res S).theta x
      = ∫⁻ x, ENNReal.ofReal (Φ x z ^ 2) * (A x * (Γ.res S).theta x) := fun z =>
    lintegral_congr fun x => by rw [hAz, mul_assoc]
  have r2 : ∀ z n (i : Fin n), ∫⁻ x, (∫⁻ Y, ENNReal.ofReal (v z (atP (x i) Y) ^ 2) ∂P) * selfP w i x ∂(Γ n).plaw
      = ∫⁻ x, ENNReal.ofReal (Φ (x i) z ^ 2) * (A (x i) * selfP w i x) ∂(Γ n).plaw := fun z n i =>
    lintegral_congr fun x => by rw [hAz, mul_assoc]
  have r3 : ∀ z, ∫⁻ x, ENNReal.ofReal (v z x ^ 2) * mutP w (x (Sum.inl 0)) (x ∘ Sum.inr) ∂J
      = ∫⁻ x, ENNReal.ofReal (Φ (x (Sum.inl 0)) z ^ 2)
        * (ENNReal.ofReal (α x ^ 2) * mutP w (x (Sum.inl 0)) (x ∘ Sum.inr)) ∂J := fun z =>
    lintegral_congr fun x => by
      simp only [hv']
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  have n1 : Measurable fun x => A x * (Γ.res S).theta x := hAm.mul (Γ.res S).measurable_theta
  have n2 : ∀ n (i : Fin n), Measurable fun x : Fin n → X d => A (x i) * selfP w i x := fun n i =>
    (hAm.comp (measurable_pi_apply i)).mul (measurable_selfP hw i)
  have key' : ∀ z, ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, ENNReal.ofReal (Φ x z ^ 2) * (A x * (Γ.res S).theta x))
        + ∑ n ∈ S, ∑ i, ∫⁻ x, ENNReal.ofReal (Φ (x i) z ^ 2) * (A (x i) * selfP w i x) ∂(Γ n).plaw
      ≤ ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, gradSqP (v z) x ∂J)
        + ∫⁻ x, ENNReal.ofReal (Φ (x (Sum.inl 0)) z ^ 2)
          * (ENNReal.ofReal (α x ^ 2) * mutP w (x (Sum.inl 0)) (x ∘ Sum.inr)) ∂J := by
    intro z
    refine le_trans (le_of_eq ?_) ((key z).trans (le_of_eq ?_))
    · rw [← r1 z]
      exact congrArg _ (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => (r2 z n i).symm)
    · rw [← r3 z]
  have hz := lintegral_mono (μ := (volume : Measure (X d))) key'
  have i1 := havm (volume : Measure (X d)) id measurable_id _ n1
  have i2 : ∀ n (i : Fin n), Measurable fun z => ∫⁻ x, ENNReal.ofReal (Φ (x i) z ^ 2) * (A (x i) * selfP w i x) ∂(Γ n).plaw :=
    fun n i => havm (Γ n).plaw (fun x : Fin n → X d => x i) (measurable_pi_apply i) _ (n2 n i)
  have i3 := havm J (fun x => x (Sum.inl 0)) (measurable_pi_apply _) _ m2
  have i4 : Measurable fun z => ∫⁻ x, gradSqP (v z) x ∂J := mgr.lintegral_prod_right'
  have j1 := havg (volume : Measure (X d)) id measurable_id _ n1
  have j2 : ∀ n (i : Fin n), ∫⁻ z, ∫⁻ x, ENNReal.ofReal (Φ (x i) z ^ 2) * (A (x i) * selfP w i x) ∂(Γ n).plaw
      = ∫⁻ x, A (x i) * selfP w i x ∂(Γ n).plaw :=
    fun n i => havg (Γ n).plaw (fun x : Fin n → X d => x i) (measurable_pi_apply i) _ (n2 n i)
  have j3 := havg J (fun x => x (Sum.inl 0)) (measurable_pi_apply _) _ m2
  have hL : ∫⁻ z, (ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, ENNReal.ofReal (Φ x z ^ 2) * (A x * (Γ.res S).theta x))
        + ∑ n ∈ S, ∑ i, ∫⁻ x, ENNReal.ofReal (Φ (x i) z ^ 2) * (A (x i) * selfP w i x) ∂(Γ n).plaw)
      = ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, A x * (Γ.res S).theta x)
        + ∑ n ∈ S, ∑ i, ∫⁻ x, A (x i) * selfP w i x ∂(Γ n).plaw := by
    have i1' : Measurable fun z => ENNReal.ofReal (ħ ^ 2)
      * (∫⁻ x, ENNReal.ofReal (Φ x z ^ 2) * (A x * (Γ.res S).theta x)) := i1.const_mul _
    rw [lintegral_add_left i1', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun n _ => Finset.measurable_fun_sum _ fun i _ => i2 n i]
    refine congrArg₂ _ (congrArg _ j1) (Finset.sum_congr rfl fun n _ => ?_)
    rw [lintegral_finsetSum _ fun i _ => i2 n i]
    exact Finset.sum_congr rfl fun i _ => j2 n i
  have hR : ∫⁻ z, (ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, gradSqP (v z) x ∂J)
        + ∫⁻ x, ENNReal.ofReal (Φ (x (Sum.inl 0)) z ^ 2)
          * (ENNReal.ofReal (α x ^ 2) * mutP w (x (Sum.inl 0)) (x ∘ Sum.inr)) ∂J)
      = ENNReal.ofReal (ħ ^ 2) * (∫⁻ z, ∫⁻ x, gradSqP (v z) x ∂J)
        + ∫⁻ x, ENNReal.ofReal (α x ^ 2) * mutP w (x (Sum.inl 0)) (x ∘ Sum.inr) ∂J := by
    rw [lintegral_add_right _ i3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact congrArg _ j3
  have hz' := hL.symm.le.trans (hz.trans hR.le)
  exact hz'.trans (add_le_add (mul_le_mul_right hgrad _) le_rfl)

end

end GCOT
