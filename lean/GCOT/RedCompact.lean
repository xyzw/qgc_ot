import GCOT.GSPur

/-!
# Compactness of purifications

If the functions `f(ω,z)` are uniformly close in `L²(Ω × Z)` to their finite expansions `∑_{l < M_j} G_{j,l}(z) a_l(ω)`, with an
error `ε_j → 0`, then their reductions `φ(m,z)` belong to a fixed compact subset of `L²(ℕ × Z)` and have the same density
`∑_m |φ(m,z)|² = ∫ |f(ω,z)|² dω`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]

/-- The measure on `ℕ × Z`. -/
noncomputable abbrev natMeas : Measure (ℕ × Z) := (Measure.count : Measure ℕ).prod ν

lemma lintegral_natMeas {F : ℕ × Z → ℝ≥0∞} (hF : Measurable F) : ∫⁻ p, F p ∂(natMeas ν) = ∫⁻ z, ∑' m, F (m, z) ∂ν := by
  unfold natMeas
  rw [lintegral_prod_symm' _ hF]
  simp only [lintegral_count]

/-- The assumptions on the finite expansions. -/
structure Expan (h : ℕ → Z → ℂ) (G : ℕ → ℕ → Z → ℂ) (M : ℕ → ℕ) (ε : ℕ → ℝ≥0∞) : Prop where
  hm : ∀ l, Measurable (h l)
  h2 : ∀ l, ∫⁻ z, ‖h l z‖ₑ ^ 2 ∂ν ≠ ∞
  Gm : ∀ j l, Measurable (G j l)
  G2 : ∀ j l, ∫⁻ z, ‖G j l z‖ₑ ^ 2 ∂ν ≠ ∞
  lim : Tendsto ε atTop (𝓝 0)

variable {h : ℕ → Z → ℂ} {G : ℕ → ℕ → Z → ℂ} {M : ℕ → ℕ} {ε : ℕ → ℝ≥0∞} (hE : Expan ν h G M ε)
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
variable {f : Ω × Z → ℂ} (hf : Measurable f)

include hf in
omit [SFinite ν] in
lemma redu_L2 [SFinite ν] : ∫⁻ p, ‖redu μ ν h f f p‖ₑ ^ 2 ∂(natMeas ν) ≤ ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) := by
  rw [lintegral_natMeas ν ((measurable_redu μ ν hf).eNorm.pow_const 2),
    lintegral_prod_symm' _ (show Measurable fun z => ‖f z‖ₑ ^ 2 from hf.eNorm.pow_const 2)]
  exact lintegral_mono fun z => redu_bessel μ ν hf z

include hE hf in
/-- The reduction has the same density. -/
theorem redu_dens (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞)
    (hT : ∀ j, ∫⁻ z, ‖f z - texp ν h (G j) (M j) f z‖ₑ ^ 2 ∂(μ.prod ν) ≤ ε j) :
    ∀ᵐ z ∂ν, ∑' m, ‖redu μ ν h f f (m, z)‖ₑ ^ 2 = ∫⁻ ω, ‖f (ω, z)‖ₑ ^ 2 ∂μ := by
  have hm : Measurable fun z => ‖f z‖ₑ ^ 2 := hf.eNorm.pow_const 2
  set A : Z → ℝ≥0∞ := fun z => ∫⁻ ω, ‖f (ω, z)‖ₑ ^ 2 ∂μ with hA
  set B : Z → ℝ≥0∞ := fun z => ∑' m, ‖redu μ ν h f f (m, z)‖ₑ ^ 2 with hB
  have hAm : Measurable A := hm.lintegral_prod_left'
  have hBm : Measurable B := Measurable.tsum fun m =>
    ((measurable_redu μ ν hf).comp measurable_prodMk_left).eNorm.pow_const 2
  have hAi : ∫⁻ z, A z ∂ν ≠ ∞ := by rwa [lintegral_prod_symm' _ hm] at hf2
  have hBA : ∀ z, B z ≤ A z := fun z => redu_bessel μ ν hf z
  have hAB : ∫⁻ z, A z ∂ν ≤ ∫⁻ z, B z ∂ν := by
    refine ge_of_tendsto' (f := fun j => ∫⁻ z, B z ∂ν + ε j) (by simpa using hE.lim.const_add (∫⁻ z, B z ∂ν)) fun j => ?_
    have hdm : Measurable fun z => ‖f z - texp ν h (G j) (M j) f z‖ₑ ^ 2 :=
      (hf.sub (measurable_texp ν hE.hm hf (hE.Gm j) (M j))).eNorm.pow_const 2
    calc ∫⁻ z, A z ∂ν ≤ ∫⁻ z, (B z + ∫⁻ ω, ‖f (ω, z) - texp ν h (G j) (M j) f (ω, z)‖ₑ ^ 2 ∂μ) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_lt_top hAm hAi] with z hz
          exact mass_le_redu μ ν hE.hm hE.h2 hf hf2 (M j) hz.ne
      _ = ∫⁻ z, B z ∂ν + ∫⁻ z, ‖f z - texp ν h (G j) (M j) f z‖ₑ ^ 2 ∂(μ.prod ν) := by
          rw [lintegral_add_left hBm, lintegral_prod_symm' _ hdm]
      _ ≤ _ := by gcongr; exact hT j
  have hBi : ∫⁻ z, B z ∂ν ≠ ∞ := ne_top_of_le_ne_top hAi (lintegral_mono hBA)
  have h1 : ∫⁻ z, (A z - B z) ∂ν = 0 := by
    rw [lintegral_sub hBm hBi (Eventually.of_forall hBA)]
    exact tsub_eq_zero_of_le hAB
  filter_upwards [(lintegral_eq_zero_iff (hAm.sub hBm)).1 h1] with z hz
  exact le_antisymm (hBA z) (tsub_eq_zero_iff_le.1 hz)

lemma redu_memLp (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞) (hf : Measurable f) : MemLp (redu μ ν h f f) 2 (natMeas ν) :=
  memLp_two_of (measurable_redu μ ν hf) (ne_top_of_le_ne_top hf2 (redu_L2 ν μ hf))

/-- The finite-dimensional approximations. -/
noncomputable def finApp (G : ℕ → ℕ → Z → ℂ) (j m l : ℕ) (p : ℕ × Z) : ℂ := if p.1 = m then G j l p.2 else 0

include hE in
lemma finApp_memLp (j m l : ℕ) : MemLp (finApp G j m l) 2 (natMeas ν) := by
  have hm : Measurable (finApp G j m l) :=
    Measurable.ite (measurable_fst (measurableSet_singleton m)) ((hE.Gm j l).comp measurable_snd) measurable_const
  refine memLp_two_of hm ?_
  rw [lintegral_natMeas ν (hm.eNorm.pow_const 2)]
  refine ne_top_of_le_ne_top (hE.G2 j l) (lintegral_mono fun z => ?_)
  rw [tsum_eq_single m fun m' hm' => by unfold finApp; simp [hm']]
  unfold finApp; simp

open Classical in
/-- The finite-dimensional approximations in `L²`. -/
noncomputable def finAppL (G : ℕ → ℕ → Z → ℂ) (j m l : ℕ) : Lp ℂ 2 (natMeas ν) :=
  if H : MemLp (finApp G j m l) 2 (natMeas ν) then H.toLp else 0

/-- The compact sets. -/
noncomputable def compK (h : ℕ → Z → ℂ) (G : ℕ → ℕ → Z → ℂ) (M : ℕ → ℕ) (C : ℝ≥0∞) (j : ℕ) : Set (Lp ℂ 2 (natMeas ν)) :=
  (fun c : Fin (M j) → Fin (M j) → ℂ => ∑ m, ∑ l, c m l • finAppL ν G j m l) ''
    (Set.pi univ fun _ => Set.pi univ fun l => Metric.closedBall (0 : ℂ) (√((∫⁻ z, ‖h l z‖ₑ ^ 2 ∂ν) * C).toReal))

omit [SFinite ν] in
lemma isCompact_compK (C : ℝ≥0∞) (j : ℕ) : IsCompact (compK ν h G M C j) := by
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _).image ?_
  refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun l _ => ?_
  exact (by fun_prop : Continuous fun c : Fin (M j) → Fin (M j) → ℂ => c m l).smul continuous_const

include hE in
/-- The reductions are close to the compact sets. -/
lemma redu_close (hf : Measurable f) (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hfC : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≤ C) (j : ℕ) {e : ℝ≥0∞}
    (hT : ∫⁻ z, ‖f z - texp ν h (G j) (M j) f z‖ₑ ^ 2 ∂(μ.prod ν) ≤ e) :
    ∃ K ∈ compK ν h G M C j, edist (redu_memLp ν μ (h := h) hf2 hf).toLp K ^ 2 ≤ e := by
  let c : Fin (M j) → Fin (M j) → ℂ := fun m l => ⟪evec μ ν h f m, avec μ ν h f l⟫_ℂ
  refine ⟨∑ m, ∑ l, c m l • finAppL ν G j m l, ⟨c, fun m _ l _ => ?_, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := (coef_le μ ν hE.hm hE.h2 hf hf2 l m).trans (mul_le_mul_right hfC _)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (hE.h2 l) hC) h1
    rw [ENNReal.toReal_pow] at h2
    simpa using h2
  · set u : ℕ × Z → ℂ := fun p => ∑ m : Fin (M j), ∑ l : Fin (M j), c m l * finApp G j m l p with hu
    have hTm := measurable_texp ν hE.hm hf (hE.Gm j) (M j)
    have hum : MemLp u 2 (natMeas ν) :=
      memLp_finsetSum _ fun m _ => memLp_finsetSum _ fun l _ => MemLp.const_mul (finApp_memLp ν hE j m l) (c m l)
    have e1 : ∑ m : Fin (M j), ∑ l : Fin (M j), c m l • finAppL ν G j m l = hum.toLp := by
      refine Lp.ext ?_
      have a1 : ∀ᵐ p ∂(natMeas ν), ∀ m l, (finAppL ν G j m l) p = finApp G j m l p := ae_all_iff.2 fun m => ae_all_iff.2 fun l => by
        unfold finAppL
        rw [dite_eq_left (finApp_memLp ν hE j m l)]
        exact (finApp_memLp ν hE j m l).coeFn_toLp
      filter_upwards [a1, hum.coeFn_toLp, Lp.coeFn_finsetSum Finset.univ (fun m : Fin (M j) => ∑ l : Fin (M j), c m l • finAppL ν G j m l),
        ae_all_iff.2 fun m : Fin (M j) => Lp.coeFn_finsetSum Finset.univ (fun l : Fin (M j) => c m l • finAppL ν G j m l),
        ae_all_iff.2 fun m : Fin (M j) => ae_all_iff.2 fun l : Fin (M j) => Lp.coeFn_smul (c m l) (finAppL ν G j m l)] with p b1 b2 b3 b4 b5
      rw [b2, b3, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [b4 m, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [b5 m l, Pi.smul_apply, b1, smul_eq_mul]
    have e2 : ∀ p, redu μ ν h f (texp ν h (G j) (M j) f) p = u p := by
      rintro ⟨m, z⟩
      rw [redu_texp μ ν hE.hm hE.h2 hf hf2 (M j) m z, hu]
      simp only [finApp]
      by_cases hm : m < M j
      · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (M j)), Finset.sum_range]
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [ite_eq_left rfl, mul_comm]
        · intro m' _ hm'
          refine Finset.sum_eq_zero fun l _ => ?_
          rw [ite_eq_right, mul_zero]
          intro h; exact hm' (Fin.ext h.symm)
        · simp
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · intro m' _
          refine Finset.sum_eq_zero fun l _ => ?_
          rw [ite_eq_right, mul_zero]
          intro h; exact hm (h ▸ m'.2)
        · intro l hl
          rw [coef_zero μ ν (by have := Finset.mem_range.1 hl; omega), mul_zero]
    rw [e1, Lp.edist_toLp_toLp]
    have hRm := (measurable_redu μ ν (h := h) (f := f) hf)
    have hRTm := (measurable_redu μ ν (h := h) (f := f) hTm)
    have e3 : (redu μ ν h f f - u) = fun p => redu μ ν h f f p - redu μ ν h f (texp ν h (G j) (M j) f) p := by
      ext1 p; rw [Pi.sub_apply, e2]
    rw [e3, Flow.eLpNorm_two_sq (hRm.fun_sub hRTm).aestronglyMeasurable, lintegral_natMeas ν ((hRm.fun_sub hRTm).eNorm.pow_const 2)]
    refine le_trans ?_ hT
    rw [lintegral_prod_symm' _ (show Measurable fun z => ‖f z - texp ν h (G j) (M j) f z‖ₑ ^ 2 from (hf.sub hTm).eNorm.pow_const 2)]
    have hm : Measurable fun z => ‖f z‖ₑ ^ 2 := hf.eNorm.pow_const 2
    have hAi : ∫⁻ z, ∫⁻ ω, ‖f (ω, z)‖ₑ ^ 2 ∂μ ∂ν ≠ ∞ := by rwa [lintegral_prod_symm' _ hm] at hf2
    refine lintegral_mono_ae ?_
    filter_upwards [ae_lt_top hm.lintegral_prod_left' hAi] with z hz
    refine le_trans (le_of_eq (tsum_congr fun m => ?_)) (redu_bessel μ ν (h := h) (f := f) (hf.fun_sub hTm) z)
    rw [← redu_sub μ ν (memLp_two_of (hf.comp measurable_prodMk_right) hz.ne) (memLp_texp μ ν hE.hm hE.h2 hf hf2 (M j) z)]

include hE in
/-- **Compactness of the reductions.** -/
theorem exists_isCompact_redu {C : ℝ≥0∞} (hC : C ≠ ∞) : ∃ K : Set (Lp ℂ 2 (natMeas ν)), IsCompact K ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : SFinite μ) (f : Ω × Z → ℂ) (hf : Measurable f)
      (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞), ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≤ C →
      (∀ j, ∫⁻ z, ‖f z - texp ν h (G j) (M j) f z‖ₑ ^ 2 ∂(μ.prod ν) ≤ ε j) →
      (redu_memLp ν μ (h := h) hf2 hf).toLp ∈ K := by
  set S : Set (Lp ℂ 2 (natMeas ν)) := {Φ | ∀ j, ∃ K ∈ compK ν h G M C j, edist Φ K ^ 2 ≤ ε j} with hS
  have htb : TotallyBounded S := by
    rw [EMetric.totallyBounded_iff]
    intro δ hδ
    have hδ2 : (δ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.half_pos hδ.ne').ne'
    obtain ⟨j, hj⟩ := ((tendsto_order.1 hE.lim).2 _ (pos_iff_ne_zero.2 hδ2)).exists
    obtain ⟨t, ht, htK⟩ := EMetric.totallyBounded_iff.1 (isCompact_compK ν C j (h := h) (G := G) (M := M)).totallyBounded (δ / 2)
      (ENNReal.half_pos hδ.ne')
    refine ⟨t, ht, fun Φ hΦ => ?_⟩
    obtain ⟨K, hK, hd⟩ := hΦ j
    obtain ⟨y, hy, hKy⟩ := mem_iUnion₂.1 (htK hK)
    refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
    have h1 : edist Φ K < δ / 2 := (ENNReal.pow_right_strictMono two_ne_zero).lt_iff_lt.1 (hd.trans_lt hj)
    calc edist Φ y ≤ edist Φ K + edist K y := edist_triangle _ _ _
      _ < δ / 2 + δ / 2 := ENNReal.add_lt_add h1 hKy
      _ = δ := ENNReal.add_halves δ
  refine ⟨closure S, isCompact_iff_totallyBounded_isComplete.2 ⟨htb.closure, isClosed_closure.isComplete⟩, ?_⟩
  intro Ω _ μ _ f hf hf2 hfC hT
  exact subset_closure fun j => redu_close ν hE μ hf hf2 hC hfC j (hT j)

end GCOT
