import GCOT.Coherent

/-!
# The derivative of the amplitude

Let `v : P × Z → E` have a finite energy and let `u z = ‖v(·, z)‖` be its amplitude. Then
`u ∂u = ∫ ⟨v, ∂v⟩ dμ` and `∫ ‖∂v‖² dμ = ‖∂u‖² + ∫ ‖∂v - (∂u/u) v‖² dμ` almost everywhere.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

namespace Flow

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν] {τ : Flow Z ν}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

lemma marg_nonneg (f : P × Z → E) (z : Z) : 0 ≤ marg μ f z := by unfold marg; positivity

lemma lintegral_marg_sq {f : P × Z → E} (hf : Measurable f)
    (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞) :
    (∀ᵐ z ∂ν, ∫⁻ p, ‖f (p, z)‖ₑ ^ 2 ∂μ ≠ ∞) ∧
      ∫⁻ z, ‖marg μ f z‖ₑ ^ 2 ∂ν = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) := by
  have hm : Measurable fun z => ‖f z‖ₑ ^ 2 := hf.eNorm.pow_const 2
  rw [lintegral_prod_symm' _ hm] at hf2 ⊢
  have h1 : ∀ᵐ z ∂ν, ∫⁻ p, ‖f (p, z)‖ₑ ^ 2 ∂μ ≠ ∞ := by
    filter_upwards [ae_lt_top hm.lintegral_prod_left' hf2] with z hz using hz.ne
  refine ⟨h1, lintegral_congr_ae ?_⟩
  filter_upwards [h1] with z hz using enorm_marg_sq _ _ _ hz

lemma Reg.marg {v : P × Z → E} (h : (τ.prodRight μ).Reg v) : τ.Reg (marg μ v) :=
  ⟨measurable_marg μ h.meas, by rw [(lintegral_marg_sq μ h.meas h.sq).2]; exact h.sq,
    ne_top_of_le_ne_top h.en (energy_marg_le τ μ h.meas h.sq)⟩

/-- A subsequence which converges in `L²(μ)` for almost every `z`. -/
lemma exists_subseq_of_sq {g : ℕ → Z → ℝ} (hg : ∀ k, Measurable (g k))
    (h : Tendsto (fun k => ∫⁻ z, ‖g k z‖ₑ ^ 2 ∂ν) atTop (𝓝 0)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ z ∂ν, Tendsto (fun n => g (φ (ψ n)) z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => eLpNorm (g (φ k) - (0 : Z → ℝ)) 2 ν) atTop (𝓝 0) := by
    have h2 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp (h.comp hφ.tendsto_atTop)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    refine h2.congr fun k => ?_
    rw [sub_zero, eLpNorm_two_eq (hg _).aestronglyMeasurable]; rfl
  obtain ⟨ψ, hψ, h3⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h1).exists_seq_tendsto_ae
  exact ⟨ψ, hψ, h3⟩

section lp

variable {μ}

lemma memLp_two {g : P → E} (hg : Measurable g) (h : ∫⁻ p, ‖g p‖ₑ ^ 2 ∂μ ≠ ∞) : MemLp g 2 μ := by
  have hsm := hg.aestronglyMeasurable (μ := μ)
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), eLpNorm_two_eq hsm]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h

lemma norm_toLp_two {g : P → E} (hg : MemLp g 2 μ) :
    ENNReal.ofReal (‖hg.toLp g‖ ^ 2) = ∫⁻ p, ‖g p‖ₑ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, ← eLpNorm_two_sq hg.aestronglyMeasurable, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_toReal hg.eLpNorm_ne_top]

lemma norm_toLp_marg {g : P → E} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ = √(∫⁻ p, ‖g p‖ₑ ^ 2 ∂μ).toReal := by
  rw [← norm_toLp_two hg, ENNReal.toReal_ofReal (by positivity), Real.sqrt_sq (norm_nonneg _)]

/-- The Hilbert space computation. -/
lemma hilbert_deriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : H}
    {b' c : ℕ → H} {t r : ℕ → ℝ} (ht0 : ∀ n, t n ≠ 0) (ht : Tendsto t atTop (𝓝 0))
    (hb : Tendsto b' atTop (𝓝 b)) (hc : ∀ n, c n = a + t n • b' n) {u' : ℝ}
    (hr : ∀ n, r n = (t n)⁻¹ * (‖c n‖ - ‖a‖)) (hu : Tendsto r atTop (𝓝 u')) : ‖a‖ * u' = ⟪a, b⟫_ℝ := by
  have hca : Tendsto c atTop (𝓝 a) := by
    have : Tendsto (fun n => a + t n • b' n) atTop (𝓝 (a + (0 : ℝ) • b)) :=
      tendsto_const_nhds.add (ht.smul hb)
    rw [zero_smul, add_zero] at this
    exact this.congr fun n => (hc n).symm
  have h1 : Tendsto (fun n => r n * (‖c n‖ + ‖a‖)) atTop (𝓝 (u' * (‖a‖ + ‖a‖))) :=
    hu.mul (hca.norm.add tendsto_const_nhds)
  have h2 : Tendsto (fun n => 2 * ⟪a, b' n⟫_ℝ + t n * ‖b' n‖ ^ 2) atTop
      (𝓝 (2 * ⟪a, b⟫_ℝ + 0 * ‖b‖ ^ 2)) :=
    ((tendsto_const_nhds.inner hb).const_mul 2).add (ht.mul (hb.norm.pow 2))
  have h3 : ∀ n, r n * (‖c n‖ + ‖a‖) = 2 * ⟪a, b' n⟫_ℝ + t n * ‖b' n‖ ^ 2 := by
    intro n
    have h4 : ‖c n‖ ^ 2 = ‖a‖ ^ 2 + 2 * (t n * ⟪a, b' n⟫_ℝ) + (t n * ‖b' n‖) ^ 2 := by
      rw [hc n, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
        sq_abs]
    rw [hr n]
    have h5 : (t n)⁻¹ * (‖c n‖ - ‖a‖) * (‖c n‖ + ‖a‖) = (t n)⁻¹ * (‖c n‖ ^ 2 - ‖a‖ ^ 2) := by ring
    rw [h5, h4]
    have := ht0 n
    field_simp
    ring
  have h6 := tendsto_nhds_unique (h1.congr h3) h2
  linarith

end lp

/-- **The derivative of the amplitude.** -/
theorem Reg.marg_deriv {v : P × Z → E} (h : (τ.prodRight μ).Reg v) :
    ∀ᵐ z ∂ν, Integrable (fun p => ⟪v (p, z), (τ.prodRight μ).deriv v (p, z)⟫_ℝ) μ ∧
      Flow.marg μ v z * τ.deriv (Flow.marg μ v) z
        = ∫ p, ⟪v (p, z), (τ.prodRight μ).deriv v (p, z)⟫_ℝ ∂μ ∧
      ∫⁻ p, ‖(τ.prodRight μ).deriv v (p, z)‖ₑ ^ 2 ∂μ
        = ∫⁻ p, ‖(τ.prodRight μ).deriv v (p, z)
            - (τ.deriv (Flow.marg μ v) z / Flow.marg μ v z) • v (p, z)‖ₑ ^ 2 ∂μ
          + ‖τ.deriv (Flow.marg μ v) z‖ₑ ^ 2 := by
  set σ := τ.prodRight μ with hσ
  set u := Flow.marg μ v with hu
  have hur : τ.Reg u := h.marg μ
  have hdm : Measurable (σ.deriv v) := measurable_deriv v
  have hv2 := (lintegral_marg_sq μ h.meas h.sq).1
  have hd2 := (lintegral_marg_sq μ hdm (by rw [h.lintegral_deriv]; exact h.en)).1
  -- a subsequence
  obtain ⟨φ₁, hφ₁, h1⟩ := hur.exists_subseq strictMono_id
  have hgm : ∀ k, Measurable fun x => σ.dq k v x - σ.deriv v x := fun k =>
    (σ.measurable_dq k h.meas).sub hdm
  have hg2 : ∀ᶠ k in atTop, ∫⁻ x, ‖σ.dq k v x - σ.deriv v x‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞ := by
    filter_upwards [h.tendsto_dq.eventually (gt_mem_nhds one_pos)] with k hk using
      (hk.trans ENNReal.one_lt_top).ne
  have hg3 : Tendsto (fun k => ∫⁻ z, ‖Flow.marg μ (fun x => σ.dq k v x - σ.deriv v x) z‖ₑ ^ 2 ∂ν) atTop (𝓝 0) := by
    refine h.tendsto_dq.congr' ?_
    filter_upwards [hg2] with k hk
    exact (lintegral_marg_sq μ (hgm k) hk).2.symm
  obtain ⟨φ₂, hφ₂, h2⟩ := exists_subseq_of_sq (fun k => measurable_marg μ (hgm k)) hg3 hφ₁
  set φ : ℕ → ℕ := φ₁ ∘ φ₂ with hφdef
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have h3 : ∀ᵐ z ∂ν, ∀ k, ∫⁻ p, ‖v (p, τ.act (step k) z)‖ₑ ^ 2 ∂μ ≠ ∞ :=
    ae_all_iff.2 fun k => (τ.mp (step k)).quasiMeasurePreserving.ae hv2
  have hz0 : ∀ᵐ z ∂ν, ∀ᵐ p ∂μ, v (p, z) = 0 → σ.deriv v (p, z) = 0 :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.deriv_eq_zero)
  filter_upwards [hv2, hd2, h1, h2, h3, hz0, hur.deriv_eq_zero] with z a1 a2 a3 a4 a5 a6 a7
  have m1 : ∀ z', Measurable fun p => v (p, z') := fun z' => h.meas.comp measurable_prodMk_right
  have m2 : Measurable fun p => σ.deriv v (p, z) := hdm.comp measurable_prodMk_right
  have Lv : MemLp (fun p => v (p, z)) 2 μ := memLp_two (m1 z) a1
  have Ld : MemLp (fun p => σ.deriv v (p, z)) 2 μ := memLp_two m2 a2
  have Lt : ∀ k, MemLp (fun p => v (p, τ.act (step k) z)) 2 μ := fun k => memLp_two (m1 _) (a5 k)
  have Lq : ∀ k, MemLp (fun p => σ.dq k v (p, z)) 2 μ := fun k =>
    ((Lt k).sub Lv).const_smul ((2 : ℝ) ^ k)
  set a := Lv.toLp _ with ha
  set b := Ld.toLp _ with hb
  have na : ‖a‖ = u z := norm_toLp_marg Lv
  have hb' : Tendsto (fun n => (Lq (φ n)).toLp _) atTop (𝓝 b) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine a4.congr fun n => ?_
    rw [hb, ← MemLp.toLp_sub, norm_toLp_marg]; rfl
  have hc : ∀ n, (Lt (φ n)).toLp _ = a + step (φ n) • (Lq (φ n)).toLp _ := by
    intro n
    rw [ha, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    congr 1
    ext1 p
    show v (p, τ.act (step (φ n)) z) = v (p, z) + step (φ n) • ((2 : ℝ) ^ (φ n) • (v (p, τ.act (step (φ n)) z) - v (p, z)))
    rw [smul_smul, mul_comm, two_pow_mul_step, one_smul]; abel
  have hst : ∀ k, step k ≠ 0 := fun k => (step_pos k).ne'
  have key := hilbert_deriv (a := a) (b := b) (b' := fun n => (Lq (φ n)).toLp _)
    (c := fun n => (Lt (φ n)).toLp _) (t := fun n => step (φ n)) (r := fun n => τ.dq (φ n) u z)
    (u' := τ.deriv u z) (fun n => hst _) (tendsto_step.comp hφ.tendsto_atTop) hb' hc (fun n => by
      have e1 : ‖(Lt (φ n)).toLp _‖ = u (τ.act (step (φ n)) z) := norm_toLp_marg (Lt (φ n))
      rw [e1, na]
      show (2 : ℝ) ^ (φ n) • (u (τ.act (step (φ n)) z) - u z) = _
      rw [smul_eq_mul, eq_inv_of_mul_eq_one_left (two_pow_mul_step (φ n))]) (a3.comp hφ₂.tendsto_atTop)
  have hin : ⟪a, b⟫_ℝ = ∫ p, ⟪v (p, z), σ.deriv v (p, z)⟫_ℝ ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lv.coeFn_toLp, Ld.coeFn_toLp] with p b1 b2
    rw [ha, hb, b1, b2]
  have hint : Integrable (fun p => ⟪v (p, z), σ.deriv v (p, z)⟫_ℝ) μ := by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) a b).congr ?_
    filter_upwards [Lv.coeFn_toLp, Ld.coeFn_toLp] with p b1 b2
    rw [ha, hb, b1, b2]
  refine ⟨hint, by rw [← hin, ← key, na], ?_⟩
  by_cases h0 : u z = 0
  · -- both sides vanish
    have h4 : ∫⁻ p, ‖v (p, z)‖ₑ ^ 2 ∂μ = 0 := by
      rw [← enorm_marg_sq μ v z a1]
      show ‖u z‖ₑ ^ 2 = 0
      rw [h0]; simp
    rw [lintegral_eq_zero_iff ((m1 z).eNorm.pow_const 2)] at h4
    have h5 : ∀ᵐ p ∂μ, σ.deriv v (p, z) = 0 := by
      filter_upwards [h4, a6] with p b1 b2
      exact b2 (by simpa using b1)
    rw [h0, a7 h0, div_zero]
    have e1 : ∫⁻ p, ‖σ.deriv v (p, z)‖ₑ ^ 2 ∂μ = 0 := by
      rw [lintegral_eq_zero_iff (m2.eNorm.pow_const 2)]
      filter_upwards [h5] with p b1
      rw [b1]; simp
    simp only [zero_smul, sub_zero, e1]; simp
  · set c := τ.deriv u z / u z with hcdef
    have Ls : MemLp (fun p => σ.deriv v (p, z) - c • v (p, z)) 2 μ := Ld.sub (Lv.const_smul c)
    have e5 : Ls.toLp _ = b - c • a := by
      rw [hb, ha, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]; rfl
    rw [← norm_toLp_two Ld, ← norm_toLp_two Ls, e5, enorm_real_sq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have e6 : ‖b - c • a‖ ^ 2 = ‖b‖ ^ 2 - 2 * (c * ⟪a, b⟫_ℝ) + c ^ 2 * ‖a‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs]
    rw [e6, ← key, na, hcdef]
    field_simp
    ring

end Flow

end GCOT
