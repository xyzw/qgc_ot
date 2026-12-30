import GCOT.Product

/-!
# The coherent state

For `ρ = f²` with `f ≥ 0` in `H¹`, the (bosonic) coherent state is the Poisson state `G_ρ`. Its kinetic energy is
`∫ |∇f|²` and its interaction energy is `½ D_w(ρ, ρ)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {n : ℕ}

/-- `f = √ρ` is a non-negative function in `H¹(ℝ^d)`. -/
structure SqrtDens (f : X d → ℝ) (ρ : Measure (X d)) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  reg : ∀ c, (trFlow d (coord c)).Reg f
  dens : ρ = volume.withDensity fun x => ENNReal.ofReal (f x ^ 2)
  meas : Measurable f
  sq : ∫⁻ x, ‖f x‖ₑ ^ 2 ≠ ∞

/-- The von Weizsäcker energy `∫ |∇f|²`. -/
noncomputable def weiz (f : X d → ℝ) : ℝ≥0∞ := ∑ c, (trFlow d (coord c)).energy f

/-- The direct term `D_w(μ, ν) = ∬ w(x-y) dμ(x) dν(y)`. -/
noncomputable def dirD (w : X d → ℝ≥0∞) (μ ν : Measure (X d)) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, w (x - y) ∂ν ∂μ

section one

variable {u : Pt d q → ℝ} (hu : Measurable u) (h1 : ∫⁻ p, ‖u p‖ₑ ^ 2 ∂(ptMeas d q) = 1)
include hu h1

/-- The state `u ⊗ ... ⊗ u`. -/
lemma prodW_wave (n : ℕ) : RealWave .boson (prodW fun _ : Fin n => u) where
  meas := measurable_prodW fun _ => hu
  sym := fun π z => by
    have e : prodW (fun _ : Fin n => u) (z ∘ π) = prodW (fun _ : Fin n => u) z := by
      unfold prodW; exact Equiv.prod_comp π fun j => u (z j)
    show (prodW (fun _ : Fin n => u) (z ∘ π) : ℂ) = 1 * _
    rw [e, one_mul]
  fin := by rw [lintegral_prodW_sq fun _ => hu, h1]; simp

lemma prodW_law (n : ℕ) : (prodW_wave hu h1 n).comp.law = Measure.pi fun _ => ptLaw u := by
  rw [RealWave.law, ← law_prodW (fun _ => hu) fun _ => by rw [h1]; simp]
  simp only [Flow.enorm_real_sq]

lemma isProb_ptLaw : IsProbabilityMeasure (ptLaw u) := ⟨by rw [ptLaw_univ, h1]⟩

lemma prodW_trace (n : ℕ) : (prodW_wave hu h1 n).comp.trace = 1 := by
  have := isProb_ptLaw hu h1
  rw [Comp.trace_eq_law, prodW_law hu h1]; simp

lemma prodW_dens (n : ℕ) : (prodW_wave hu h1 n).comp.dens = (n : ℝ≥0) • (ptLaw u).map Prod.fst := by
  have := isProb_ptLaw hu h1
  unfold Comp.dens
  rw [prodW_law hu h1]
  have h2 : ∀ i : Fin n, (Measure.pi fun _ : Fin n => ptLaw u).map (fun z => (z i).1)
      = (ptLaw u).map Prod.fst := by
    intro i
    have e0 : (Measure.pi fun _ : Fin n => ptLaw u).map (fun z => z i) = ptLaw u :=
      (measurePreserving_eval _ i).map_eq
    calc _ = ((Measure.pi fun _ : Fin n => ptLaw u).map (fun z => z i)).map Prod.fst :=
          (Measure.map_map measurable_fst (measurable_pi_apply i)).symm
      _ = _ := by rw [e0]
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext S _
  simp

lemma prodW_cost {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (n : ℕ) :
    2 * (prodW_wave hu h1 n).comp.cost w
      = n * (n - 1 : ℕ) * dirD w ((ptLaw u).map Prod.fst) ((ptLaw u).map Prod.fst) := by
  have := isProb_ptLaw hu h1
  have hwm : Measurable fun p : X d × X d => w (p.1 - p.2) := hw.comp (measurable_fst.sub measurable_snd)
  rw [Comp.two_mul_cost_eq_pair hw hwe]
  unfold Comp.pair
  rw [prodW_law hu h1, lintegral_finsetSum_measure]
  have h2 : ∀ i : Fin n, ∫⁻ p, w (p.1 - p.2) ∂(∑ j ∈ Finset.univ.erase i,
      (Measure.pi fun _ : Fin n => ptLaw u).map fun z => ((z i).1, (z j).1))
      = (n - 1 : ℕ) * dirD w ((ptLaw u).map Prod.fst) ((ptLaw u).map Prod.fst) := by
    intro i
    rw [lintegral_finsetSum_measure]
    have h3 : ∀ j ∈ Finset.univ.erase i, ∫⁻ p, w (p.1 - p.2) ∂((Measure.pi fun _ : Fin n => ptLaw u).map
        fun z => ((z i).1, (z j).1)) = dirD w ((ptLaw u).map Prod.fst) ((ptLaw u).map Prod.fst) := by
      intro j hj
      have h4 := map_pair_pi (fun _ : Fin n => ptLaw u) (Finset.ne_of_mem_erase hj).symm
      have hP : IsProbabilityMeasure ((ptLaw u).map Prod.fst) :=
        (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this
      have h5 : (Measure.pi fun _ : Fin n => ptLaw u).map (fun z => ((z i).1, (z j).1))
          = ((ptLaw u).map Prod.fst).prod ((ptLaw u).map Prod.fst) := by
        calc _ = ((Measure.pi fun _ : Fin n => ptLaw u).map (fun z => (z i, z j))).map
              (Prod.map Prod.fst Prod.fst) :=
              (Measure.map_map (measurable_fst.prodMap measurable_fst)
                ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).symm
          _ = _ := by rw [h4, Measure.map_prod_map _ _ measurable_fst measurable_fst]
      rw [h5, lintegral_prod _ hwm.aemeasurable]; rfl
    rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

lemma prodW_kinetic (n : ℕ) : (prodW_wave hu h1 n).comp.kinetic
    = n * ∑ c, (ptFlow d q (coord c)).energy u := by
  rw [RealWave.kinetic]
  simp only [energy_prodW (fun _ : Fin n => hu), h1, Finset.prod_const_one, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end one

/-! ### Poisson weights -/

/-- The Poisson weights. -/
noncomputable def pois (l : ℝ≥0) (n : ℕ) : ℝ≥0 := Real.toNNReal (Real.exp (-l)) * l ^ n / n.factorial

lemma pois_pos {l : ℝ≥0} (hl : l ≠ 0) (n : ℕ) : pois l n ≠ 0 := by
  have h1 : Real.toNNReal (Real.exp (-l)) ≠ 0 := (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'
  unfold pois
  exact div_ne_zero (mul_ne_zero h1 (pow_ne_zero _ hl)) (by exact_mod_cast n.factorial_ne_zero)

lemma tsum_pois (l : ℝ≥0) : ∑' n, (pois l n : ℝ≥0∞) = 1 := by
  have h1 : HasSum (fun n : ℕ => (l : ℝ) ^ n / n.factorial) (Real.exp l) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (l : ℝ)
  have h2 : HasSum (fun n => (pois l n : ℝ)) 1 := by
    have := h1.mul_left (Real.exp (-l))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    refine this.congr_fun fun n => ?_
    unfold pois
    push_cast
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_div_assoc]
  have h3 : HasSum (pois l) 1 := NNReal.hasSum_coe.1 (by simpa using h2)
  rw [← ENNReal.coe_tsum h3.summable, h3.tsum_eq]; rfl

lemma pois_succ (l : ℝ≥0) (n : ℕ) : ((n + 1 : ℕ) : ℝ≥0) * pois l (n + 1) = l * pois l n := by
  have h : ((n + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
  have h' : (n.factorial : ℝ≥0) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  unfold pois
  rw [Nat.factorial_succ]
  push_cast at h ⊢
  field_simp
  ring

lemma tsum_pois_one (l : ℝ≥0) : ∑' n : ℕ, (n : ℝ≥0∞) * pois l n = l := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have h : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * pois l (n + 1) = l * pois l n := fun n => by
    exact_mod_cast pois_succ l n
  simp only [h, ENNReal.tsum_mul_left, tsum_pois]
  simp

lemma tsum_pois_two (l : ℝ≥0) : ∑' n : ℕ, (n : ℝ≥0∞) * (n - 1 : ℕ) * pois l n = l ^ 2 := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have h : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 - 1 : ℕ)) * pois l (n + 1) = l * (n * pois l n) := fun n => by
    have h1 : ((n + 1 : ℕ) : ℝ≥0∞) * pois l (n + 1) = l * pois l n := by exact_mod_cast pois_succ l n
    rw [Nat.add_sub_cancel]
    calc _ = n * (((n + 1 : ℕ) : ℝ≥0∞) * pois l (n + 1)) := by ring
      _ = _ := by rw [h1]; ring
  simp only [h, ENNReal.tsum_mul_left, tsum_pois_one]
  simp [sq]

/-! ### The coherent state -/

lemma Flow.Reg.energy_const_mul {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν}
    {f : Z → ℝ} (c : ℝ) : τ.energy (fun z => c * f z) = ‖c‖ₑ ^ 2 * τ.energy f := by
  rw [← Flow.energy_ofReal, ← Flow.energy_ofReal τ f, ← enorm_ofReal_sq c, ← Flow.energy_const_mul]
  congr 1; ext1 z; push_cast; rfl

lemma RealWave.amp_comp {s : Stat} {Ψ : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) (z : Fin n → Pt d q) :
    h.comp.amp z = |Ψ z| := by
  have e : h.comp.amp z = √(∫⁻ _ : Unit, ‖(Ψ z : ℂ)‖ₑ ^ 2 ∂(Measure.dirac ())).toReal := rfl
  rw [e, lintegral_const, Measure.dirac_apply_of_mem (mem_univ _), mul_one, enorm_ofReal_sq,
    Flow.enorm_real_sq, ENNReal.toReal_ofReal (by positivity), Real.sqrt_sq_eq_abs]

/-- `G` is the **coherent state** with the density `ρ = f²`: its probability is the Poisson state
`G_n = e^{-λ} ρ^{⊗n} / n!` with `λ = ρ(ℝ^d)`, the spins being independent and uniformly distributed. -/
structure GC.IsCoherent (G : GC d q .boson) (f : X d → ℝ) (ρ : Measure (X d)) : Prop where
  tot : G.tot = 1
  dens : G.dens = ρ
  kinetic : G.kinetic = weiz f
  cost : ∀ {w : X d → ℝ≥0∞}, Measurable w → (∀ x, w (-x) = w x) → 2 * G.cost w = dirD w ρ ρ
  amp : ∀ n z, (G n).amp z
    = √(pois (ρ univ).toNNReal n) * √(((ρ univ).toNNReal * q)⁻¹ : ℝ≥0) ^ n * ∏ j, f (z j).1
  pos : ∀ n, 0 < √(pois (ρ univ).toNNReal n) * √(((ρ univ).toNNReal * q)⁻¹ : ℝ≥0) ^ n

/-- **The coherent state** (`ex:Poisson`): for every density `ρ ≠ 0` with `√ρ ∈ H¹(ℝ^d)` there is a bosonic state whose
probability is the Poisson state `G_ρ`, with the energy `ħ² ∫ |∇√ρ|² + ½ D_w(ρ, ρ)`. -/
theorem exists_coherent [NeZero q] {f : X d → ℝ} {ρ : Measure (X d)} (h : SqrtDens f ρ) (hρ : ρ univ ≠ 0) :
    ∃ G : GC d q .boson, G.IsCoherent f ρ := by
  have hq : (q : ℝ≥0) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hden : ∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂ρ = ∫⁻ x, ‖f x‖ₑ ^ 2 * φ x := by
    intro φ hφ
    rw [h.dens, lintegral_withDensity_eq_lintegral_mul _ (by have := h.meas; fun_prop) hφ]
    simp only [Pi.mul_apply, Flow.enorm_real_sq]
  have hρu : ρ univ = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    have := hden 1 measurable_one
    simpa using this
  set l := (ρ univ).toNNReal with hl
  have hl' : (l : ℝ≥0∞) = ρ univ := ENNReal.coe_toNNReal (by rw [hρu]; exact h.sq)
  have hl0 : l ≠ 0 := by intro h0; rw [h0] at hl'; exact hρ hl'.symm
  -- the one-particle wave function
  set c : ℝ≥0 := (l * q)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero (mul_ne_zero hl0 hq)
  have hcl : (c : ℝ≥0∞) * (q * l) = 1 := by
    rw [hc]; norm_cast; rw [mul_comm (q : ℝ≥0)]; exact inv_mul_cancel₀ (mul_ne_zero hl0 hq)
  set u : Pt d q → ℝ := fun p => √c * f p.1 with hu
  have hum : Measurable u := (h.meas.comp measurable_fst).const_mul _
  have husq : ∀ p, ‖u p‖ₑ ^ 2 = c * ‖f p.1‖ₑ ^ 2 := fun p => by
    rw [hu]; dsimp only
    rw [eNorm_mul, mul_pow, Flow.enorm_real_sq (√c), Real.sq_sqrt c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hfm : Measurable fun x => ‖f x‖ₑ ^ 2 := h.meas.eNorm.pow_const 2
  have hu1 : ∫⁻ p, ‖u p‖ₑ ^ 2 ∂(ptMeas d q) = 1 := by
    simp only [husq]
    rw [lintegral_const_mul (c : ℝ≥0∞) (f := fun p : Pt d q => ‖f p.1‖ₑ ^ 2) (hfm.comp measurable_fst),
      lintegral_ptMeas_fst hfm, ← hρu, ← hl', hcl]
  have hlaw : (ptLaw u).map Prod.fst = (l⁻¹ : ℝ≥0) • ρ := by
    refine Comp.measure_ext_lintegral fun φ hφ => ?_
    rw [lintegral_map hφ measurable_fst, lintegral_smul_measure, hden φ hφ]
    unfold ptLaw
    rw [lintegral_withDensity_eq_lintegral_mul _ (hum.eNorm.pow_const 2)
      (g := fun p : Pt d q => φ p.1) (hφ.comp measurable_fst)]
    simp only [Pi.mul_apply, husq]
    have hm : Measurable fun x => ‖f x‖ₑ ^ 2 * φ x := hfm.mul hφ
    simp only [mul_assoc]
    rw [lintegral_const_mul (c : ℝ≥0∞) (f := fun p : Pt d q => ‖f p.1‖ₑ ^ 2 * φ p.1) (hm.comp measurable_fst),
      lintegral_ptMeas_fst hm, ← mul_assoc]
    congr 1
    rw [hc]; norm_cast; field_simp
  have hdir : ∀ {w : X d → ℝ≥0∞}, Measurable w →
      dirD w ((ptLaw u).map Prod.fst) ((ptLaw u).map Prod.fst) = (l⁻¹ : ℝ≥0) ^ 2 * dirD w ρ ρ := by
    intro w hw
    have hs : SFinite ρ := by rw [h.dens]; infer_instance
    have hm : Measurable fun x => ∫⁻ y, w (x - y) ∂ρ :=
      (hw.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
    unfold dirD
    rw [hlaw]
    have e : ∀ x, ∫⁻ y, w (x - y) ∂((l⁻¹ : ℝ≥0) • ρ) = ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ y, w (x - y) ∂ρ :=
      fun x => lintegral_smul_measure _ _
    simp only [e]
    rw [lintegral_const_mul _ hm]
    have e2 : ∫⁻ x, ∫⁻ y, w (x - y) ∂ρ ∂((l⁻¹ : ℝ≥0) • ρ)
        = ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, ∫⁻ y, w (x - y) ∂ρ ∂ρ := lintegral_smul_measure _ _
    rw [e2]; ring
  have hkin : ∑ c, (ptFlow d q (coord c)).energy u = (l⁻¹ : ℝ≥0) * weiz f := by
    unfold weiz
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [hu, energy_ptFlow (h.meas.const_mul _), Flow.Reg.energy_const_mul, Flow.enorm_real_sq,
      Real.sq_sqrt c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← mul_assoc]
    congr 1
    rw [hc]; norm_cast; field_simp
  have hinv : (l : ℝ≥0∞) * (l⁻¹ : ℝ≥0) = 1 := by norm_cast; exact mul_inv_cancel₀ hl0
  -- the state
  have hS : ∀ n, ((prodW_wave hum hu1 n).const_mul √(pois l n)).comp.Same
      ((prodW_wave hum hu1 n).comp.smul (pois l n)) := fun n => (prodW_wave hum hu1 n).const_mul_same _
  refine ⟨fun n => ((prodW_wave hum hu1 n).const_mul √(pois l n)).comp, ?_, ?_, ?_, fun {w} hw hwe => ?_,
    fun n z => ?_, fun n => ?_⟩
  · unfold GC.tot
    rw [← tsum_pois l]
    refine tsum_congr fun n => ?_
    rw [Comp.trace_congr (hS n).1, Comp.trace_smul, prodW_trace hum hu1, mul_one]
  · refine Measure.ext fun A hA => ?_
    unfold GC.dens
    rw [Measure.sum_apply _ hA]
    have : ∀ n : ℕ, (((prodW_wave hum hu1 n).const_mul √(pois l n)).comp).dens A
        = (l⁻¹ : ℝ≥0) * ρ A * (n * pois l n) := fun n => by
      rw [Comp.dens_congr (hS n).1, Comp.dens_smul, prodW_dens hum hu1, hlaw]
      simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_natCast]
      ring
    simp only [this, ENNReal.tsum_mul_left, tsum_pois_one]
    rw [mul_right_comm, mul_comm _ (l : ℝ≥0∞), hinv, one_mul]
  · unfold GC.kinetic
    have : ∀ n : ℕ, (((prodW_wave hum hu1 n).const_mul √(pois l n)).comp).kinetic
        = (l⁻¹ : ℝ≥0) * weiz f * (n * pois l n) := fun n => by
      rw [(hS n).2, Comp.kinetic_smul, prodW_kinetic hum hu1, hkin]; ring
    simp only [this, ENNReal.tsum_mul_left, tsum_pois_one]
    rw [mul_right_comm, mul_comm _ (l : ℝ≥0∞), hinv, one_mul]
  · unfold GC.cost
    rw [← ENNReal.tsum_mul_left]
    have : ∀ n : ℕ, 2 * (((prodW_wave hum hu1 n).const_mul √(pois l n)).comp).cost w
        = (l⁻¹ : ℝ≥0) ^ 2 * dirD w ρ ρ * (n * (n - 1 : ℕ) * pois l n) := fun n => by
      rw [Comp.cost_congr hw (hS n).1, Comp.cost_smul, ← mul_assoc, mul_comm 2, mul_assoc,
        prodW_cost hum hu1 hw hwe, hdir hw]; ring
    simp only [this, ENNReal.tsum_mul_left, tsum_pois_two]
    calc _ = (l * (l⁻¹ : ℝ≥0) : ℝ≥0∞) ^ 2 * dirD w ρ ρ := by ring
      _ = _ := by rw [hinv, one_pow, one_mul]
  · rw [RealWave.amp_comp]
    have h1 : 0 ≤ ∏ j, f (z j).1 := Finset.prod_nonneg fun j _ => h.nonneg _
    have h2 : √(pois l n) * prodW (fun _ : Fin n => u) z = √(pois l n) * √c ^ n * ∏ j, f (z j).1 := by
      unfold prodW
      rw [hu]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [h2, abs_of_nonneg (by positivity)]
  · have h1 : (0 : ℝ) < pois l n := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (pois_pos hl0 n))
    have h2 : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc0)
    positivity

end GCOT
