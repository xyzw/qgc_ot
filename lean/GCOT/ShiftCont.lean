import GCOT.Deriv
import GCOT.LocConst

/-!
# Translations in `L²` and real steps

The energies of this project are defined by difference quotients at the dyadic steps `2^{-k}`. Here we show
`∫ |f(τ_t z) - f z|² ≤ t² energy f` for all the real steps `t`, when the flow is continuous in `L²`, and the continuity
for the translations in `P × E`, with `E` a finite-dimensional space.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

namespace Flow

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} (τ : Flow Z ν) {f : Z → ℂ}

/-- The `L²` norm of the increment. -/
noncomputable def nincr (f : Z → ℂ) (t : ℝ) : ℝ≥0∞ := eLpNorm (fun z => f (τ.act t z) - f z) 2 ν

lemma meas_incr (hf : Measurable f) (t : ℝ) : AEStronglyMeasurable (fun z => f (τ.act t z) - f z) ν :=
  ((hf.comp (τ.mp t).measurable).sub hf).aestronglyMeasurable

lemma nincr_sq (hf : Measurable f) (t : ℝ) : τ.nincr f t ^ 2 = τ.incr f t :=
  eLpNorm_two_sq (τ.meas_incr hf t)

lemma nincr_add (hf : Measurable f) (s t : ℝ) : τ.nincr f (s + t) ≤ τ.nincr f s + τ.nincr f t := by
  have h1 : (fun z => f (τ.act (s + t) z) - f z)
      = (fun z => f (τ.act s (τ.act t z)) - f (τ.act t z)) + fun z => f (τ.act t z) - f z := by
    ext1 z; simp [τ.act_add]
  unfold nincr
  rw [h1]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add_left (le_of_eq ?_) _)
  exact eLpNorm_comp_measurePreserving (g := fun z => f (τ.act s z) - f z) (τ.meas_incr hf s) (τ.mp t)

lemma nincr_neg (hf : Measurable f) (t : ℝ) : τ.nincr f (-t) = τ.nincr f t := by
  unfold nincr
  rw [← eLpNorm_comp_measurePreserving (τ.meas_incr hf (-t)) (τ.mp t), ← eLpNorm_neg]
  congr 1
  ext1 z
  simp [τ.act_neg_act]

lemma nincr_zero : τ.nincr f 0 = 0 := by
  unfold nincr; simp [τ.act_zero]

lemma nincr_step (hf : Measurable f) (k : ℕ) : τ.nincr f (step k) ≤ ENNReal.ofReal (step k) * τ.energy f ^ (1 / 2 : ℝ) := by
  have h1 : τ.nincr f (step k) ^ 2 ≤ (ENNReal.ofReal (step k) * τ.energy f ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, τ.nincr_sq hf, ← ENNReal.ofReal_pow (step_pos k).le]
    have e : (τ.energy f ^ (1 / 2 : ℝ)) ^ 2 = τ.energy f := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp
    rw [e]
    have h2 := τ.quot_le_energy f k
    unfold quot at h2
    have h3 : ENNReal.ofReal (step k ^ 2) * 4 ^ k = 1 := by
      rw [show (4 : ℝ≥0∞) ^ k = ENNReal.ofReal (4 ^ k) by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm, step_sq_mul, ENNReal.ofReal_one]
    calc τ.incr f (step k) = ENNReal.ofReal (step k ^ 2) * 4 ^ k * τ.incr f (step k) := by rw [h3, one_mul]
      _ = ENNReal.ofReal (step k ^ 2) * (4 ^ k * τ.incr f (step k)) := mul_assoc _ _ _
      _ ≤ _ := by gcongr
  exact (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 h1

lemma nincr_nat (hf : Measurable f) (k m : ℕ) :
    τ.nincr f (m * step k) ≤ ENNReal.ofReal (m * step k) * τ.energy f ^ (1 / 2 : ℝ) := by
  induction m with
  | zero => simp [nincr_zero]
  | succ m ih =>
    have e : ((m + 1 : ℕ) : ℝ) * step k = m * step k + step k := by push_cast; ring
    rw [e, ENNReal.ofReal_add (by have := (step_pos k).le; positivity) (step_pos k).le, add_mul]
    exact (τ.nincr_add hf _ _).trans (add_le_add ih (τ.nincr_step hf k))

/-- The increments at all the real steps. -/
theorem nincr_le (hf : Measurable f) (hc : Tendsto (τ.nincr f) (𝓝 0) (𝓝 0)) (t : ℝ) :
    τ.nincr f t ≤ ENNReal.ofReal |t| * τ.energy f ^ (1 / 2 : ℝ) := by
  wlog ht : 0 ≤ t with H
  · have := H τ hf hc (-t) (by linarith)
    rwa [τ.nincr_neg hf, abs_neg] at this
  rw [abs_of_nonneg ht]
  let s : ℕ → ℝ := fun k => ⌊t / step k⌋₊ * step k
  have hs1 : ∀ k, s k ≤ t := fun k => by
    have := Nat.floor_le (div_nonneg ht (step_pos k).le)
    exact (le_div_iff₀ (step_pos k)).1 this
  have hs2 : ∀ k, t - step k ≤ s k := fun k => by
    have := (Nat.lt_floor_add_one (t / step k)).le
    rw [div_le_iff₀ (step_pos k), add_mul, one_mul] at this
    show _ ≤ (⌊t / step k⌋₊ : ℝ) * step k
    linarith
  have hlim : Tendsto (fun k => t - s k) atTop (𝓝 0) :=
    squeeze_zero (fun k => by linarith [hs1 k]) (fun k => by linarith [hs2 k]) tendsto_step
  have h1 : ∀ k, τ.nincr f t ≤ ENNReal.ofReal t * τ.energy f ^ (1 / 2 : ℝ) + τ.nincr f (t - s k) := fun k => by
    calc τ.nincr f t = τ.nincr f (s k + (t - s k)) := by congr 1; ring
      _ ≤ τ.nincr f (s k) + τ.nincr f (t - s k) := τ.nincr_add hf _ _
      _ ≤ ENNReal.ofReal (s k) * τ.energy f ^ (1 / 2 : ℝ) + τ.nincr f (t - s k) := by
          gcongr; exact τ.nincr_nat hf k _
      _ ≤ _ := by gcongr; exact hs1 k
  have h2 := (tendsto_const_nhds (x := ENNReal.ofReal t * τ.energy f ^ (1 / 2 : ℝ))).add (hc.comp hlim)
  rw [add_zero] at h2
  exact ge_of_tendsto' h2 h1

end Flow

lemma memLp_two_of {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {g : Z → ℂ} (hg : Measurable g)
    (h : ∫⁻ z, ‖g z‖ₑ ^ 2 ∂ν ≠ ∞) : MemLp g 2 ν := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  have h1 := Flow.eLpNorm_two_sq (μ := ν) hg.aestronglyMeasurable
  by_contra hcon
  rw [not_lt_top_iff.1 hcon] at h1
  exact h (by rw [← h1]; simp)

lemma lintegral_sq_of_memLp {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {g : Z → ℂ} (hg : MemLp g 2 ν) :
    ∫⁻ z, ‖g z‖ₑ ^ 2 ∂ν ≠ ∞ := by
  rw [← Flow.eLpNorm_two_sq hg.aestronglyMeasurable]
  exact ENNReal.pow_ne_top ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1 hg).ne

/-! ### Translations of a finite-dimensional space -/

section vec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (ν : Measure E) [ν.IsAddHaarMeasure]

/-- The translations in the direction `v`. -/
def vecFlow (v : E) : Flow E ν where
  act t x := x + t • v
  act_zero x := by simp
  act_add s t x := by rw [add_smul]; abel
  mp t := measurePreserving_add_right ν _

/-- Continuity of the translations in `L²(E)`. -/
lemma tendsto_shift_L2 {g : E → ℂ} (hg : MemLp g 2 ν) {v : ℕ → E} (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => g (x + v j) - g x) 2 ν) atTop (𝓝 0) := by
  let G : E → C(E, E) := fun h => ⟨fun x => x + h, by fun_prop⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _ (by
    show Continuous fun p : E × E => p.2 + p.1
    fun_prop)
  have hmp : ∀ h, MeasurePreserving (G h) ν ν := fun h => measurePreserving_add_right ν h
  have h1 := Filter.Tendsto.compMeasurePreservingLp (E := ℂ) (p := 2) (μ := ν) (ν := ν) (f := fun _ : ℕ => hg.toLp g) (f₀ := hg.toLp g)
    (g := fun j => G (v j)) (g₀ := G 0) tendsto_const_nhds ((hG.tendsto 0).comp hv) (fun j => hmp _) (hmp 0) (by norm_num)
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h1
  refine h2.congr fun j => ?_
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (hg.toLp g) (hmp (v j)), Lp.coeFn_compMeasurePreserving (hg.toLp g) (hmp 0),
    (hmp (v j)).quasiMeasurePreserving.ae hg.coeFn_toLp, (hmp 0).quasiMeasurePreserving.ae hg.coeFn_toLp] with x a1 a2 a3 a4
  rw [Pi.sub_apply, a1, a2, Function.comp_apply, Function.comp_apply, a3, a4]
  show g (x + v j) - g (x + 0) = _
  rw [add_zero]

variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]

/-- Continuity of the translations in `L²(Y × E)`. -/
lemma tendsto_nincr_vec {f : Y × E → ℂ} (hf : Measurable f) (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞) (v : E) :
    Tendsto (((vecFlow ν v).prodRight μ).nincr f) (𝓝 0) (𝓝 0) := by
  rw [tendsto_iff_seq_tendsto]
  intro t ht
  have hm : Measurable fun x : Y × E => ‖f x‖ₑ ^ 2 := hf.eNorm.pow_const 2
  set G : Y → ℝ≥0∞ := fun y => ∫⁻ x, ‖f (y, x)‖ₑ ^ 2 ∂ν with hG
  have hGm : Measurable G := hm.lintegral_prod_right'
  have hGi : ∫⁻ y, G y ∂μ ≠ ∞ := by rwa [lintegral_prod _ hm.aemeasurable] at hf2
  have hGf : ∀ᵐ y ∂μ, G y < ∞ := ae_lt_top hGm hGi
  let F : ℕ → Y → ℝ≥0∞ := fun j y => ∫⁻ x, ‖f (y, x + t j • v) - f (y, x)‖ₑ ^ 2 ∂ν
  have hdm : ∀ j, Measurable fun z : Y × E => ‖f (z.1, z.2 + t j • v) - f z‖ₑ ^ 2 := fun j =>
    ((hf.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hf).eNorm.pow_const 2
  have hFm : ∀ j, Measurable (F j) := fun j => (hdm j).lintegral_prod_right'
  have hsq : ∀ j, ((vecFlow ν v).prodRight μ).nincr f (t j) ^ 2 = ∫⁻ y, F j y ∂μ := fun j => by
    rw [Flow.nincr_sq _ hf]
    unfold Flow.incr
    exact lintegral_prod _ (hdm j).aemeasurable
  have hb : ∀ j, ∀ᵐ y ∂μ, F j y ≤ 4 * G y := fun j => Eventually.of_forall fun y => by
    have hy : Measurable fun x => ‖f (y, x)‖ₑ ^ 2 := hm.comp measurable_prodMk_left
    have e1 : ∫⁻ x, ‖f (y, x + t j • v)‖ₑ ^ 2 ∂ν = G y :=
      lintegral_add_right_eq_self (μ := ν) (fun x => ‖f (y, x)‖ₑ ^ 2) (t j • v)
    calc F j y ≤ ∫⁻ x, 2 * (‖f (y, x + t j • v)‖ₑ ^ 2 + ‖f (y, x)‖ₑ ^ 2) ∂ν := by
          refine lintegral_mono fun x => ?_
          have := Flow.enorm_add_sq_le (f (y, x + t j • v)) (-f (y, x))
          rwa [← sub_eq_add_neg, eNorm_neg] at this
      _ = 4 * G y := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ hy, e1, ← two_mul, ← mul_assoc]; norm_num
  have hl : ∀ᵐ y ∂μ, Tendsto (fun j => F j y) atTop (𝓝 0) := by
    filter_upwards [hGf] with y hy
    have hym : Measurable fun x => f (y, x) := hf.comp measurable_prodMk_left
    have hmem : MemLp (fun x => f (y, x)) 2 ν := memLp_two_of hym hy.ne
    have h1 := tendsto_shift_L2 ν hmem (v := fun j => t j • v) (by simpa using ht.smul_const v)
    have h2 := ENNReal.Tendsto.pow (n := 2) h1
    rw [zero_pow two_ne_zero] at h2
    refine h2.congr fun j => ?_
    exact Flow.eLpNorm_two_sq (((hym.comp (measurable_id.add_const _)).sub hym).aestronglyMeasurable)
  have h3 := tendsto_lintegral_of_dominated_convergence (fun y => 4 * G y) hFm hb
    (by rw [lintegral_const_mul _ hGm]; exact ENNReal.mul_ne_top (by norm_num) hGi) hl
  rw [lintegral_zero] at h3
  have h4 : Tendsto (fun j => (((vecFlow ν v).prodRight μ).nincr f (t j) ^ 2) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simp_rw [hsq]
    have := h3.ennrpow_const (1 / 2 : ℝ)
    simpa using this
  refine h4.congr fun j => ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp

/-- The increments in `L²(Y × E)`. -/
theorem nincr_vec_le {f : Y × E → ℂ} (hf : Measurable f) (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞) (v : E) (t : ℝ) :
    ((vecFlow ν v).prodRight μ).nincr f t
      ≤ ENNReal.ofReal |t| * ((vecFlow ν v).prodRight μ).energy f ^ (1 / 2 : ℝ) :=
  Flow.nincr_le _ hf (tendsto_nincr_vec ν μ hf hf2 v) t

/-- Increments in all the directions. -/
theorem shift_le {f : Y × E → ℂ} (hf : Measurable f) (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞) {A : Type*} (S : Finset A)
    (v : A → E) (t : A → ℝ) :
    eLpNorm (fun z : Y × E => f (z.1, z.2 + ∑ a ∈ S, t a • v a) - f z) 2 (μ.prod ν)
      ≤ ∑ a ∈ S, ENNReal.ofReal |t a| * ((vecFlow ν (v a)).prodRight μ).energy f ^ (1 / 2 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha (f := fun a => ENNReal.ofReal |t a| * ((vecFlow ν (v a)).prodRight μ).energy f ^ (1 / 2 : ℝ))]
    set h := ∑ a ∈ S, t a • v a with hh
    set τ := (vecFlow ν (v a)).prodRight μ with hτ
    have e1 : (fun z : Y × E => f (z.1, z.2 + ∑ b ∈ insert a S, t b • v b) - f z)
        = (fun z => f ((τ.act (t a) z).1, (τ.act (t a) z).2 + h) - f (τ.act (t a) z)) + fun z => f (τ.act (t a) z) - f z := by
      ext1 z
      rw [Finset.sum_insert ha, Pi.add_apply, sub_add_sub_cancel]
      show _ = f (z.1, z.2 + t a • v a + h) - f z
      rw [add_assoc]
    have m1 : Measurable fun z : Y × E => f (z.1, z.2 + h) - f z :=
      (hf.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hf
    rw [e1]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [add_comm]
    refine add_le_add (nincr_vec_le ν μ hf hf2 (v a) (t a)) ?_
    refine le_trans (le_of_eq ?_) ih
    exact eLpNorm_comp_measurePreserving (g := fun z : Y × E => f (z.1, z.2 + h) - f z) m1.aestronglyMeasurable (τ.mp (t a))

end vec

end GCOT
