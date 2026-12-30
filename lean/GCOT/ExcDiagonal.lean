import GCOT.ExcFermi
import GCOT.DiagBound

/-!
# The upper bound on the excess (`thm:exc_diagonal`)

We average the removal and insertion inequality over the system in which the particle is inserted, as for the diagonal estimate. The
interaction of a particle with its companions and `ħ²` times the excess are together bounded by the same constant.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-! ### The removal and insertion inequality at a constant scale -/

theorem excBound_fermion_const [NeZero q] {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) {r : ℝ} (hr : 0 < r) : Γ.ExcBound ħ w (fun _ => r) (4 * lam1 d) := by
  intro S K α hα hs hv
  have := Γ.isFinite_ilaw (K := K) S h.dens_fin
  set I := ∫⁻ x, ENNReal.ofReal (α x ^ 2 / r ^ 2) ∂(Γ.ilaw S K) with hI
  have hmI : Measurable fun x => ENNReal.ofReal (α x ^ 2 / r ^ 2) :=
    ((hα.continuous.measurable.pow_const 2).div_const _).ennreal_ofReal
  have hIfin : I ≠ ∞ := by
    obtain ⟨M, hM⟩ := hα.2
    have h1 : I ≤ ENNReal.ofReal (M ^ 2 / r ^ 2) * (Γ.ilaw S K) univ := by
      rw [hI, ← lintegral_const]
      refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
      have : α x ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
      gcongr
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
  have key : ∀ χ : {χ : X d → ℝ // DirBall χ}, _ := fun χ =>
    (locFam_const χ.2 hr).excBound hħ hw hwe h S K α hα hs hv
  have hm : Measurable fun x => gradSqP α x := measurable_gradSqP hα.continuous
  have e : ∀ c : ℝ≥0∞, ∫⁻ x, gradSqP α x + c * ENNReal.ofReal (α x ^ 2 / r ^ 2) ∂(Γ.ilaw S K) = (∫⁻ x, gradSqP α x ∂(Γ.ilaw S K)) + c * I := by
    intro c
    rw [lintegral_add_left hm, lintegral_const_mul _ hmI]
  simp only [e] at key ⊢
  have e1 : 4 * lam1 d * I = ⨅ χ : {χ : X d → ℝ // DirBall χ}, 4 * (∫⁻ v, gradSq χ.1 v) * I := by
    unfold lam1
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
    rcases eq_or_ne I 0 with h0 | h0
    · simp [h0]
    · rw [ENNReal.iInf_mul_of_ne h0 hIfin]
  rw [e1, ENNReal.add_iInf, ENNReal.mul_iInf' (by simp) (fun _ => inferInstance), ENNReal.iInf_add]
  exact le_iInf key

/-- **Removal and insertion of a particle** (`lem:exc_transfer`) at a constant scale `r`, with `b = 0` for bosons and `b = 4λ₁(B₁)` for
fermions. -/
theorem excBound_const [NeZero q] {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {Γ : GC d q s} (h : Γ.IsMinimizer ħ w) {r : ℝ} (hr : 0 < r) : Γ.ExcBound ħ w (fun _ => r) (s.bC d) := by
  cases s
  · exact excBound_boson hħ hw hwe h _
  · exact excBound_fermion_const hħ hw hwe h hr

/-! ### Averaging over the system -/

/-- Summation over the sectors of the system. -/
lemma GC.tsum_ilaw (Γ : GC d q s) (S : Finset ℕ) (hd : Γ.dens univ ≠ ∞) {H : ∀ K, (Fin 1 ⊕ Fin K → X d) → ℝ≥0∞}
    (hH : ∀ K, Measurable (H K)) :
    ∑' K, ∫⁻ x, H K x ∂(Γ.ilaw S K) = ∫⁻ x, ∫⁻ a : Cfg d, H a.1 (atP x a.2) ∂Γ.glaw ∂(Γ.res S).dens := by
  have h1 : ∀ K, Measurable fun p : X d × (Fin K → X d) => H K (atP p.1 p.2) := fun K =>
    ((hH K).comp measurable_atP).comp measurable_swap
  simp_rw [fun K => Γ.lintegral_ilaw S hd (hH K)]
  rw [← lintegral_tsum fun K => (h1 K).lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun x => ?_
  have h2 : Measurable fun a : Cfg d => H a.1 (atP x a.2) := measurable_of_mk fun K =>
    (h1 K).comp measurable_prodMk_left
  exact (Γ.lintegral_glaw h2).symm

lemma GC.res_dens_ac (Γ : GC d q s) (S : Finset ℕ) (hd : Γ.dens univ ≠ ∞) : (Γ.res S).dens ≪ volume := by
  rw [(Γ.res S).dens_eq (Γ.res_dens_ne_top S hd)]
  exact withDensity_absolutelyContinuous _ _

namespace GC.Scale

variable {Γ : GC d q s} {ℓ : X d → ℝ} {m κ : ℝ} {L : ℝ≥0}

/-- The amplitude `χ(x) b(x, Y)` of the insertion. -/
noncomputable def _root_.GCOT.GC.insA (Γ : GC d q s) (ℓ : X d → ℝ) (χ : X d → ℝ) (K : ℕ) : (Fin 1 ⊕ Fin K → X d) → ℝ :=
  Γ.ampl ℓ (fun x : Fin 1 → X d => χ (x 0)) 0 K

lemma insA_atP (χ : X d → ℝ) (K : ℕ) (x : X d) (Y : Fin K → X d) : Γ.insA ℓ χ K (atP x Y) = χ x * Γ.bn ℓ x Y := rfl

section ins

variable (h : Γ.Scale ℓ m κ L) {χ : X d → ℝ} (hχ : BL χ)
include h hχ

lemma bl_weight : BL fun x : Fin 1 → X d => χ (x 0) := hχ.comp (LipschitzWith.eval 0)

lemma bl_insA (K : ℕ) : BL (Γ.insA ℓ χ K) := h.bl_ampl (h.bl_weight hχ) (0 : Fin 1) K

lemma insA_symm (K : ℕ) (σ : Equiv.Perm (Fin K)) (x : Fin 1 ⊕ Fin K → X d) :
    Γ.insA ℓ χ K (x ∘ Equiv.Perm.sumCongr 1 σ) = Γ.insA ℓ χ K x :=
  equivar_ampl (Γ := Γ) (ℓ := ℓ) (N := 1) (G := fun _ x => χ (x 0))
    (fun π _ x => congrArg (fun j => χ (x j)) (Subsingleton.elim (π 0) 0)) K 1 σ 0 x

lemma insA_sq_meas (K : ℕ) : Measurable fun x => ENNReal.ofReal (Γ.insA ℓ χ K x ^ 2) :=
  ((h.bl_insA hχ K).continuous.measurable.pow_const 2).ennreal_ofReal

lemma insA_avg (x : X d) :
    ∫⁻ a : Cfg d, ENNReal.ofReal (Γ.insA ℓ χ a.1 (atP x a.2) ^ 2) ∂Γ.glaw = ENNReal.ofReal (χ x ^ 2) :=
  h.norm_ampl (G := fun x : Fin 1 → X d => χ (x 0)) 0 fun _ => x

lemma insA_avg_meas (x : X d) : Measurable fun a : Cfg d => ENNReal.ofReal (Γ.insA ℓ χ a.1 (atP x a.2) ^ 2) :=
  h.measurable_ampl_join (G := fun x : Fin 1 → X d => χ (x 0)) 0 fun _ => x

lemma insA_int_meas (K : ℕ) :
    Measurable fun x => ∫⁻ Y, ENNReal.ofReal (Γ.insA ℓ χ K (atP x Y) ^ 2) ∂(Γ K).plaw := by
  have m0 := h.insA_sq_meas hχ K
  generalize Γ.insA ℓ χ K = α at m0 ⊢
  have : Measurable fun p : X d × (Fin K → X d) => ENNReal.ofReal (α (atP p.1 p.2) ^ 2) :=
    (m0.comp measurable_atP).comp measurable_swap
  exact this.lintegral_prod_right'

lemma insA_tsum (x : X d) :
    ∑' K, ∫⁻ Y, ENNReal.ofReal (Γ.insA ℓ χ K (atP x Y) ^ 2) ∂(Γ K).plaw = ENNReal.ofReal (χ x ^ 2) := by
  have h1 := Γ.lintegral_glaw (F := fun a : Cfg d => ENNReal.ofReal (Γ.insA ℓ χ a.1 (atP x a.2) ^ 2)) (h.insA_avg_meas hχ x)
  exact h1.symm.trans (h.insA_avg hχ x)

/-- The average of the left side. -/
lemma insA_left {w : X d → ℝ≥0∞} (hw : Measurable w) (S : Finset ℕ) (E : ℝ≥0∞) :
    ∑' K, (E * (∫⁻ x, (∫⁻ Y, ENNReal.ofReal (Γ.insA ℓ χ K (atP x Y) ^ 2) ∂(Γ K).plaw) * (Γ.res S).theta x)
        + ∑ n ∈ S, ∑ i, ∫⁻ x, (∫⁻ Y, ENNReal.ofReal (Γ.insA ℓ χ K (atP (x i) Y) ^ 2) ∂(Γ K).plaw)
          * selfP w i x ∂(Γ n).plaw)
      = E * (∫⁻ x, ENNReal.ofReal (χ x ^ 2) * (Γ.res S).theta x)
        + ∑ n ∈ S, ∫⁻ p, ENNReal.ofReal (χ p.1 ^ 2) * w (p.1 - p.2) ∂(Γ n).pair := by
  have hχm : Measurable fun x => ENNReal.ofReal (χ x ^ 2) := (hχ.continuous.measurable.pow_const 2).ennreal_ofReal
  have hA := h.insA_tsum hχ
  have hAm := h.insA_int_meas hχ
  have hl1 : ∑' K, ∫⁻ x, (∫⁻ Y, ENNReal.ofReal (Γ.insA ℓ χ K (atP x Y) ^ 2) ∂(Γ K).plaw) * (Γ.res S).theta x
      = ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * (Γ.res S).theta x := by
    rw [← lintegral_tsum fun K => ((hAm K).fun_mul (Γ.res S).measurable_theta).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.tsum_mul_right, hA]
  have hl2 : ∀ n (i : Fin n), ∑' K, ∫⁻ x, (∫⁻ Y, ENNReal.ofReal (Γ.insA ℓ χ K (atP (x i) Y) ^ 2) ∂(Γ K).plaw)
        * selfP w i x ∂(Γ n).plaw = ∫⁻ x, ENNReal.ofReal (χ (x i) ^ 2) * selfP w i x ∂(Γ n).plaw := by
    intro n i
    have hm : ∀ K, Measurable fun x : Fin n → X d =>
        (∫⁻ Y, ENNReal.ofReal (Γ.insA ℓ χ K (atP (x i) Y) ^ 2) ∂(Γ K).plaw) * selfP w i x := fun K =>
      ((hAm K).comp (measurable_pi_apply i)).mul (measurable_selfP hw i)
    rw [← lintegral_tsum fun K => (hm K).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.tsum_mul_right, hA]
  have hl3 : ∀ n, ∑ i : Fin n, ∫⁻ x, ENNReal.ofReal (χ (x i) ^ 2) * selfP w i x ∂(Γ n).plaw
      = ∫⁻ p, ENNReal.ofReal (χ p.1 ^ 2) * w (p.1 - p.2) ∂(Γ n).pair := by
    intro n
    have hm : Measurable fun p : X d × X d => ENNReal.ofReal (χ p.1 ^ 2) * w (p.1 - p.2) :=
      (hχm.comp measurable_fst).mul (hw.comp (measurable_fst.sub measurable_snd))
    rw [← (Γ n).lintegral_plaw_pair hm]
    unfold selfP
    simp_rw [Finset.mul_sum]
  have hfin : ∀ g : ℕ → ℕ → ℝ≥0∞, ∑' K, ∑ n ∈ S, g K n = ∑ n ∈ S, ∑' K, g K n := fun g =>
    Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
  have hfin' : ∀ (n : ℕ) (g : ℕ → Fin n → ℝ≥0∞), ∑' K, ∑ i, g K i = ∑ i, ∑' K, g K i := fun n g =>
    Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
  rw [tsum_add, ENNReal.tsum_mul_left, hl1, hfin]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hfin', ← hl3]
  exact Finset.sum_congr rfl fun i _ => hl2 n i

lemma insA_mut_meas {w : X d → ℝ≥0∞} (hw : Measurable w) (K : ℕ) : Measurable fun x : Fin 1 ⊕ Fin K → X d =>
      ENNReal.ofReal (Γ.insA ℓ χ K x ^ 2) * mutP w (x (Sum.inl 0)) (x ∘ Sum.inr) :=
  (h.insA_sq_meas hχ K).mul ((measurable_mutP (K := K) hw).comp
    (f := fun x : Fin 1 ⊕ Fin K → X d => (x (Sum.inl 0), x ∘ Sum.inr)) (by fun_prop))

/-- The average of the interaction. -/
lemma insA_right {w : X d → ℝ≥0∞} (hw : Measurable w) (hd : Γ.dens univ ≠ ∞) (S : Finset ℕ) :
    ∑' K, ∫⁻ x, ENNReal.ofReal (Γ.insA ℓ χ K x ^ 2) * mutP w (x (Sum.inl 0)) (x ∘ Sum.inr) ∂(Γ.ilaw S K)
      ≤ ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * (ENNReal.ofReal ((1 - κ)⁻¹) * (supW w (ℓ x) * Γ.dens Set.univ))
          ∂(Γ.res S).dens := by
  rw [Γ.tsum_ilaw S hd (h.insA_mut_meas hχ hw)]
  refine lintegral_mono fun x => ?_
  have e : ∀ a : Cfg d, ENNReal.ofReal (Γ.insA ℓ χ a.1 (atP x a.2) ^ 2) * mutP w (atP x a.2 (Sum.inl 0)) (atP x a.2 ∘ Sum.inr)
      = ENNReal.ofReal (χ x ^ 2) * (ENNReal.ofReal (Γ.bn ℓ x a.2 ^ 2) * mutP w x a.2) := by
    intro a
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]; rfl
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (h.lintegral_mutP_le w x) _

/-- The average of the gradient. -/
lemma insA_grad (hd : Γ.dens univ ≠ ∞) (S : Finset ℕ) (b : ℝ≥0∞) :
    ∑' K, ∫⁻ x, gradSqP (Γ.insA ℓ χ K) x
        + b * ENNReal.ofReal (Γ.insA ℓ χ K x ^ 2 / ℓ (x (Sum.inl 0)) ^ 2) ∂(Γ.ilaw S K)
      ≤ ∫⁻ x, gradSq χ x + ENNReal.ofReal (χ x ^ 2) *
        (ENNReal.ofReal ((1 + (1 + 4 * L) ^ 2) * κ / ((1 - κ) * ℓ x ^ 2)) + b * ENNReal.ofReal (1 / ℓ x ^ 2))
          ∂(Γ.res S).dens := by
  have hℓm : Measurable ℓ := h.lip.continuous.measurable
  have m3 : ∀ K, Measurable fun x : Fin 1 ⊕ Fin K → X d => gradSqP (Γ.insA ℓ χ K) x
      + b * ENNReal.ofReal (Γ.insA ℓ χ K x ^ 2 / ℓ (x (Sum.inl 0)) ^ 2) := fun K => by
    have a1 : Measurable fun x : Fin 1 ⊕ Fin K → X d => ℓ (x (Sum.inl 0)) ^ 2 := by fun_prop
    exact (measurable_gradSqP (h.bl_insA hχ K).continuous).add
      ((((h.bl_insA hχ K).continuous.measurable.pow_const 2).div a1).ennreal_ofReal.const_mul b)
  rw [Γ.tsum_ilaw S hd m3]
  refine lintegral_mono_ae ?_
  have h1 : ∀ᵐ x : X d, ∫⁻ a : Cfg d, gradSqP (Γ.insA ℓ χ a.1) (atP x a.2) ∂Γ.glaw
      ≤ gradSq χ x + ENNReal.ofReal (χ x ^ 2) * ENNReal.ofReal ((1 + (1 + 4 * L) ^ 2) * κ / ((1 - κ) * ℓ x ^ 2)) := by
    have h2 := h.avg_grad (h.bl_weight hχ) (0 : Fin 1)
    have h3 := ((measurePreserving_funUnique (volume : Measure (X d)) (Fin 1)).symm
      (MeasurableEquiv.funUnique (Fin 1) (X d))).quasiMeasurePreserving.ae h2
    filter_upwards [h3] with x hx
    have e : (MeasurableEquiv.funUnique (Fin 1) (X d)).symm x = fun _ => x := rfl
    rw [e, gradSqP_one] at hx
    exact hx
  filter_upwards [(Γ.res_dens_ac S hd).ae_le h1] with x hx
  have e : ∀ a : Cfg d, b * ENNReal.ofReal (Γ.insA ℓ χ a.1 (atP x a.2) ^ 2 / ℓ (atP x a.2 (Sum.inl 0)) ^ 2)
      = b * ENNReal.ofReal (1 / ℓ x ^ 2) * ENNReal.ofReal (Γ.insA ℓ χ a.1 (atP x a.2) ^ 2) := by
    intro a
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    show _ / ℓ x ^ 2 = 1 / ℓ x ^ 2 * _
    rw [one_div, inv_mul_eq_div]
  simp_rw [e]
  rw [lintegral_add_right _ ((h.insA_avg_meas hχ x).const_mul _),
    lintegral_const_mul _ (h.insA_avg_meas hχ x), h.insA_avg hχ]
  calc _ ≤ _ := add_le_add_left hx _
    _ = _ := by ring

/-- **The weighted bound on the excess in finitely many sectors**, for a variable length `ℓ(x)`. -/
theorem exc_diagonal (hd : Γ.dens univ ≠ ∞) {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w) {b : ℝ≥0∞}
    (hT : Γ.ExcBound ħ w ℓ b) (S : Finset ℕ) :
    ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, ENNReal.ofReal (χ x ^ 2) * (Γ.res S).theta x)
        + ∑ n ∈ S, ∫⁻ p, ENNReal.ofReal (χ p.1 ^ 2) * w (p.1 - p.2) ∂(Γ n).pair
      ≤ ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.diagB ħ w ℓ κ L b x + ENNReal.ofReal (ħ ^ 2) * gradSq χ x ∂(Γ.res S).dens := by
  rw [← h.insA_left hχ hw S]
  have key := tsum_le_tsum fun K => hT S K (Γ.insA ℓ χ K) (h.bl_insA hχ K) (h.insA_symm hχ K)
    fun x k hx => h.ampl_eq_zero (fun x : Fin 1 → X d => χ (x 0)) 0 hx
  refine key.trans ?_
  rw [tsum_add, ENNReal.tsum_mul_left]
  refine (add_le_add (mul_le_mul_right (h.insA_grad hχ hd S b) _) (h.insA_right hχ hw hd S)).trans (le_of_eq ?_)
  have hℓm : Measurable ℓ := h.lip.continuous.measurable
  have mW : Measurable fun x : X d => supW w (ℓ x) := (supW_anti w).measurable.comp hℓm
  have mχ : Measurable χ := hχ.continuous.measurable
  have m1 : Measurable fun x => ENNReal.ofReal (χ x ^ 2) * (ENNReal.ofReal ((1 - κ)⁻¹) * (supW w (ℓ x) * Γ.dens Set.univ)) := by
    fun_prop
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right _ m1]
  refine lintegral_congr fun x => ?_
  unfold GC.diagB
  ring

end ins

end GC.Scale

end GCOT
