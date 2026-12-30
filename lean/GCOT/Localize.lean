import GCOT.Split

/-!
# The partition of unity of the exchange

For a Lipschitz function `θ`, a particle of the first system located at `x` is selected with the
amplitude `cos θ(x)` and rejected with the amplitude `sin θ(x)`; for the second system the roles are
exchanged. This gives a partition of unity `∑_S G_S² = 1` indexed by the sets `S` of particles.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### Products over a set of particles and its complement -/

section loc

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]

/-- `∏_{i ∈ S} aᵢ ∏_{i ∉ S} bᵢ`. -/
def loc (S : Finset ι) (a b : ι → R) : R := (∏ i ∈ S, a i) * ∏ i ∈ Sᶜ, b i

lemma sum_loc (a b : ι → R) : ∑ S, loc S a b = ∏ i, (a i + b i) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  rfl

lemma loc_compl (S : Finset ι) (a b : ι → R) : loc Sᶜ a b = loc S b a := by
  unfold loc; rw [compl_compl, mul_comm]

lemma loc_pow (S : Finset ι) (a b : ι → R) (n : ℕ) :
    loc S a b ^ n = loc S (fun i => a i ^ n) (fun i => b i ^ n) := by
  unfold loc; rw [mul_pow, Finset.prod_pow, Finset.prod_pow]

lemma sum_loc_mem (a b : ι → R) (hab : ∀ i, a i + b i = 1) {i j : ι} (hij : i ≠ j) :
    ∑ S, loc S a b * (if i ∈ S ∧ j ∈ S then 1 else 0) = a i * a j := by
  have h : ∀ S, loc S a b * (if i ∈ S ∧ j ∈ S then 1 else 0)
      = loc S a (fun k => if k = i ∨ k = j then 0 else b k) := by
    intro S
    unfold loc
    by_cases h1 : i ∈ S ∧ j ∈ S
    · rw [ite_eq_left h1, mul_one]; congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' : ¬ (k = i ∨ k = j) := by
        rintro (rfl | rfl)
        · exact (Finset.mem_compl.1 hk) h1.1
        · exact (Finset.mem_compl.1 hk) h1.2
      simp [hk']
    · rw [ite_eq_right h1, mul_zero]
      have : ∃ k ∈ Sᶜ, k = i ∨ k = j := by
        by_cases h2 : i ∈ S
        · exact ⟨j, Finset.mem_compl.2 fun h3 => h1 ⟨h2, h3⟩, Or.inr rfl⟩
        · exact ⟨i, Finset.mem_compl.2 h2, Or.inl rfl⟩
      obtain ⟨k, hk, hk2⟩ := this
      have hz : ∏ k ∈ Sᶜ, (if k = i ∨ k = j then 0 else b k) = 0 :=
        Finset.prod_eq_zero hk (by simp [hk2])
      rw [hz, mul_zero]
  simp_rw [h]
  rw [sum_loc, Finset.prod_eq_mul i j hij]
  · simp
  · intro k _ hk; simp [hk.1, hk.2, hab]
  · simp
  · simp

lemma sum_loc_not_mem (a b : ι → R) (hab : ∀ i, a i + b i = 1) {i j : ι} (hij : i ≠ j) :
    ∑ S, loc S a b * (if i ∈ Sᶜ ∧ j ∈ Sᶜ then 1 else 0) = b i * b j := by
  rw [← sum_loc_mem b a (fun i => by rw [add_comm]; exact hab i) hij]
  refine Fintype.sum_bijective compl compl_bijective _ _ fun S => ?_
  rw [loc_compl]

lemma loc_update (S : Finset ι) (a b : ι → R) (i : ι) (u v : R) :
    loc S (Function.update a i u) (Function.update b i v)
      = (if i ∈ S then u else v) * ((∏ k ∈ S.erase i, a k) * ∏ k ∈ Sᶜ.erase i, b k) := by
  have h1 : ∀ (T : Finset ι) (f : ι → R) (x : R), i ∉ T →
      ∏ k ∈ T, Function.update f i x k = ∏ k ∈ T, f k := by
    intro T f x hT
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne]; rintro rfl; exact hT hk
  unfold loc
  by_cases h : i ∈ S
  · have h2 : i ∉ Sᶜ := by simp [h]
    rw [ite_eq_left h, h1 _ _ _ h2, Finset.erase_eq_of_notMem h2, ← Finset.mul_prod_erase S _ h,
      h1 _ _ _ (Finset.notMem_erase i S), Function.update_self, mul_assoc]
  · have h2 : i ∈ Sᶜ := by simp [h]
    rw [ite_eq_right h, h1 _ _ _ h, Finset.erase_eq_of_notMem h, ← Finset.mul_prod_erase Sᶜ _ h2,
      h1 _ _ _ (Finset.notMem_erase i Sᶜ), Function.update_self]
    ring

end loc

lemma loc_update_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (a b : ι → ℝ) (i : ι)
    (u v u' v' : ℝ) :
    loc S (Function.update a i u) (Function.update b i v)
      - loc S (Function.update a i u') (Function.update b i v')
      = loc S (Function.update a i (u - u')) (Function.update b i (v - v')) := by
  simp_rw [loc_update]; split_ifs <;> ring

/-! ### The amplitudes -/

/-- Amplitude for being selected; `σ = true` for the first system. -/
noncomputable def ampA (σ : Bool) (t : ℝ) : ℝ := if σ then Real.cos t else Real.sin t

/-- Amplitude for being rejected. -/
noncomputable def ampB (σ : Bool) (t : ℝ) : ℝ := if σ then Real.sin t else Real.cos t

lemma amp_sq (σ : Bool) (t : ℝ) : ampA σ t ^ 2 + ampB σ t ^ 2 = 1 := by
  cases σ <;> simp [ampA, ampB]

lemma amp_sub_sq_le (σ : Bool) (t u : ℝ) :
    (ampA σ t - ampA σ u) ^ 2 + (ampB σ t - ampB σ u) ^ 2 ≤ (t - u) ^ 2 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t - u)
  rw [Real.cos_sub] at h1
  have h2 := Real.sin_sq_add_cos_sq t
  have h3 := Real.sin_sq_add_cos_sq u
  cases σ <;> simp only [ampA, ampB] <;> norm_num <;> nlinarith

lemma measurable_ampA (σ : Bool) : Measurable (ampA σ) := by
  cases σ
  · have : ampA false = Real.sin := by ext t; simp [ampA]
    rw [this]; exact Real.measurable_sin
  · have : ampA true = Real.cos := by ext t; simp [ampA]
    rw [this]; exact Real.measurable_cos

lemma measurable_ampB (σ : Bool) : Measurable (ampB σ) := by
  cases σ
  · have : ampB false = Real.cos := by ext t; simp [ampB]
    rw [this]; exact Real.measurable_cos
  · have : ampB true = Real.sin := by ext t; simp [ampB]
    rw [this]; exact Real.measurable_sin

section part

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The partition of unity. -/
noncomputable def partU (σ : ι → Bool) (θ : X d → ℝ) (S : Finset ι) (z : ι → Pt d q) : ℝ :=
  loc S (fun i => ampA (σ i) (θ (z i).1)) (fun i => ampB (σ i) (θ (z i).1))

variable (σ : ι → Bool) {θ : X d → ℝ}

lemma sum_partU_sq (z : ι → Pt d q) : ∑ S, partU σ θ S z ^ 2 = 1 := by
  unfold partU
  simp_rw [loc_pow]
  rw [sum_loc]
  simp [amp_sq]

lemma measurable_partU (hθ : Measurable θ) (S : Finset ι) :
    Measurable (partU (q := q) σ θ S) := by
  unfold partU loc
  have h1 : ∀ i, Measurable fun z : ι → Pt d q => ampA (σ i) (θ (z i).1) := fun i =>
    (measurable_ampA _).comp (hθ.comp (by fun_prop))
  have h2 : ∀ i, Measurable fun z : ι → Pt d q => ampB (σ i) (θ (z i).1) := fun i =>
    (measurable_ampB _).comp (hθ.comp (by fun_prop))
  exact (Finset.measurable_fun_prod _ fun i _ => h1 i).mul
    (Finset.measurable_fun_prod _ fun i _ => h2 i)

/-- The variation of the partition of unity when one particle moves. -/
lemma sum_partU_sub_sq_le (i : ι) (v : X d) (z : ι → Pt d q) :
    ∑ S, (partU σ θ S (moveOne i v z) - partU σ θ S z) ^ 2 ≤ (θ ((z i).1 + v) - θ (z i).1) ^ 2 := by
  have h1 : ∀ S, partU σ θ S (moveOne i v z)
      = loc S (Function.update (fun k => ampA (σ k) (θ (z k).1)) i (ampA (σ i) (θ ((z i).1 + v))))
        (Function.update (fun k => ampB (σ k) (θ (z k).1)) i (ampB (σ i) (θ ((z i).1 + v)))) := by
    intro S
    unfold partU
    congr 1
    · ext1 k
      by_cases hk : k = i
      · subst hk; rw [Function.update_self, moveOne_same]; rfl
      · rw [Function.update_of_ne hk, moveOne_of_ne hk]
    · ext1 k
      by_cases hk : k = i
      · subst hk; rw [Function.update_self, moveOne_same]; rfl
      · rw [Function.update_of_ne hk, moveOne_of_ne hk]
  have h2 : ∀ S, partU σ θ S z
      = loc S (Function.update (fun k => ampA (σ k) (θ (z k).1)) i (ampA (σ i) (θ (z i).1)))
        (Function.update (fun k => ampB (σ k) (θ (z k).1)) i (ampB (σ i) (θ (z i).1))) := by
    intro S
    have e1 := Function.update_eq_self i (fun k => ampA (σ k) (θ (z k).1))
    have e2 := Function.update_eq_self i (fun k => ampB (σ k) (θ (z k).1))
    rw [e1, e2]; rfl
  have h3 : ∀ S, (partU σ θ S (moveOne i v z) - partU σ θ S z) ^ 2
      = loc S (fun k => Function.update (fun k => ampA (σ k) (θ (z k).1)) i
            (ampA (σ i) (θ ((z i).1 + v)) - ampA (σ i) (θ (z i).1)) k ^ 2)
          (fun k => Function.update (fun k => ampB (σ k) (θ (z k).1)) i
            (ampB (σ i) (θ ((z i).1 + v)) - ampB (σ i) (θ (z i).1)) k ^ 2) := by
    intro S; rw [h1, h2, loc_update_sub, loc_pow]
  rw [Finset.sum_congr rfl fun S _ => h3 S, sum_loc, Finset.prod_eq_single i]
  · rw [Function.update_self, Function.update_self]; exact amp_sub_sq_le (σ i) _ _
  · intro k _ hk
    rw [Function.update_of_ne hk, Function.update_of_ne hk]; exact amp_sq _ _
  · intro h; exact absurd (Finset.mem_univ i) h

end part

/-! ### The localization error -/

/-- The squared length of the gradient, computed with the partial derivatives. -/
noncomputable def gradSq {d : ℕ} (θ : X d → ℝ) (x : X d) : ℝ≥0∞ :=
  ∑ c : Fin d, ‖lineDeriv ℝ θ x (coord c)‖ₑ ^ 2

lemma measurable_gradSq {d : ℕ} {θ : X d → ℝ} (hθ : Continuous θ) : Measurable (gradSq θ) := by
  unfold gradSq
  exact Finset.measurable_fun_sum _ fun c _ => (measurable_lineDeriv hθ).eNorm.pow_const 2

/-- For a Lipschitz function, `gradSq θ` is the squared norm of the differential, almost
everywhere. -/
lemma gradSq_ae_eq {d : ℕ} {θ : X d → ℝ} {L : ℝ≥0} (hθ : LipschitzWith L θ) :
    ∀ᵐ x, gradSq θ x = ‖fderiv ℝ θ x‖ₑ ^ 2 := by
  filter_upwards [hθ.ae_differentiableAt (μ := volume)] with x hx
  unfold gradSq
  set v := (InnerProductSpace.toDual ℝ (X d)).symm (fderiv ℝ θ x) with hv
  have h1 : ∀ c : Fin d, lineDeriv ℝ θ x (coord c) = inner ℝ (coord c) v := by
    intro c
    rw [hx.lineDeriv_eq_fderiv, real_inner_comm, hv, InnerProductSpace.toDual_symm_apply]
  have h2 := (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_norm_inner_right v
  have h3 : ‖v‖ = ‖fderiv ℝ θ x‖ := by rw [hv]; exact LinearIsometryEquiv.norm_map _ _
  simp_rw [h1, Flow.enorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← h3, ← h2]
  simp

lemma four_pow_mul_ofReal_step (k : ℕ) (x : ℝ) :
    (4 : ℝ≥0∞) ^ k * ‖x‖ₑ ^ 2 = ‖(step k)⁻¹ * x‖ₑ ^ 2 := by
  have h4 : (4 : ℝ≥0∞) ^ k = ENNReal.ofReal ((4 : ℝ) ^ k) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
  rw [Flow.enorm_sq_eq_ofReal, Flow.enorm_sq_eq_ofReal, h4, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h := step_sq_mul k
  have hp := (step_pos k).ne'
  rw [norm_mul, mul_pow, norm_inv, inv_pow]
  simp only [Real.norm_eq_abs, sq_abs]
  field_simp
  linear_combination x ^ 2 * h

/-- The difference quotients of a Lipschitz function are bounded. -/
lemma four_pow_mul_diff_le {d : ℕ} {θ : X d → ℝ} {L : ℝ≥0} (hθ : LipschitzWith L θ) (k : ℕ)
    (x : X d) (c : Fin d) :
    (4 : ℝ≥0∞) ^ k * ‖θ (x + (1 * step k) • coord c) - θ x‖ₑ ^ 2 ≤ ((L ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  have h1 := hθ.norm_sub_le (x + (1 * step k) • coord c) x
  have h2 : ‖(x + (1 * step k) • coord c) - x‖ = step k := by
    rw [add_sub_cancel_left, norm_smul]
    simp [abs_of_pos (step_pos k)]
  rw [h2] at h1
  rw [four_pow_mul_ofReal_step, Flow.enorm_sq_eq_ofReal, norm_mul, norm_inv,
    Real.norm_of_nonneg (step_pos k).le]
  have h3 : (step k)⁻¹ * ‖θ (x + (1 * step k) • coord c) - θ x‖ ≤ L := by
    rw [inv_mul_le_iff₀ (step_pos k), mul_comm (step k) (L : ℝ)]; exact h1
  calc _ ≤ ENNReal.ofReal ((L : ℝ) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ h3 2)
        have := (step_pos k).le; positivity
    _ = _ := by rw [ENNReal.ofReal_pow L.coe_nonneg, ENNReal.ofReal_coe_nnreal]; simp

/-- The difference quotients converge to the squared derivative. -/
lemma tendsto_diff_quot {d : ℕ} {θ : X d → ℝ} {c : Fin d} {x : X d}
    (hx : LineDifferentiableAt ℝ θ x (coord c)) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun k => (4 : ℝ≥0∞) ^ k * ‖θ (x + (ε * step k) • coord c) - θ x‖ₑ ^ 2) atTop
      (𝓝 (‖lineDeriv ℝ θ x (coord c)‖ₑ ^ 2)) := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have h1 := hx.hasLineDerivAt.tendsto_slope_zero
  have h2 : Tendsto (fun k => ε * step k) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k =>
      mul_ne_zero hε0 (step_pos k).ne'⟩
    simpa using tendsto_step.const_mul ε
  have h3 := ENNReal.Tendsto.pow (n := 2) (h1.comp h2).eNorm
  refine h3.congr fun k => ?_
  rw [four_pow_mul_ofReal_step]
  simp only [Function.comp, smul_eq_mul, eNorm_mul, mul_pow]
  congr 1
  rcases hε with rfl | rfl <;> simp

section ims

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

lemma ae_particle {p : X d → Prop} (hp : ∀ᵐ x, p x) (i : ι) :
    ∀ᵐ z ∂(μ.prod (confMeas d q ι)), p (z.2 i).1 := by
  have h1 : QuasiMeasurePreserving (fun z : P × (ι → Pt d q) => (z.2 i).1)
      (μ.prod (confMeas d q ι)) volume :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (X d)))
      (ν := (Measure.count : Measure (Fin q)))).comp
      ((Measure.quasiMeasurePreserving_eval (fun _ : ι => ptMeas d q) i).comp
        Measure.quasiMeasurePreserving_snd)
  exact h1.ae hp

lemma sum_enorm_partU_le (σ : ι → Bool) {θ : X d → ℝ} (i : ι) (v : X d) (z : ι → Pt d q) :
    ∑ S, ‖partU σ θ S (moveOne i v z) - partU σ θ S z‖ₑ ^ 2
      ≤ ‖θ ((z i).1 + v) - θ (z i).1‖ₑ ^ 2 := by
  simp_rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  exact ENNReal.ofReal_le_ofReal (sum_partU_sub_sq_le σ i v z)

/-- Localizing with the partition of unity costs `∫ |∇θ(xᵢ)|² |f|²` for the particle `i`. -/
theorem sum_kinOne_partU_le (σ : ι → Bool) {θ : X d → ℝ} {L : ℝ≥0} (hθ : LipschitzWith L θ)
    {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f) (hfin : mass μ f ≠ ∞) (i : ι) :
    ∑ S, kinOne μ i (fun z => (partU σ θ S z.2 : ℂ) * f z)
      ≤ kinOne μ i f + expect μ f (fun z => gradSq θ (z i).1) := by
  unfold kinOne
  rw [Finset.sum_comm]
  have hf2 : Measurable fun z => ‖f z‖ₑ ^ 2 := hf.eNorm.pow_const 2
  have main : ∀ c : Fin d, ∑ S, ((partFlow d q ι i (coord c)).prodRight μ).energy
        (fun z => (partU σ θ S z.2 : ℂ) * f z)
      ≤ ((partFlow d q ι i (coord c)).prodRight μ).energy f
        + ∫⁻ z, ‖lineDeriv ℝ θ (z.2 i).1 (coord c)‖ₑ ^ 2 * ‖f z‖ₑ ^ 2
          ∂(μ.prod (confMeas d q ι)) := by
    intro c
    set τ := (partFlow d q ι i (coord c)).prodRight μ with hτ
    have hb : ∀ k (z : P × (ι → Pt d q)), (4 : ℝ≥0∞) ^ k
        * ∑ S, ‖partU σ θ S (τ.act (step k) z).2 - partU σ θ S z.2‖ₑ ^ 2
        ≤ 4 ^ k * ‖θ ((z.2 i).1 + (1 * step k) • coord c) - θ (z.2 i).1‖ₑ ^ 2 := by
      intro k z; rw [one_mul]; gcongr
      exact sum_enorm_partU_le σ i (step k • coord c) z.2
    have hb' : ∀ k (z : P × (ι → Pt d q)), (4 : ℝ≥0∞) ^ k
        * ∑ S, ‖partU σ θ S z.2 - partU σ θ S (τ.act (-step k) z).2‖ₑ ^ 2
        ≤ 4 ^ k * ‖θ ((z.2 i).1 + (-1 * step k) • coord c) - θ (z.2 i).1‖ₑ ^ 2 := by
      intro k z; rw [neg_one_mul]; gcongr
      refine le_trans (le_of_eq ?_) (sum_enorm_partU_le σ i (-step k • coord c) z.2)
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [eNorm_sub_rev]; rfl
    refine τ.sum_energy_mul_le (G := fun S z => partU σ θ S z.2) (C := L ^ 2)
      (S := fun z => ‖lineDeriv ℝ θ (z.2 i).1 (coord c)‖ₑ ^ 2)
      (fun S => (measurable_partU σ hθ.continuous.measurable S).comp measurable_snd)
      (fun z => sum_partU_sq σ z.2) hf hfin ?_ ?_ ?_
    · intro k z
      refine (hb k z).trans ?_
      exact four_pow_mul_diff_le hθ k _ c
    · filter_upwards [ae_particle (q := q) μ (hθ.ae_lineDifferentiableAt (μ := volume) (coord c)) i]
        with z hz
      exact (limsup_le_limsup (Eventually.of_forall fun k => hb k z)).trans
        (tendsto_diff_quot hz 1 (Or.inl rfl)).limsup_eq.le
    · filter_upwards [ae_particle (q := q) μ (hθ.ae_lineDifferentiableAt (μ := volume) (coord c)) i]
        with z hz
      exact (limsup_le_limsup (Eventually.of_forall fun k => hb' k z)).trans
        (tendsto_diff_quot hz (-1) (Or.inr rfl)).limsup_eq.le
  refine (Finset.sum_le_sum fun c _ => main c).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]; congr 1
  unfold expect gradSq
  have hm : ∀ c : Fin d, Measurable fun z : P × (ι → Pt d q) =>
      ‖lineDeriv ℝ θ (z.2 i).1 (coord c)‖ₑ ^ 2 * ‖f z‖ₑ ^ 2 := fun c =>
    (((measurable_lineDeriv hθ.continuous).comp
      (f := fun z : P × (ι → Pt d q) => (z.2 i).1) (by fun_prop)).eNorm.pow_const 2).mul hf2
  rw [← lintegral_finsetSum _ fun c _ => hm c]
  exact lintegral_congr fun z => (Finset.sum_mul _ _ _).symm

end ims
end GCOT
