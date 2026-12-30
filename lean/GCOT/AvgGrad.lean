import GCOT.Average

/-!
# The averaged gradient

For `u(X,Y) = G(X) b(xᵢ, Y)` we have
`E_Y |∇_{X,Y} u|² ≤ |∇G|² + C G² κ / ((1-κ) ℓ(xᵢ)²)`, with `C = 1 + (1+4L)²`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-- The transfer amplitude `G(X) b(xᵢ, Y)`. -/
noncomputable def GC.ampl (Γ : GC d q s) (ℓ : X d → ℝ) {N : ℕ} (G : (Fin N → X d) → ℝ) (i : Fin N)
    (K : ℕ) (x : Fin N ⊕ Fin K → X d) : ℝ :=
  G (x ∘ Sum.inl) * Γ.bn ℓ (x (Sum.inl i)) (x ∘ Sum.inr)

namespace GC.Scale

variable {Γ : GC d q s} {ℓ : X d → ℝ} {m κ : ℝ} {L : ℝ≥0} {N : ℕ}

lemma lip_inl {K : ℕ} : LipschitzWith 1 fun x : Fin N ⊕ Fin K → X d => fun j => x (Sum.inl j) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist x y (Sum.inl j)

lemma lip_inr {K : ℕ} : LipschitzWith 1 fun x : Fin N ⊕ Fin K → X d => fun j => x (Sum.inr j) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist x y (Sum.inr j)

lemma lip_mark {K : ℕ} (i : Fin N) : LipschitzWith 1 fun x : Fin N ⊕ Fin K → X d =>
    (x (Sum.inl i), fun j => x (Sum.inr j)) := by
  have := (LipschitzWith.eval (α := fun _ : Fin N ⊕ Fin K => X d) (Sum.inl i)).prodMk
    (lip_inr (d := d) (N := N) (K := K))
  simpa using this

lemma bl_ampl (h : Γ.Scale ℓ m κ L) {G : (Fin N → X d) → ℝ} (hG : BL G) (i : Fin N) (K : ℕ) :
    BL (Γ.ampl ℓ G i K) := by
  have b1 := hG.comp (lip_inl (d := d) (N := N) (K := K))
  have b2 := (h.bl_bn K).comp (lip_mark (d := d) (N := N) (K := K) i)
  exact b1.mul b2

lemma measurable_dbet (h : Γ.Scale ℓ m κ L) (x : X d) (c : Fin d) : Measurable (dbet ℓ x c) := by
  refine measurable_of_mk fun K => ?_
  have e : (fun y : Fin K → X d => dbet ℓ x c ⟨K, y⟩) = fun y =>
      lineDeriv ℝ (fun p : X d × (Fin K → X d) => bet ℓ p.1 p.2) (x, y) (dirB K (.inl c)) := by
    ext1 y; simp [dbet, lineDeriv, dirB]
  rw [e]
  exact (measurable_lineDeriv (h.continuous_bet K)).comp measurable_prodMk_left

lemma measurable_dbn (h : Γ.Scale ℓ m κ L) (x : X d) (c : Fin d) : Measurable (dbn Γ ℓ x c) := by
  refine measurable_of_mk fun K => ?_
  have e : (fun y : Fin K → X d => dbn Γ ℓ x c ⟨K, y⟩) = fun y =>
      lineDeriv ℝ (fun p : X d × (Fin K → X d) => Γ.bn ℓ p.1 p.2) (x, y) (dirB K (.inl c)) := by
    ext1 y; simp [dbn, lineDeriv, dirB]
  rw [e]
  exact (measurable_lineDeriv (h.bl_bn K).continuous).comp measurable_prodMk_left

/-- The squared gradient of `β` with respect to the second system. -/
noncomputable def dbY (ℓ : X d → ℝ) (x : X d) (a : Cfg d) : ℝ≥0∞ :=
  ∑ k : Fin a.1, ∑ c : Fin d, ‖lineDeriv ℝ (fun p : X d × (Fin a.1 → X d) => bet ℓ p.1 p.2)
    (x, a.2) (dirB a.1 (.inr (k, c)))‖ₑ ^ 2

lemma measurable_dbY (h : Γ.Scale ℓ m κ L) (x : X d) : Measurable (dbY ℓ x) := by
  refine measurable_of_mk fun K => ?_
  show Measurable fun y : Fin K → X d => ∑ k : Fin K, ∑ c : Fin d,
    ‖lineDeriv ℝ (fun p : X d × (Fin K → X d) => bet ℓ p.1 p.2) (x, y) (dirB K (.inr (k, c)))‖ₑ ^ 2
  refine Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun c _ => ?_
  have hm : Measurable fun p : X d × (Fin K → X d) =>
      lineDeriv ℝ (fun p : X d × (Fin K → X d) => bet ℓ p.1 p.2) p (dirB K (.inr (k, c))) :=
    measurable_lineDeriv (h.continuous_bet K)
  have hm2 : Measurable fun y : Fin K → X d =>
      lineDeriv ℝ (fun p : X d × (Fin K → X d) => bet ℓ p.1 p.2) (x, y) (dirB K (.inr (k, c))) :=
    hm.comp measurable_prodMk_left
  exact hm2.eNorm.pow_const 2

/-- The bound on the averaged gradient of `β`. -/
lemma lintegral_grad_bet_le (h : Γ.Scale ℓ m κ L) {x : X d} (hx : Good Γ ℓ x) :
    ∑ c, ∫⁻ a, ‖dbet ℓ x c a‖ₑ ^ 2 ∂Γ.glaw + ∫⁻ a, dbY ℓ x a ∂Γ.glaw
      ≤ ENNReal.ofReal ((1 + (1 + 4 * L) ^ 2) / ℓ x ^ 2 * κ) := by
  have hℓ := h.ell_pos x
  have hms : MeasurableSet {c : Cfg d | bet ℓ x c.2 < 1} :=
    measurableSet_lt (h.measurable_bet x) measurable_const
  have hm : Measurable fun c : Cfg d => (if bet ℓ x c.2 < 1 then 1 else 0 : ℝ≥0∞) :=
    Measurable.ite hms measurable_const measurable_const
  rw [← lintegral_finsetSum _ fun c _ => (h.measurable_dbet x c).eNorm.pow_const 2,
    ← lintegral_add_right _ (h.measurable_dbY x), ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ∫⁻ c : Cfg d, ENNReal.ofReal ((1 + (1 + 4 * L) ^ 2) / ℓ x ^ 2)
        * (if bet ℓ x c.2 < 1 then 1 else 0) ∂Γ.glaw := by
        refine lintegral_mono_ae ?_
        filter_upwards [hx.2] with a ha
        have h1 := sum_sq_lineDeriv_bet_le h.ell_pos h.lip ha
        have h2 := ENNReal.ofReal_le_ofReal h1
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, Fintype.sum_sum_type,
          Fintype.sum_prod_type] at h2
        have e1 : ∀ c, ‖dbet ℓ x c a‖ₑ ^ 2 = ENNReal.ofReal (lineDeriv ℝ
            (fun p : X d × (Fin a.1 → X d) => bet ℓ p.1 p.2) (x, a.2) (dirB a.1 (.inl c)) ^ 2) := by
          intro c
          have h3 : dbet ℓ x c a = _ := (hasLineDeriv_bet ha c).lineDeriv
          rw [h3, Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]
        have e2 : dbY ℓ x a = ∑ k : Fin a.1, ∑ c : Fin d, ENNReal.ofReal (lineDeriv ℝ
            (fun p : X d × (Fin a.1 → X d) => bet ℓ p.1 p.2) (x, a.2)
              (dirB a.1 (.inr (k, c))) ^ 2) := by
          unfold dbY
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]
        rw [e2]
        simp_rw [e1]
        refine h2.trans (le_of_eq ?_)
        simp only
        split_ifs <;> simp
    _ = _ := lintegral_const_mul _ hm
    _ ≤ _ := by gcongr; exact h.prob_lt_one x

lemma ampl_joinP (G : (Fin N → X d) → ℝ) (i : Fin N) (K : ℕ) (X' : Fin N → X d)
    (y : Fin K → X d) : Γ.ampl ℓ G i K (joinP (X', y)) = G X' * Γ.bn ℓ (X' i) y := rfl

lemma joinP_add_inl {K : ℕ} (X' : Fin N → X d) (y : Fin K → X d) (j : Fin N) (c : Fin d) (t : ℝ) :
    joinP (X', y) + t • dirP (Sum.inl j) c = joinP (X' + t • dirP j c, y) := by
  ext1 p
  rcases p with p | p
  · by_cases hp : p = j
    · subst hp; simp [joinP, dirP]
    · simp [joinP, dirP, hp]
  · simp [joinP, dirP]

lemma joinP_add_inr {K : ℕ} (X' : Fin N → X d) (y : Fin K → X d) (k : Fin K) (c : Fin d) (t : ℝ) :
    joinP (X', y) + t • dirP (Sum.inr k) c = joinP (X', y + t • dirP k c) := by
  ext1 p
  rcases p with p | p
  · simp [joinP, dirP]
  · by_cases hp : p = k
    · subst hp; simp [joinP, dirP]
    · simp [joinP, dirP, hp]

/-- The gradient of the amplitude. -/
lemma gradSqP_ampl {G : (Fin N → X d) → ℝ} {i : Fin N} {X' : Fin N → X d}
    (hG : DifferentiableAt ℝ G X') (hg : DifferentiableAt ℝ (Γ.gZ ℓ) (X' i)) {a : Cfg d}
    (ha : DifferentiableAt ℝ (fun p : X d × (Fin a.1 → X d) => bet ℓ p.1 p.2) (X' i, a.2)) :
    gradSqP (Γ.ampl ℓ G i a.1) (joinP (X', a.2))
      = (∑ j, ∑ c, ‖lineDeriv ℝ G X' (dirP j c) * Γ.bn ℓ (X' i) a.2
          + (if j = i then G X' else 0) * dbn Γ ℓ (X' i) c a‖ₑ ^ 2)
        + ‖G X' * Γ.gZ ℓ (X' i)‖ₑ ^ 2 * dbY ℓ (X' i) a := by
  unfold gradSqP
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
    congr 2
    have h1 := (hG.lineDifferentiableAt (v := dirP j c)).hasLineDerivAt
    have key : HasLineDerivAt ℝ (Γ.ampl ℓ G i a.1) (lineDeriv ℝ G X' (dirP j c) * Γ.bn ℓ (X' i) a.2
          + (if j = i then G X' else 0) * dbn Γ ℓ (X' i) c a) (joinP (X', a.2))
          (dirP (Sum.inl j) c) := by
      unfold HasLineDerivAt at h1 ⊢
      simp only [joinP_add_inl, ampl_joinP]
      by_cases hj : j = i
      · subst hj
        rw [ite_eq_left rfl]
        have h2 := bn_derivs hg ha c
        have e : dbn Γ ℓ (X' j) c a = _ := h2.lineDeriv
        rw [← e] at h2
        unfold HasLineDerivAt at h2
        have h3 := h1.fun_mul h2
        simpa [dirP] using h3
      · rw [ite_eq_right hj, zero_mul, add_zero]
        have h3 := h1.mul_const (Γ.bn ℓ (X' i) a.2)
        simpa [dirP, Ne.symm hj] using h3
    exact key.lineDeriv
  · unfold dbY
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_pow, ← eNorm_mul]
    congr 2
    have h1 := (ha.lineDifferentiableAt (v := dirB a.1 (.inr (k, c)))).hasLineDerivAt
    have key : HasLineDerivAt ℝ (Γ.ampl ℓ G i a.1) (G X' * Γ.gZ ℓ (X' i) *
        lineDeriv ℝ (fun p : X d × (Fin a.1 → X d) => bet ℓ p.1 p.2) (X' i, a.2)
          (dirB a.1 (.inr (k, c)))) (joinP (X', a.2)) (dirP (Sum.inr k) c) := by
      unfold HasLineDerivAt at h1 ⊢
      simp only [joinP_add_inr, ampl_joinP]
      have h3 := h1.const_mul (G X' * Γ.gZ ℓ (X' i))
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [GC.bn, dirB, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      ring
    exact key.lineDeriv

/-- **The averaged gradient.** -/
theorem avg_grad (h : Γ.Scale ℓ m κ L) {G : (Fin N → X d) → ℝ} (hG : BL G) (i : Fin N) :
    ∀ᵐ X' : Fin N → X d, ∫⁻ a : Cfg d, gradSqP (Γ.ampl ℓ G i a.1) (joinP (X', a.2)) ∂Γ.glaw
      ≤ gradSqP G X' + ENNReal.ofReal (G X' ^ 2)
        * ENNReal.ofReal ((1 + (1 + 4 * L) ^ 2) * κ / ((1 - κ) * ℓ (X' i) ^ 2)) := by
  have i1 : (volume : Measure (Fin N → X d)).IsAddHaarMeasure := by
    rw [volume_pi]; infer_instance
  have h1 : ∀ᵐ X' : Fin N → X d, DifferentiableAt ℝ G X' := hG.1.choose_spec.ae_differentiableAt
  have h2 : ∀ᵐ X' : Fin N → X d, Good Γ ℓ (X' i) :=
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin N => (volume : Measure (X d))) i).ae
      h.ae_good
  filter_upwards [h1, h2] with X' hG' hx
  set x := X' i with hxi
  have hℓ := h.ell_pos x
  have hκ := h.kap_pos
  have hκ0 := h.nonneg
  have hsq : ∀ t : ℝ, ‖t‖ₑ ^ 2 = ENNReal.ofReal (t ^ 2) := fun t => by
    rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]
  have mT : ∀ (A B : ℝ) (c : Fin d), Measurable fun a : Cfg d =>
      ‖A * Γ.bn ℓ x a.2 + B * dbn Γ ℓ x c a‖ₑ ^ 2 := fun A B c =>
    (((h.measurable_bn x).const_mul A).fun_add ((h.measurable_dbn x c).const_mul B)).eNorm.pow_const 2
  calc _ = ∫⁻ a : Cfg d, ((∑ j, ∑ c, ‖lineDeriv ℝ G X' (dirP j c) * Γ.bn ℓ x a.2
          + (if j = i then G X' else 0) * dbn Γ ℓ x c a‖ₑ ^ 2)
        + ‖G X' * Γ.gZ ℓ x‖ₑ ^ 2 * dbY ℓ x a) ∂Γ.glaw := by
        refine lintegral_congr_ae ?_
        filter_upwards [hx.2] with a ha using gradSqP_ampl hG' hx.1 ha
    _ = ∑ j, ∑ c, (‖lineDeriv ℝ G X' (dirP j c)‖ₑ ^ 2
          + ‖if j = i then G X' else 0‖ₑ ^ 2 * ∫⁻ a, ‖dbn Γ ℓ x c a‖ₑ ^ 2 ∂Γ.glaw)
        + ‖G X' * Γ.gZ ℓ x‖ₑ ^ 2 * ∫⁻ a, dbY ℓ x a ∂Γ.glaw := by
        rw [lintegral_add_right _ ((h.measurable_dbY x).const_mul _),
          lintegral_const_mul _ (h.measurable_dbY x),
          lintegral_finsetSum _ fun j _ => Finset.measurable_fun_sum _ fun c _ => mT _ _ c]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_finsetSum _ fun c _ => mT _ _ c]
        exact Finset.sum_congr rfl fun c _ => h.lintegral_bn_dbn hx c _ _
    _ = gradSqP G X' + (‖G X'‖ₑ ^ 2 * ∑ c, ∫⁻ a, ‖dbn Γ ℓ x c a‖ₑ ^ 2 ∂Γ.glaw
        + ‖G X' * Γ.gZ ℓ x‖ₑ ^ 2 * ∫⁻ a, dbY ℓ x a ∂Γ.glaw) := by
        rw [← add_assoc]
        congr 1
        unfold gradSqP
        simp_rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single i]
        · rw [ite_eq_left rfl, Finset.mul_sum]
        · intro j _ hj; simp [hj]
        · simp
    _ ≤ gradSqP G X' + ENNReal.ofReal (G X' ^ 2) * (ENNReal.ofReal (Γ.gZ ℓ x ^ 2) *
          (∑ c, ∫⁻ a, ‖dbet ℓ x c a‖ₑ ^ 2 ∂Γ.glaw + ∫⁻ a, dbY ℓ x a ∂Γ.glaw)) := by
        gcongr
        rw [mul_add, mul_add, hsq, hsq, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
        gcongr
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun c _ => h.lintegral_dbn_le hx c
    _ ≤ gradSqP G X' + ENNReal.ofReal (G X' ^ 2) * (ENNReal.ofReal ((1 - κ)⁻¹) *
          ENNReal.ofReal ((1 + (1 + 4 * L) ^ 2) / ℓ x ^ 2 * κ)) := by
        gcongr
        · exact h.gZ_sq_le x
        · exact h.lintegral_grad_bet_le hx
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 3
        field_simp

end GC.Scale

end GCOT
