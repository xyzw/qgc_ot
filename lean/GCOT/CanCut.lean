import GCOT.Marked

/-!
# The cutoffs for exchanges at fixed particle number

All averages use the law of the second copy.  We normalize separately at each
configuration of the first copy.  The derivative of the normalizing factor is
therefore orthogonal to the derivative of the normalized cutoff in the IMS formula.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GCOT

variable {d q N : ℕ} {s : Stat} {r R p : ℝ} {C : Comp d q s N}

structure CanScale (C : Comp d q s N) (r R p : ℝ) : Prop where
  trace : C.trace = 1
  pos : 0 < r
  lt : r < R
  nonneg : 0 ≤ p
  small : 2 * p < 1
  dens : ∀ x, ((N-1 : ℕ) : ℝ≥0∞) * C.dens (Metric.ball x R) ≤ (N : ℝ≥0∞) * ENNReal.ofReal p

namespace CanCut

/-- The truncated distance ramp, excluding the marked particle of the other copy. -/
noncomputable def ramp (r R : ℝ) (j : Fin N) (x : X d) (y : Fin N → X d) : ℝ :=
  max 0 (1 - (((Finset.univ.erase j).sup fun k =>
    ((R - ‖x - y k‖) / (R - r)).toNNReal : ℝ≥0) : ℝ))

lemma ramp_nn (j : Fin N) (x : X d) (y : Fin N → X d) : 0 ≤ ramp r R j x y :=
  le_max_left _ _

lemma ramp_le (j : Fin N) (x : X d) (y : Fin N → X d) : ramp r R j x y ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (NNReal.coe_nonneg _))

lemma ramp_perm (r R : ℝ) (σ : Equiv.Perm (Fin N)) (j : Fin N) (x : X d) (y : Fin N → X d) :
    ramp r R j x (y ∘ σ) = ramp r R (σ j) x y := by
  unfold ramp
  congr 3
  refine le_antisymm (Finset.sup_le fun k hk => ?_) (Finset.sup_le fun k hk => ?_)
  · exact Finset.le_sup (f := fun k => ((R - ‖x - y k‖) / (R - r)).toNNReal)
      (Finset.mem_erase.2 ⟨fun h => Finset.ne_of_mem_erase hk (σ.injective h), Finset.mem_univ _⟩)
  · have h1 : σ.symm k ≠ j := fun h => Finset.ne_of_mem_erase hk (by rw [← h]; simp)
    have := Finset.le_sup (f := fun k => ((R - ‖x - (y ∘ σ) k‖) / (R - r)).toNNReal)
      (Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩)
    simpa using this

lemma ramp_lower {j : Fin N} {x : X d} {y : Fin N → X d} {b : ℝ} (hb : b ≤ 1)
    (h : ∀ k, k ≠ j → (R - ‖x - y k‖) / (R - r) ≤ 1 - b) :
    b ≤ ramp r R j x y := by
  apply le_max_of_le_right
  rw [le_sub_comm]
  have : ((Finset.univ.erase j).sup fun k => ((R - ‖x - y k‖) / (R - r)).toNNReal)
      ≤ ⟨1 - b, sub_nonneg.2 hb⟩ :=
    Finset.sup_le fun k hk => Real.toNNReal_le_iff_le_coe.2 (h k (Finset.ne_of_mem_erase hk))
  exact this

lemma ramp_upper {j k : Fin N} {x : X d} {y : Fin N → X d} (hk : k ≠ j)
    (hp : 0 < ramp r R j x y) :
    (R - ‖x - y k‖) / (R - r) ≤ 1 - ramp r R j x y := by
  unfold ramp at *
  rw [max_eq_right (lt_max_iff.mp hp |>.resolve_left (lt_irrefl _)).le, sub_sub_cancel]
  exact Real.toNNReal_le_iff_le_coe.1 (Finset.le_sup
    (f := fun k => ((R - ‖x - y k‖) / (R - r)).toNNReal)
    (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩))

lemma ramp_far (hr : r < R) {j k : Fin N} {x : X d} {y : Fin N → X d}
    (h : ramp r R j x y ≠ 0) (hk : k ≠ j) : r ≤ ‖x - y k‖ := by
  have ha := (ramp_nn _ _ _).lt_of_ne h.symm
  have := (div_le_iff₀ (sub_pos.2 hr)).mp (ramp_upper hk ha)
  nlinarith

lemma ramp_close (hr : r < R) {j : Fin N} {x : X d} {y : Fin N → X d}
    (h : ramp r R j x y < 1) : ∃ k, k ≠ j ∧ dist x (y k) < R := by
  by_contra! hcon
  refine (not_le.2 h) (ramp_lower le_rfl fun k hk => ?_)
  rw [sub_self]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (by rw [← dist_eq_norm]; exact hcon k hk)) (sub_nonneg.2 hr.le)

lemma ramp_sub (hr : r < R) {j : Fin N} {x x' : X d} {y y' : Fin N → X d}
    {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ k, k ≠ j → ‖x' - x‖ + ‖y' k - y k‖ ≤ η) :
    ramp r R j x' y' - ramp r R j x y ≤ η / (R-r) := by
  have hR := sub_pos.2 hr
  have hn := div_nonneg hη hR.le
  rw [sub_le_comm]
  rcases (ramp_nn (r := r) (R := R) j x' y').eq_or_lt with he|he
  · rw [← he]
    exact (sub_nonpos.2 hn).trans (ramp_nn _ _ _)
  refine ramp_lower ((sub_le_self _ hn).trans (ramp_le _ _ _)) fun k hk => ?_
  have h1 := ramp_upper hk he
  have h2 : ‖x' - y' k‖ - ‖x - y k‖ ≤ η := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [show x' - y' k - (x - y k) = (x' - x) - (y' k - y k) by abel]
    exact (norm_sub_le _ _).trans (h k hk)
  have h3 := div_le_div_of_nonneg_right h2 hR.le
  rw [sub_div] at h1 h3 ⊢
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def arm (r R : ℝ) (a : ι) (e : Fin N → ι) (j : Fin N) (z : ι → X d) : ℝ :=
  ramp r R j (z a) (z ∘ e)

omit [DecidableEq ι] in
lemma bl_arm (hr : r < R) (a : ι) (e : Fin N → ι) (j : Fin N) :
    BL (arm (d := d) r R a e j) := by
  have hR := sub_pos.2 hr
  have main : ∀ z z' : ι → X d, arm r R a e j z' - arm r R a e j z ≤ 2 / (R-r) * dist z' z := by
    intro z z'
    rw [div_mul_eq_mul_div]
    refine ramp_sub hr (by positivity) fun k _ => ?_
    simp only [Function.comp_apply, ← dist_eq_norm]
    linarith [dist_le_pi_dist z' z a, dist_le_pi_dist z' z (e k)]
  refine ⟨⟨(2 / (R-r)).toNNReal, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩, 1, fun z => ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, abs_le]
    have := main z z'
    rw [dist_comm z' z] at this
    exact ⟨by linarith, main z' z⟩
  · unfold arm
    rw [abs_of_nonneg (ramp_nn _ _ _)]
    exact ramp_le _ _ _


lemma grad_arm (hr : r < R) {a : ι} {e : Fin N → ι} (he : ∀ k, e k ≠ a)
    {j : Fin N} {z : ι → X d} (hd : DifferentiableAt ℝ (arm r R a e j) z) :
    gradSqP (arm r R a e j) z ≤ ENNReal.ofReal (2 / (R-r)^2) *
      (if arm r R a e j z < 1 then 1 else 0) := by
  have hR := sub_pos.2 hr
  have heq : gradSqP (arm r R a e j) z = ENNReal.ofReal
      (∑ b : ι × Fin d, (lineDeriv ℝ (arm r R a e j) z (dirP b.1 b.2)) ^ 2) := by
    unfold gradSqP
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]
  rw [heq]
  split_ifs with hlt
  · rw [mul_one, ← show (√2 / (R-r)) ^ 2 = 2 / (R-r)^2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]]
    refine ENNReal.ofReal_le_ofReal (sum_sq_lineDeriv_le hd
      (fun b : ι × Fin d => dirP b.1 b.2) fun u t ht => ?_)
    set v : ι → X d := fun k => ∑ c, u (k, c) • coord c with hv
    have e1 : ∑ b : ι × Fin d, u b • (dirP b.1 b.2 : ι → X d) = v := by
      ext1 k
      rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
      · simp [dirP, hv]
      · intro k' _ hk'; simp [dirP, hk'.symm]
      · simp
    have hnorm : ∀ k, ‖v k‖ ^ 2 = ∑ c, u (k, c) ^ 2 := by
      intro k
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      rw [hv, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single c]
      · simp
      · intro b _ hb; simp [hb.symm]
      · simp
    rw [e1, div_mul_eq_mul_div, ← mul_div_assoc]
    refine ramp_sub hr (by positivity) fun k _ => ?_
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg ht.le]
    rw [← mul_add, ← Real.sqrt_mul (by norm_num)]
    gcongr
    refine Real.le_sqrt_of_sq_le ?_
    have h4 : ‖v a‖ ^ 2 + ‖v (e k)‖ ^ 2 ≤ ∑ b, u b ^ 2 := by
      rw [hnorm, hnorm, Fintype.sum_prod_type]
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => ∑ c, u (l, c) ^ 2)
        (Finset.subset_univ ({a, e k} : Finset ι)) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
      rwa [Finset.sum_pair (he k).symm] at this
    nlinarith [sq_nonneg (‖v a‖ - ‖v (e k)‖)]
  · have h1 : arm r R a e j z = 1 := le_antisymm (ramp_le _ _ _) (not_lt.1 hlt)
    have h2 : ∀ b : ι × Fin d, lineDeriv ℝ (arm r R a e j) z (dirP b.1 b.2) = 0 := by
      intro b
      have ha := (hd.lineDifferentiableAt (v := dirP b.1 b.2)).hasLineDerivAt
      have hm : IsLocalMax (fun t : ℝ => arm r R a e j (z + t • dirP b.1 b.2)) 0 := by
        refine Eventually.of_forall fun t => ?_
        simp only [zero_smul, add_zero]
        rw [h1]; exact ramp_le _ _ _
      exact hm.hasDerivAt_eq_zero ha
    simp [h2]

lemma ramp_congr {j : Fin N} {x : X d} {y y' : Fin N → X d}
    (h : ∀ k, k ≠ j → y k = y' k) : ramp r R j x y = ramp r R j x y' := by
  unfold ramp
  congr 3
  exact Finset.sup_congr rfl fun k hk => by rw [h k (Finset.ne_of_mem_erase hk)]

omit [Fintype ι] in
lemma arm_deriv_zero {a b : ι} {e : Fin N → ι} {j : Fin N} {z : ι → X d}
    (hb : b ≠ a) (he : ∀ k, k ≠ j → e k ≠ b) (c : Fin d) :
    lineDeriv ℝ (arm r R a e j) z (dirP b c) = 0 := by
  have h : (fun t : ℝ => arm r R a e j (z + t • dirP b c)) = fun _ => arm r R a e j z := by
    ext1 t
    unfold arm
    rw [Pi.add_apply, Pi.smul_apply, dirP, Pi.single_eq_of_ne hb.symm, smul_zero, add_zero]
    exact ramp_congr fun k hk => by simp [he k hk]
  unfold lineDeriv
  rw [h]; simp

variable {K : ℕ}

/-- The two disjoint factors in the joint cutoff. -/
noncomputable def first (r R : ℝ) (ij : Fin K × Fin N) (z : Fin K ⊕ Fin N → X d) :=
  arm r R (Sum.inl ij.1) Sum.inr ij.2 z

noncomputable def second (r R : ℝ) (ij : Fin K × Fin N) (z : Fin K ⊕ Fin N → X d) :=
  arm r R (Sum.inr ij.2) Sum.inl ij.1 z

noncomputable def both (r R : ℝ) (ij : Fin K × Fin N) (z : Fin K ⊕ Fin N → X d) :=
  first r R ij z * second r R ij z

lemma bl_first (hr : r < R) (ij : Fin K × Fin N) : BL (first (d := d) r R ij) :=
  bl_arm hr _ _ _

lemma bl_second (hr : r < R) (ij : Fin K × Fin N) : BL (second (d := d) r R ij) :=
  bl_arm hr _ _ _

lemma bl_both (hr : r < R) (ij : Fin K × Fin N) : BL (both (d := d) r R ij) :=
  (bl_first hr ij).mul (bl_second hr ij)

lemma grad_both {ij : Fin K × Fin N} {z : Fin K ⊕ Fin N → X d}
    (ha : DifferentiableAt ℝ (first r R ij) z) (hb : DifferentiableAt ℝ (second r R ij) z) :
    gradSqP (both r R ij) z ≤ gradSqP (first r R ij) z + gradSqP (second r R ij) z := by
  have h0 : ∀ k c, lineDeriv ℝ (first r R ij) z (dirP k c) = 0 ∨
      lineDeriv ℝ (second r R ij) z (dirP k c) = 0 := by
    intro k c
    cases k with
    | inl k =>
      by_cases hk : k = ij.1
      · subst k
        exact Or.inr (arm_deriv_zero (by simp) (fun l hl => by simpa using hl) c)
      · exact Or.inl (arm_deriv_zero (by simpa using hk) (fun _ _ => by simp) c)
    | inr k =>
      by_cases hk : k = ij.2
      · subst k
        exact Or.inl (arm_deriv_zero (by simp) (fun l hl => by simpa using hl) c)
      · exact Or.inr (arm_deriv_zero (by simpa using hk) (fun _ _ => by simp) c)
  have hu : ‖first r R ij z‖ₑ ≤ 1 := by
    unfold first arm
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (ramp_nn _ _ _), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ramp_le _ _ _)
  have hv : ‖second r R ij z‖ₑ ≤ 1 := by
    unfold second arm
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (ramp_nn _ _ _), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ramp_le _ _ _)
  unfold gradSqP
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have e : lineDeriv ℝ (both r R ij) z (dirP k c) =
      lineDeriv ℝ (first r R ij) z (dirP k c) * second r R ij z +
      first r R ij z * lineDeriv ℝ (second r R ij) z (dirP k c) := by
    have h1 := (ha.lineDifferentiableAt (v := dirP k c)).hasLineDerivAt
    have h2 := (hb.lineDifferentiableAt (v := dirP k c)).hasLineDerivAt
    unfold HasLineDerivAt at *
    simpa [both, lineDeriv] using (h1.fun_mul h2).deriv
  rw [e]
  rcases h0 k c with h | h
  · simp only [h, zero_mul, zero_add, eNorm_mul, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact pow_le_pow_left (mul_le_of_le_one_left' hu) _
  · simp only [h, mul_zero, add_zero, eNorm_mul, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact pow_le_pow_left (mul_le_of_le_one_right' hv) _


/-- Normalization for a cutoff depending on one or two marked particles. -/
noncomputable def Z (C : Comp d q s N) (f : (Fin K ⊕ Fin N → X d) → ℝ)
    (x : Fin K → X d) := ∫ y, f (joinP (x, y)) ^ 2 ∂C.plaw

noncomputable def g (C : Comp d q s N) (f : (Fin K ⊕ Fin N → X d) → ℝ)
    (x : Fin K → X d) := (√(Z C f x))⁻¹

noncomputable def unit (C : Comp d q s N) (f : (Fin K ⊕ Fin N → X d) → ℝ)
    (z : Fin K ⊕ Fin N → X d) := f z * g C f (z ∘ Sum.inl)

lemma unit_perm (C : Comp d q s N) (π : Equiv.Perm (Fin K)) (σ : Equiv.Perm (Fin N))
    {f f' : (Fin K ⊕ Fin N → X d) → ℝ}
    (h : ∀ z, f (z ∘ Equiv.Perm.sumCongr π σ) = f' z) (z : Fin K ⊕ Fin N → X d) :
    unit C f (z ∘ Equiv.Perm.sumCongr π σ) = unit C f' z := by
  let e : (Fin N → X d) ≃ᵐ (Fin N → X d) :=
    { toFun := fun y => y ∘ σ
      invFun := fun y => y ∘ σ.symm
      left_inv := fun y => by ext1 k; simp
      right_inv := fun y => by ext1 k; simp
      measurable_toFun := by change Measurable (fun y : Fin N → X d => y ∘ σ); fun_prop
      measurable_invFun := by change Measurable (fun y : Fin N → X d => y ∘ σ.symm); fun_prop }
  have hp : MeasurePreserving e C.plaw C.plaw := by
    refine ⟨e.measurable, ?_⟩
    ext A hA
    rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
      lintegral_map (measurable_one.indicator hA) e.measurable]
    exact C.lintegral_plaw_perm σ (measurable_one.indicator hA)
  unfold unit g Z
  rw [h]
  congr 3
  rw [← hp.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have he : joinP ((z ∘ Equiv.Perm.sumCongr π σ) ∘ Sum.inl, e y) =
      joinP (z ∘ Sum.inl, y) ∘ Equiv.Perm.sumCongr π σ := by
    ext1 k
    cases k <;> simp [e]
  beta_reduce
  rw [he, h]

lemma first_perm (r R : ℝ) (π : Equiv.Perm (Fin K)) (σ : Equiv.Perm (Fin N))
    (ij : Fin K × Fin N) (z : Fin K ⊕ Fin N → X d) :
    first r R ij (z ∘ Equiv.Perm.sumCongr π σ) = first r R (π ij.1, σ ij.2) z := by
  have e : (z ∘ Equiv.Perm.sumCongr π σ) ∘ Sum.inr = (z ∘ Sum.inr) ∘ σ := by ext1 k; simp
  unfold first arm
  rw [e, ramp_perm]; simp

lemma second_perm (r R : ℝ) (π : Equiv.Perm (Fin K)) (σ : Equiv.Perm (Fin N))
    (ij : Fin K × Fin N) (z : Fin K ⊕ Fin N → X d) :
    second r R ij (z ∘ Equiv.Perm.sumCongr π σ) = second r R (π ij.1, σ ij.2) z := by
  have e : (z ∘ Equiv.Perm.sumCongr π σ) ∘ Sum.inl = (z ∘ Sum.inl) ∘ π := by ext1 k; simp
  unfold second arm
  rw [e, ramp_perm]; simp

end CanCut

variable {K : ℕ}

/-- The one-sided normalized cutoff for a cyclic exchange. -/
noncomputable def canA (C : Comp d q s N) (r R : ℝ) (ij : Fin K × Fin N) :=
  CanCut.unit C (CanCut.first r R ij)

/-- The normalized cutoff for a swap between two copies. -/
noncomputable def canL (C : Comp d q s N) (r R : ℝ) (ij : Fin N × Fin N) :=
  CanCut.unit C (CanCut.both r R ij)

lemma canA_perm (C : Comp d q s N) (r R : ℝ) (π : Equiv.Perm (Fin K)) (σ : Equiv.Perm (Fin N))
    (ij : Fin K × Fin N) (z : Fin K ⊕ Fin N → X d) :
    canA C r R ij (z ∘ Equiv.Perm.sumCongr π σ) = canA C r R (π ij.1, σ ij.2) z :=
  CanCut.unit_perm C π σ (CanCut.first_perm r R π σ ij) z

lemma canL_perm (C : Comp d q s N) (r R : ℝ) (π σ : Equiv.Perm (Fin N))
    (ij : Fin N × Fin N) (z : Fin N ⊕ Fin N → X d) :
    canL C r R ij (z ∘ Equiv.Perm.sumCongr π σ) = canL C r R (π ij.1, σ ij.2) z :=
  CanCut.unit_perm C π σ (fun x => by
    unfold CanCut.both; rw [CanCut.first_perm, CanCut.second_perm]) z

lemma canA_congr (C : Comp d q s N) (r R : ℝ) (ij : Fin K × Fin N)
    {z z' : Fin K ⊕ Fin N → X d} (hx : z (.inl ij.1) = z' (.inl ij.1))
    (hy : ∀ k, k ≠ ij.2 → z (.inr k) = z' (.inr k)) :
    canA C r R ij z = canA C r R ij z' := by
  unfold canA CanCut.unit CanCut.g CanCut.Z CanCut.first CanCut.arm
  simp only [joinP_inl, Function.comp_apply, hx]
  rw [CanCut.ramp_congr (y := z ∘ Sum.inr) (y' := z' ∘ Sum.inr) hy]
  congr 3

lemma CanScale.leftA (h : CanScale C r R p) {ij : Fin K × Fin N} {z : Fin K ⊕ Fin N → X d}
    (hne : canA C r R ij z ≠ 0) {k : Fin N} (hk : k ≠ ij.2) :
    r ≤ ‖z (.inl ij.1) - z (.inr k)‖ :=
  CanCut.ramp_far h.lt (y := z ∘ Sum.inr) (x := z (.inl ij.1))
    (left_ne_zero_of_mul hne) hk

lemma CanScale.left (h : CanScale C r R p) {ij : Fin N × Fin N} {z : Fin N ⊕ Fin N → X d}
    (hne : canL C r R ij z ≠ 0) {k : Fin N} (hk : k ≠ ij.2) :
    r ≤ ‖z (.inl ij.1) - z (.inr k)‖ :=
  CanCut.ramp_far h.lt (y := z ∘ Sum.inr) (x := z (.inl ij.1))
    (left_ne_zero_of_mul (left_ne_zero_of_mul hne)) hk

lemma CanScale.right (h : CanScale C r R p) {ij : Fin N × Fin N} {z : Fin N ⊕ Fin N → X d}
    (hne : canL C r R ij z ≠ 0) {k : Fin N} (hk : k ≠ ij.1) :
    r ≤ ‖z (.inr ij.2) - z (.inl k)‖ :=
  CanCut.ramp_far h.lt (y := z ∘ Sum.inl) (x := z (.inr ij.2))
    (right_ne_zero_of_mul (left_ne_zero_of_mul hne)) hk


namespace CanCut

/-- Indicator that the ramp has not yet reached one. -/
noncomputable def bad (u : ℝ) : ℝ≥0∞ := if u < 1 then 1 else 0

lemma meas_bad : Measurable bad :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

lemma meas_join {f : (Fin K ⊕ Fin N → X d) → ℝ} (hf : BL f) (x : Fin K → X d) :
    Measurable fun y => f (joinP (x, y)) :=
  hf.continuous.measurable.comp (measurable_joinP.comp measurable_prodMk_left)

/-- A single coordinate of the second copy has law ρ/N. -/
lemma scaled_ball (C : Comp d q s N) (R : ℝ) (k : Fin N) (a : X d) :
    (N : ℝ≥0∞) * ∫⁻ y, (Metric.ball a R).indicator (1 : X d → ℝ≥0∞) (y k) ∂C.plaw =
      C.dens (Metric.ball a R) := by
  have hm : Measurable ((Metric.ball a R).indicator (1 : X d → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_ball
  rw [← lintegral_indicator_one measurableSet_ball, ← C.lintegral_plaw_oneSum hm]
  have e : ∀ j, ∫⁻ y, (Metric.ball a R).indicator (1 : X d → ℝ≥0∞) (y j) ∂C.plaw =
      ∫⁻ y, (Metric.ball a R).indicator (1 : X d → ℝ≥0∞) (y k) ∂C.plaw := by
    intro j
    have hmj : Measurable fun y : Fin N → X d => (Metric.ball a R).indicator (1 : X d → ℝ≥0∞) (y j) := hm.comp (measurable_pi_apply j)
    rw [← C.lintegral_plaw_perm (Equiv.swap j k) hmj]
    simp
  simp_rw [e]
  simp

lemma prob_bad (h : CanScale C r R p) (j : Fin N) (a : Fin N → X d) (e : Fin N → Fin N)
    {u : (Fin N → X d) → ℝ} (hu : ∀ y, u y < 1 → ∃ k, k ≠ j ∧ dist (y (e k)) (a k) < R) :
    ∫⁻ y, bad (u y) ∂C.plaw ≤ ENNReal.ofReal p := by
  let F := fun (k : Fin N) (y : Fin N → X d) =>
    (Metric.ball (a k) R).indicator (1 : X d → ℝ≥0∞) (y (e k))
  have hm : ∀ k, Measurable (F k) := fun k =>
    (measurable_one.indicator measurableSet_ball).comp (measurable_pi_apply _)
  have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by have := j.isLt; omega)
  refine (ENNReal.mul_le_mul_iff_right hn (ENNReal.natCast_ne_top N)).1 ?_
  calc _ ≤ (N : ℝ≥0∞) * ∫⁻ y, ∑ k ∈ Finset.univ.erase j, F k y ∂C.plaw := by
        refine mul_le_mul_right (lintegral_mono fun y => ?_) _
        unfold bad
        split_ifs with h1
        · obtain ⟨k, hk, hk'⟩ := hu y h1
          have hv : F k y = 1 := Set.indicator_of_mem (Metric.mem_ball.2 hk') _
          rw [← hv]
          exact Finset.single_le_sum (f := fun k => F k y) (fun _ _ => bot_le)
            (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)
        · exact bot_le
    _ = ∑ k ∈ Finset.univ.erase j, C.dens (Metric.ball (a k) R) := by
        rw [lintegral_finsetSum _ (fun k _ => hm k), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => scaled_ball C R (e k) (a k)
    _ ≤ _ := by
        by_cases hm0 : N - 1 = 0
        · have hem : Finset.univ.erase j = ∅ := Finset.card_eq_zero.1 (by simp [hm0])
          rw [hem, Finset.sum_empty]; exact bot_le
        refine (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hm0 : ((N-1 : ℕ) : ℝ≥0∞) ≠ 0)
          (ENNReal.natCast_ne_top _)).1 ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum (fun k _ => h.dens (a k))).trans (le_of_eq ?_)
        simp

lemma bad_first (h : CanScale C r R p) (ij : Fin K × Fin N) (x : Fin K → X d) :
    ∫⁻ y, bad (first r R ij (joinP (x,y))) ∂C.plaw ≤ ENNReal.ofReal p := by
  apply prob_bad h ij.2 (fun _ => x ij.1) id
  intro y hy
  obtain ⟨k, hk, h1⟩ := ramp_close h.lt (j := ij.2) (x := x ij.1) (y := y) hy
  exact ⟨k, hk, by rwa [dist_comm]⟩

lemma bad_second (h : CanScale C r R p) (ij : Fin N × Fin N) (x : Fin N → X d) :
    ∫⁻ y, bad (second r R ij (joinP (x,y))) ∂C.plaw ≤ ENNReal.ofReal p := by
  apply prob_bad h ij.1 x (fun _ => ij.2)
  exact fun y hy => ramp_close h.lt (j := ij.1) (x := y ij.2) (y := x) hy

lemma bad_both (h : CanScale C r R p) (ij : Fin N × Fin N) (x : Fin N → X d) :
    ∫⁻ y, bad (both r R ij (joinP (x,y))) ∂C.plaw ≤ ENNReal.ofReal (2*p) := by
  calc _ ≤ ∫⁻ y, bad (first r R ij (joinP (x,y))) + bad (second r R ij (joinP (x,y))) ∂C.plaw := by
        refine lintegral_mono fun y => ?_
        have aux : ∀ u v, bad (u * v) ≤ bad u + bad v := by
          intro u v
          unfold bad
          by_cases hu : u < 1
          · rw [ite_eq_left hu]; split_ifs <;> simp
          by_cases hv : v < 1
          · rw [ite_eq_left hv]; split_ifs <;> simp
          rw [ite_eq_right (not_lt_of_ge (one_le_mul_of_one_le_of_one_le (not_lt.1 hu) (not_lt.1 hv)))]
          exact bot_le
        exact aux _ _
    _ ≤ _ := by
        have hm : Measurable fun y => bad (first r R ij (joinP (x,y))) :=
          meas_bad.comp (meas_join (bl_first h.lt ij) x)
        rw [lintegral_add_left hm, two_mul,
          ENNReal.ofReal_add h.nonneg h.nonneg]
        exact add_le_add (bad_first h ij x) (bad_second h ij x)

variable {f : (Fin K ⊕ Fin N → X d) → ℝ} {a : ℝ}

/-- A cutoff with a uniform lower bound on its conditional mass. -/
structure Good (C : Comp d q s N) (f : (Fin K ⊕ Fin N → X d) → ℝ) (a : ℝ) : Prop where
  prob : IsProbabilityMeasure C.plaw
  bl : BL f
  pos : 0 < a
  ge : ∀ x, a ≤ Z C f x

lemma int_sq (C : Comp d q s N) (hf : BL f) (x : Fin K → X d) :
    Integrable (fun y => f (joinP (x,y))^2) C.plaw := by
  obtain ⟨M, hM⟩ := (hf.pow 2).2
  exact Integrable.of_bound ((meas_join hf x).pow_const 2).aestronglyMeasurable M
    (Eventually.of_forall fun y => hM _)

lemma ofReal_Z (C : Comp d q s N) (hf : BL f) (x : Fin K → X d) :
    ENNReal.ofReal (Z C f x) = ∫⁻ y, ENNReal.ofReal (f (joinP (x,y)) ^ 2) ∂C.plaw :=
  ofReal_integral_eq_lintegral_ofReal (int_sq C hf x) (Eventually.of_forall fun _ => sq_nonneg _)

lemma mk_good (hC : C.trace = 1) (hf : BL f) {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1)
    (hp : ∀ x, ∫⁻ y, bad (f (joinP (x,y))) ∂C.plaw ≤ ENNReal.ofReal b) :
    Good C f (1 - b) := by
  have hP : IsProbabilityMeasure C.plaw := ⟨C.plaw_univ.trans hC⟩
  refine ⟨hP, hf, sub_pos.2 hb', fun x => ?_⟩
  have h0 : 0 ≤ Z C f x := integral_nonneg fun _ => sq_nonneg _
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Z C f x) + ENNReal.ofReal b := by
    calc (1 : ℝ≥0∞) = ∫⁻ _y, 1 ∂C.plaw := by simp
      _ ≤ ∫⁻ y, ENNReal.ofReal (f (joinP (x,y)) ^ 2) + bad (f (joinP (x,y))) ∂C.plaw := by
          refine lintegral_mono fun y => ?_
          unfold bad
          split_ifs with h
          · exact le_add_self
          · rw [add_zero, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (not_lt.1 h))
      _ ≤ _ := by
          have hm : Measurable fun y => bad (f (joinP (x,y))) := meas_bad.comp (meas_join hf x)
          rw [lintegral_add_right _ hm, ofReal_Z C hf]
          exact add_le_add le_rfl (hp x)
  rw [← ENNReal.ofReal_add h0 hb, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg h0 hb)] at h1
  linarith

lemma goodA (h : CanScale C r R p) (ij : Fin K × Fin N) :
    Good C (first r R ij) (1 - p) :=
  mk_good h.trace (bl_first h.lt ij) h.nonneg (by linarith [h.nonneg, h.small]) (bad_first h ij)

lemma goodL (h : CanScale C r R p) (ij : Fin N × Fin N) :
    Good C (both r R ij) (1 - 2*p) :=
  mk_good h.trace (bl_both h.lt ij) (by linarith [h.nonneg]) h.small (bad_both h ij)


lemma join_dist (x x' : Fin K → X d) (y : Fin N → X d) :
    dist (joinP (x,y)) (joinP (x',y)) ≤ dist x x' := by
  refine (dist_pi_le_iff dist_nonneg).2 ?_
  rintro (i | j)
  · exact dist_le_pi_dist x x' i
  · simp

namespace Good

lemma Z_pos (h : Good C f a) (x : Fin K → X d) : 0 < Z C f x :=
  h.pos.trans_le (h.ge x)

lemma g_sq (h : Good C f a) (x : Fin K → X d) : g C f x ^ 2 = (Z C f x)⁻¹ := by
  unfold g
  rw [inv_pow, Real.sq_sqrt (h.Z_pos x).le]

lemma g_pos (h : Good C f a) (x : Fin K → X d) : 0 < g C f x :=
  inv_pos.2 (Real.sqrt_pos.2 (h.Z_pos x))

lemma bl_g (h : Good C f a) : BL (g C f) := by
  have := h.prob
  obtain ⟨L,hL⟩ := (h.bl.pow 2).1
  have hZ : LipschitzWith L (Z C f) := by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [dist_eq_norm]
    unfold Z
    rw [← integral_sub (int_sq C h.bl x) (int_sq C h.bl x')]
    refine (norm_integral_le_of_norm_le_const (C := L * dist x x')
      (Eventually.of_forall fun y => ?_)).trans (by simp)
    rw [← dist_eq_norm]
    exact (hL.dist_le_mul _ _).trans (by gcongr; exact join_dist _ _ _)
  let F : (Fin K → X d) → X 1 := fun x => Z C f x • coord 0
  have hF : LipschitzWith L F := by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    unfold F
    rw [dist_eq_norm, ← sub_smul, norm_smul, show ‖(coord 0 : X 1)‖ = 1 by simp, mul_one, ← dist_eq_norm]
    exact hZ.dist_le_mul _ _
  have hb := bl_gS (s := fun x : X 1 => max a ‖x‖) h.pos
    (fun _ => le_max_left _ _) (lipschitzWith_one_norm.const_max a)
  have e : g C f = gS (fun x : X 1 => max a ‖x‖) ∘ F := by
    ext1 x
    simp [g, gS, F, norm_smul, Real.norm_of_nonneg (h.Z_pos x).le, max_eq_right (h.ge x)]
  rw [e]; exact hb.comp hF

lemma bl_unit (h : Good C f a) : BL (unit C f) :=
  h.bl.mul (h.bl_g.comp GC.Scale.lip_inl)

lemma norm (h : Good C f a) (x : Fin K → X d) :
    ∫⁻ y, ENNReal.ofReal (unit C f (joinP (x,y)) ^ 2) ∂C.plaw = 1 := by
  change ∫⁻ y, ENNReal.ofReal ((f (joinP (x,y)) * g C f x) ^ 2) ∂C.plaw = 1
  simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_mul_const _ ((meas_join h.bl x).pow_const 2).ennreal_ofReal, ← ofReal_Z C h.bl,
    ← ENNReal.ofReal_mul (h.Z_pos x).le, h.g_sq, mul_inv_cancel₀ (h.Z_pos x).ne',
    ENNReal.ofReal_one]

end Good

end CanCut

namespace CanScale

open CanCut

lemma blA (h : CanScale C r R p) (ij : Fin K × Fin N) : BL (canA C r R ij) :=
  (goodA h ij).bl_unit

lemma bl (h : CanScale C r R p) (ij : Fin N × Fin N) : BL (canL C r R ij) :=
  (goodL h ij).bl_unit

lemma normA (h : CanScale C r R p) (i : Fin K) (j : Fin N) (x : Fin K → X d) :
    ∫⁻ y, ENNReal.ofReal (canA C r R (i,j) (joinP (x,y)) ^ 2) ∂C.plaw = 1 :=
  (goodA h (i,j)).norm x

lemma normL (h : CanScale C r R p) (i j : Fin N) (x : Fin N → X d) :
    ∫⁻ y, ENNReal.ofReal (canL C r R (i,j) (joinP (x,y)) ^ 2) ∂C.plaw = 1 :=
  (goodL h (i,j)).norm x

lemma norm (h : CanScale C r R p) (i : Fin N) (x : Fin N → X d) :
    ∑ j, ∫⁻ y, ENNReal.ofReal (canL C r R (i,j) (joinP (x,y)) ^ 2) ∂C.plaw = N := by
  simp [h.normL]

end CanScale


namespace CanCut

variable {f : (Fin K ⊕ Fin N → X d) → ℝ} {a : ℝ} {x : Fin K → X d}
  {G : (Fin K → X d) → ℝ}

/-- Joint differentiability with the second variable integrated against its position law. -/
lemma ae_diff (C : Comp d q s N) (hf : BL f) :
    ∀ᵐ x : Fin K → X d, ∀ᵐ y ∂C.plaw, DifferentiableAt ℝ f (joinP (x,y)) := by
  have hi : (volume : Measure (Fin K ⊕ Fin N → X d)).IsAddHaarMeasure := by
    rw [volume_pi]; infer_instance
  have hp : MeasurePreserving (joinP (d := d) (N := K) (K := N))
      ((volume : Measure (Fin K → X d)).prod (volume : Measure (Fin N → X d))) volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin K ⊕ Fin N => X d)
  have hh : ∀ᵐ x : Fin K → X d, ∀ᵐ y : Fin N → X d, DifferentiableAt ℝ f (joinP (x,y)) :=
    Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae hf.1.choose_spec.ae_differentiableAt)
  filter_upwards [hh] with x hx using C.plaw_ac.ae_le hx

lemma enorm2 (u : ℝ) : ‖u‖ₑ ^ 2 = ENNReal.ofReal (u ^ 2) := by
  rw [Flow.enorm_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]

/-- The integral of a gradient splits into integrals of its components. -/
lemma sum_grad (C : Comp d q s N) (hf : BL f) (x : Fin K → X d) :
    ∫⁻ y, gradSqP f (joinP (x,y)) ∂C.plaw =
      ∑ b, ∑ c, ∫⁻ y, ‖lineDeriv ℝ f (joinP (x,y)) (dirP b c)‖ₑ ^ 2 ∂C.plaw := by
  have hm : ∀ (b : Fin K ⊕ Fin N) (c : Fin d),
      Measurable fun y => ‖lineDeriv ℝ f (joinP (x,y)) (dirP b c)‖ₑ ^ 2 := fun b c =>
    ((measurable_lineDeriv hf.continuous).comp (measurable_joinP.comp
      measurable_prodMk_left)).eNorm.pow_const 2
  unfold gradSqP
  rw [lintegral_finsetSum _ fun b _ => Finset.measurable_fun_sum _ fun c _ => hm b c]
  exact Finset.sum_congr rfl fun b _ => lintegral_finsetSum _ fun c _ => hm b c

namespace Good

lemma orth (h : Good C f a)
    (hu : ∀ᵐ y ∂C.plaw, DifferentiableAt ℝ (unit C f) (joinP (x,y)))
    (l : Fin K) (c : Fin d) (A B : ℝ) :
    ∫⁻ y, ‖A * unit C f (joinP (x,y)) + B *
        lineDeriv ℝ (unit C f) (joinP (x,y)) (dirP (.inl l) c)‖ₑ ^ 2 ∂C.plaw =
      ‖A‖ₑ ^ 2 + ‖B‖ₑ ^ 2 *
        ∫⁻ y, ‖lineDeriv ℝ (unit C f) (joinP (x,y)) (dirP (.inl l) c)‖ₑ ^ 2 ∂C.plaw := by
  obtain ⟨⟨L,hL⟩,M,hM⟩ := h.bl_unit
  let v : Fin K → X d := dirP l c
  have hk := lintegral_sq_normalized (κ := C.plaw)
    (φ := fun t y => unit C f (joinP (x + t • v,y)))
    (φ' := fun y => lineDeriv ℝ (unit C f) (joinP (x,y)) (dirP (.inl l) c))
    (G := fun _ => (L : ℝ) * ‖v‖)
    (fun t => (meas_join h.bl_unit _).aemeasurable) ?_ (memLp_const _) ?_ ?_ ?_ A B
  · simp only [zero_smul, add_zero] at hk
    rw [hk]
    have hu2 : ∫⁻ y, ‖unit C f (joinP (x,y))‖ₑ ^ 2 ∂C.plaw = 1 := by
      simp_rw [enorm2]; exact h.norm x
    rw [hu2, mul_one]
  · simp only [zero_smul, add_zero]
    exact MemLp.of_bound (meas_join h.bl_unit x).aestronglyMeasurable M
      (Eventually.of_forall fun y => hM _)
  · intro t _
    refine Eventually.of_forall fun y => ?_
    beta_reduce
    rw [zero_smul, add_zero, ← Real.dist_eq]
    calc _ ≤ L * dist (x + t • v) x :=
          (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (join_dist _ _ _) L.2)
      _ = _ := by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; ring
  · filter_upwards [hu] with y hy
    have hd := (hy.lineDifferentiableAt (v := dirP (.inl l) c)).hasLineDerivAt
    unfold HasLineDerivAt at hd
    simp only [GC.Scale.joinP_add_inl] at hd
    exact hd
  · intro t _
    beta_reduce
    rw [h.norm, h.norm]

lemma lintegral_dunit (h : Good C f a) (hg : DifferentiableAt ℝ (g C f) x)
    (hf : ∀ᵐ y ∂C.plaw, DifferentiableAt ℝ f (joinP (x,y)))
    (hu : ∀ᵐ y ∂C.plaw, DifferentiableAt ℝ (unit C f) (joinP (x,y)))
    (l : Fin K) (c : Fin d) :
    ∫⁻ y, ‖lineDeriv ℝ (unit C f) (joinP (x,y)) (dirP (.inl l) c)‖ₑ ^ 2 ∂C.plaw ≤
      ‖g C f x‖ₑ ^ 2 * ∫⁻ y, ‖lineDeriv ℝ f (joinP (x,y)) (dirP (.inl l) c)‖ₑ ^ 2 ∂C.plaw := by
  let g' := lineDeriv ℝ (g C f) x (dirP l c)
  have key := h.orth hu l c (-(g' / g C f x)) 1
  rw [eNorm_one, one_pow, one_mul] at key
  refine le_add_self.trans (key.symm.le.trans (le_of_eq ?_))
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_congr_ae ?_
  filter_upwards [hf] with y hy
  have h1 := (hy.lineDifferentiableAt (v := dirP (.inl l) c)).hasLineDerivAt
  have h2 := (hg.lineDifferentiableAt (v := dirP l c)).hasLineDerivAt
  have hd : HasLineDerivAt ℝ (unit C f)
      (lineDeriv ℝ f (joinP (x,y)) (dirP (.inl l) c) * g C f x +
        f (joinP (x,y)) * g') (joinP (x,y)) (dirP (.inl l) c) := by
    unfold HasLineDerivAt at h1 h2 ⊢
    simp only [GC.Scale.joinP_add_inl] at h1 ⊢
    simpa only [zero_smul, add_zero] using! h1.fun_mul h2
  have eq : -(g' / g C f x) * unit C f (joinP (x,y)) + 1 *
      lineDeriv ℝ (unit C f) (joinP (x,y)) (dirP (.inl l) c) =
      g C f x * lineDeriv ℝ f (joinP (x,y)) (dirP (.inl l) c) := by
    rw [hd.lineDeriv]
    change -(g' / g C f x) * (f (joinP (x, y)) * g C f x) + _ = _
    have hp := h.g_pos x
    field_simp
    ring
  rw [eq, eNorm_mul, mul_pow]


/-- Pulling out the weight costs one full derivative of G, with no cross term. -/
lemma left_bound (h : Good C f a) (hg : DifferentiableAt ℝ (g C f) x)
    (hG : DifferentiableAt ℝ G x)
    (hf : ∀ᵐ y ∂C.plaw, DifferentiableAt ℝ f (joinP (x,y)))
    (hu : ∀ᵐ y ∂C.plaw, DifferentiableAt ℝ (unit C f) (joinP (x,y)))
    (l : Fin K) (c : Fin d) :
    ∫⁻ y, ‖lineDeriv ℝ (fun z => G (z ∘ Sum.inl) * unit C f z)
        (joinP (x,y)) (dirP (.inl l) c)‖ₑ ^ 2 ∂C.plaw ≤
      ‖lineDeriv ℝ G x (dirP l c)‖ₑ ^ 2 + (‖G x‖ₑ ^ 2 * ‖g C f x‖ₑ ^ 2) *
        ∫⁻ y, ‖lineDeriv ℝ f (joinP (x,y)) (dirP (.inl l) c)‖ₑ ^ 2 ∂C.plaw := by
  have key := h.orth hu l c (lineDeriv ℝ G x (dirP l c)) (G x)
  rw [mul_assoc]
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_right (h.lintegral_dunit hg hf hu l c) (‖G x‖ₑ ^ 2)))
  rw [← key]
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [hu] with y hy
  have h1 := (hG.lineDifferentiableAt (v := dirP l c)).hasLineDerivAt
  have h2 := (hy.lineDifferentiableAt (v := dirP (.inl l) c)).hasLineDerivAt
  have hd : HasLineDerivAt ℝ (fun z => G (z ∘ Sum.inl) * unit C f z)
      (lineDeriv ℝ G x (dirP l c) * unit C f (joinP (x,y)) +
        G x * lineDeriv ℝ (unit C f) (joinP (x,y)) (dirP (.inl l) c))
      (joinP (x,y)) (dirP (.inl l) c) := by
    unfold HasLineDerivAt at h1 h2 ⊢
    simp only [GC.Scale.joinP_add_inl] at h2 ⊢
    simpa only [zero_smul, add_zero] using! h1.fun_mul h2
  rw [hd.lineDeriv]

lemma right_bound (_h : Good C f a)
    (hf : ∀ᵐ y ∂C.plaw, DifferentiableAt ℝ f (joinP (x,y)))
    (G : (Fin K → X d) → ℝ) (l : Fin N) (c : Fin d) :
    ∫⁻ y, ‖lineDeriv ℝ (fun z => G (z ∘ Sum.inl) * unit C f z)
        (joinP (x,y)) (dirP (.inr l) c)‖ₑ ^ 2 ∂C.plaw =
      (‖G x‖ₑ ^ 2 * ‖g C f x‖ₑ ^ 2) *
        ∫⁻ y, ‖lineDeriv ℝ f (joinP (x,y)) (dirP (.inr l) c)‖ₑ ^ 2 ∂C.plaw := by
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_congr_ae ?_
  filter_upwards [hf] with y hy
  have h1 := (hy.lineDifferentiableAt (v := dirP (.inr l) c)).hasLineDerivAt
  have hd : HasLineDerivAt ℝ (fun z => G (z ∘ Sum.inl) * unit C f z)
      ((G x * g C f x) * lineDeriv ℝ f (joinP (x,y)) (dirP (.inr l) c))
      (joinP (x,y)) (dirP (.inr l) c) := by
    unfold HasLineDerivAt at h1 ⊢
    simp only [GC.Scale.joinP_add_inr] at h1 ⊢
    refine (h1.const_mul (G x * g C f x)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change G x * (f (joinP (x,y + t • dirP l c)) * g C f x) =
      (G x * g C f x) * f (joinP (x,y + t • dirP l c))
    ring
  rw [hd.lineDeriv, eNorm_mul, eNorm_mul, mul_pow, mul_pow]

theorem weighted (h : Good C f a) (hG : BL G) :
    ∀ᵐ x : Fin K → X d,
      ∫⁻ y, gradSqP (fun z => G (z ∘ Sum.inl) * unit C f z) (joinP (x,y)) ∂C.plaw ≤
        gradSqP G x + ENNReal.ofReal (G x ^ 2) *
          (ENNReal.ofReal a⁻¹ * ∫⁻ y, gradSqP f (joinP (x,y)) ∂C.plaw) := by
  have i1 : (volume : Measure (Fin K → X d)).IsAddHaarMeasure := by
    rw [volume_pi]; infer_instance
  have h1 : ∀ᵐ x : Fin K → X d, DifferentiableAt ℝ G x := hG.1.choose_spec.ae_differentiableAt
  have h2 : ∀ᵐ x : Fin K → X d, DifferentiableAt ℝ (g C f) x :=
    h.bl_g.1.choose_spec.ae_differentiableAt
  filter_upwards [h1, h2, ae_diff C h.bl, ae_diff C h.bl_unit] with x hx hg hf hu
  have h3 : BL (fun z => G (z ∘ Sum.inl) * unit C f z) :=
    (hG.comp GC.Scale.lip_inl).mul h.bl_unit
  refine le_trans (b := gradSqP G x + (‖G x‖ₑ ^ 2 * ‖g C f x‖ₑ ^ 2) *
      ∫⁻ y, gradSqP f (joinP (x,y)) ∂C.plaw) ?_ ?_
  · rw [sum_grad C h3, sum_grad C h.bl, Fintype.sum_sum_type, Fintype.sum_sum_type,
      mul_add, ← add_assoc]
    unfold gradSqP
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun c _ =>
        h.left_bound hg hx hf hu l c
    · exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun c _ =>
        (h.right_bound hf G l c).le
  · rw [enorm2, enorm2, h.g_sq, mul_assoc]
    gcongr <;> first | exact h.pos | exact h.ge x

end Good


lemma avg_arm (hr : r < R) {M : ℕ} {i : Fin K ⊕ Fin N} {e : Fin M → Fin K ⊕ Fin N}
    (he : ∀ k, e k ≠ i) {j : Fin M}
    (hb : ∀ x, ∫⁻ y, bad (arm r R i e j (joinP (x,y))) ∂C.plaw ≤ ENNReal.ofReal p) :
    ∀ᵐ x : Fin K → X d, ∫⁻ y, gradSqP (arm r R i e j) (joinP (x,y)) ∂C.plaw ≤
      ENNReal.ofReal (2 / (R-r)^2) * ENNReal.ofReal p := by
  filter_upwards [ae_diff C (bl_arm hr i e j)] with x hx
  refine le_trans ?_ (mul_le_mul_right (hb x) (ENNReal.ofReal _))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae (hx.mono fun y hy => grad_arm hr he hy)

lemma avg_first (h : CanScale C r R p) (ij : Fin K × Fin N) :
    ∀ᵐ x : Fin K → X d, ∫⁻ y, gradSqP (first r R ij) (joinP (x,y)) ∂C.plaw ≤
      ENNReal.ofReal (2 / (R-r)^2) * ENNReal.ofReal p :=
  avg_arm h.lt (fun _ => by simp) (bad_first h ij)

lemma avg_second (h : CanScale C r R p) (ij : Fin N × Fin N) :
    ∀ᵐ x : Fin N → X d, ∫⁻ y, gradSqP (second r R ij) (joinP (x,y)) ∂C.plaw ≤
      ENNReal.ofReal (2 / (R-r)^2) * ENNReal.ofReal p :=
  avg_arm h.lt (fun _ => by simp) (bad_second h ij)

lemma avg_both (h : CanScale C r R p) (ij : Fin N × Fin N) :
    ∀ᵐ x : Fin N → X d, ∫⁻ y, gradSqP (both r R ij) (joinP (x,y)) ∂C.plaw ≤
      ENNReal.ofReal (4*p / (R-r)^2) := by
  have h1 := bl_first (d := d) h.lt ij
  have h2 := bl_second (d := d) h.lt ij
  filter_upwards [avg_first h ij, avg_second h ij, ae_diff C h1, ae_diff C h2] with x ha hb hd hd'
  have hm : Measurable fun y => gradSqP (first r R ij) (joinP (x,y)) :=
    (measurable_gradSqP h1.continuous).comp (measurable_joinP.comp measurable_prodMk_left)
  refine le_trans (lintegral_mono_ae
    (Filter.Eventually.mono (hd.and hd') (fun _ hy => grad_both hy.1 hy.2))) ?_
  rw [lintegral_add_left hm]
  refine (add_le_add ha hb).trans (le_of_eq ?_)
  have hp := h.nonneg
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end CanCut

namespace CanScale

open CanCut

/-- The normalized one-sided factor A, with the derivative of the test weight. -/
lemma gradA (h : CanScale C r R p) {G : (Fin K → X d) → ℝ} (hG : BL G) (i : Fin K) (j : Fin N) :
    ∀ᵐ x : Fin K → X d, ∫⁻ y, gradSqP (fun z => G (z ∘ Sum.inl) * canA C r R (i,j) z)
        (joinP (x,y)) ∂C.plaw ≤ gradSqP G x + ENNReal.ofReal (G x ^ 2) *
      ENNReal.ofReal (2*p/((1-p)*(R-r)^2)) := by
  filter_upwards [(goodA h (i,j)).weighted hG, avg_first h (i,j)] with x hx hb
  refine hx.trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
  refine (mul_le_mul_right hb _).trans (le_of_eq ?_)
  have h1 : 0 < 1 - p := (goodA h (i,j)).pos
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / (R-r)^2),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [div_mul_eq_div_div]; ring

/-- The full normalized two-way exchange gradient, averaged in the second copy. -/
lemma gradL (h : CanScale C r R p) {G : (Fin N → X d) → ℝ} (hG : BL G) (i j : Fin N) :
    ∀ᵐ x : Fin N → X d, ∫⁻ y, gradSqP (fun z => G (z ∘ Sum.inl) * canL C r R (i,j) z)
        (joinP (x,y)) ∂C.plaw ≤ gradSqP G x + ENNReal.ofReal (G x ^ 2) *
      ENNReal.ofReal (4*p/((1-2*p)*(R-r)^2)) := by
  filter_upwards [(goodL h (i,j)).weighted hG, avg_both h (i,j)] with x hx hb
  refine hx.trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
  refine (mul_le_mul_right hb _).trans (le_of_eq ?_)
  have h1 : 0 < 1 - 2*p := (goodL h (i,j)).pos
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [div_mul_eq_div_div]; ring

lemma grad (h : CanScale C r R p) {G : (Fin N → X d) → ℝ} (hG : BL G) (i : Fin N) :
    ∀ᵐ x ∂C.plaw, ∑ j, ∫⁻ y, gradSqP (fun z => G (z ∘ Sum.inl) * canL C r R (i,j) z)
      (joinP (x,y)) ∂C.plaw ≤ (N : ℝ≥0∞) * (gradSqP G x + ENNReal.ofReal (G x ^ 2) *
        ENNReal.ofReal (4*p/((1-2*p)*(R-r)^2))) := by
  filter_upwards [C.plaw_ac.ae_le (ae_all_iff.2 (h.gradL hG i))] with x hx
  refine (Finset.sum_le_sum (fun j _ => hx j)).trans (le_of_eq ?_)
  simp [mul_add]

end CanScale

end GCOT

