import GCOT.LocVar

/-!
# The cutoff around the particles of the second system

`β(x, Y) = ζ(d(x,Y)/ℓ(x))` with `ζ(s) = min(1, (s-1)₊)` and `d(x,Y) = min_k |x - y_k|`. It vanishes
when `Y` has a point at a distance at most `ℓ(x)` from `x` and is equal to `1` when there is no point
at a distance less than `2ℓ(x)`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### Gradients and directional bounds -/

/-- If the increments of `u` in the direction `∑ rₐ eₐ` are bounded by `Λ |r|`, then
`∑ₐ |∂_{eₐ} u|² ≤ Λ²`. -/
lemma sum_sq_lineDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Type*}
    [Fintype A] {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (e : A → E) {Λ : ℝ}
    (h : ∀ (r : A → ℝ) (t : ℝ), 0 < t → u (x + t • ∑ a, r a • e a) - u x ≤ t * (Λ * √(∑ a, r a ^ 2))) :
    ∑ a, (lineDeriv ℝ u x (e a)) ^ 2 ≤ Λ ^ 2 := by
  set r : A → ℝ := fun a => lineDeriv ℝ u x (e a) with hr
  set S := ∑ a, r a ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : lineDeriv ℝ u x (∑ a, r a • e a) = S := by
    rw [hu.lineDeriv_eq_fderiv, map_sum, hS]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, ← hu.lineDeriv_eq_fderiv, pow_two]
  have h2 := (hu.lineDifferentiableAt (v := ∑ a, r a • e a)).hasLineDerivAt
  rw [h1] at h2
  have h3 := tendsto_slope_step h2
  have h4 : S ≤ Λ * √S := by
    refine le_of_tendsto' h3 fun k => ?_
    rw [inv_mul_le_iff₀ (step_pos k)]
    have := h r (step k) (step_pos k)
    simpa using this
  have h5 := Real.sq_sqrt hS0
  have h6 := Real.sqrt_nonneg S
  rcases h6.eq_or_lt with h7 | h7
  · have : S = 0 := by rw [← h5, ← h7]; ring
    rw [this]; positivity
  · have h8 : √S ≤ Λ := by
      by_contra hcon
      nlinarith [not_le.1 hcon]
    calc S = √S ^ 2 := h5.symm
      _ ≤ Λ ^ 2 := pow_le_pow_left₀ h6 h8 2

/-! ### The function `ξ = 1 - ζ` -/

/-- `ξ(ρ, ℓ) = min(1, (2 - ρ/ℓ)₊)`. -/
noncomputable def xi (ρ ℓ : ℝ) : ℝ := min 1 (2 * tentR ρ (2 * ℓ))

lemma xi_nonneg (ρ ℓ : ℝ) : 0 ≤ xi ρ ℓ := le_min zero_le_one (by linarith [tentR_nonneg ρ (2 * ℓ)])
lemma xi_le_one (ρ ℓ : ℝ) : xi ρ ℓ ≤ 1 := min_le_left _ _

lemma xi_eq_one {ρ ℓ : ℝ} (hℓ : 0 < ℓ) (h : ρ ≤ ℓ) : xi ρ ℓ = 1 := by
  unfold xi tentR
  refine min_eq_left ?_
  have : ρ / (2 * ℓ) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith [le_max_right 0 (1 - ρ / (2 * ℓ))]

lemma xi_eq_zero {ρ ℓ : ℝ} (hℓ : 0 < ℓ) (h : 2 * ℓ ≤ ρ) : xi ρ ℓ = 0 := by
  unfold xi
  rw [tentR_of_le (by positivity) h, mul_zero]; exact min_eq_right zero_le_one

lemma xi_sub_le {ρ ρ' ℓ ℓ' : ℝ} (hρ' : 0 ≤ ρ') (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') :
    xi ρ ℓ - xi ρ' ℓ' ≤ (|ρ - ρ'| + 4 * |ℓ - ℓ'|) / ℓ := by
  have h1 := tentR_sub_le (ρ := ρ) hρ' (by positivity : 0 < 2 * ℓ) (by positivity : 0 < 2 * ℓ')
  have e : (|ρ - ρ'| + 2 * |2 * ℓ - 2 * ℓ'|) / (2 * ℓ) = (|ρ - ρ'| + 4 * |ℓ - ℓ'|) / ℓ / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; field_simp; ring
  rw [e] at h1
  have h0 : 0 ≤ (|ρ - ρ'| + 4 * |ℓ - ℓ'|) / ℓ := by positivity
  set R := (|ρ - ρ'| + 4 * |ℓ - ℓ'|) / ℓ
  rw [sub_le_iff_le_add]
  unfold xi
  rcases le_total 1 (2 * tentR ρ' (2 * ℓ')) with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)

/-! ### The cutoff -/

section bet

variable {d K : ℕ} {ℓ : X d → ℝ}

/-- `sup_k ξ(|x - y_k|, ℓ(x))`, equal to `0` if there is no particle. -/
noncomputable def supXi (ℓ : X d → ℝ) (x : X d) (y : Fin K → X d) : ℝ≥0 :=
  Finset.univ.sup fun k => (xi ‖x - y k‖ (ℓ x)).toNNReal

/-- The cutoff `β(x, Y)`. -/
noncomputable def bet (ℓ : X d → ℝ) (x : X d) (y : Fin K → X d) : ℝ := 1 - (supXi ℓ x y : ℝ)

lemma supXi_le_one (x : X d) (y : Fin K → X d) : supXi ℓ x y ≤ 1 := by
  unfold supXi
  refine Finset.sup_le fun k _ => ?_
  rw [Real.toNNReal_le_iff_le_coe]; exact xi_le_one _ _

lemma xi_le_supXi (x : X d) (y : Fin K → X d) (k : Fin K) :
    xi ‖x - y k‖ (ℓ x) ≤ (supXi ℓ x y : ℝ) := by
  have h : (xi ‖x - y k‖ (ℓ x)).toNNReal ≤ supXi ℓ x y :=
    Finset.le_sup (f := fun k => (xi ‖x - y k‖ (ℓ x)).toNNReal) (Finset.mem_univ k)
  exact Real.toNNReal_le_iff_le_coe.1 h

lemma supXi_le {x : X d} {y : Fin K → X d} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, xi ‖x - y k‖ (ℓ x) ≤ c) : (supXi ℓ x y : ℝ) ≤ c := by
  have : supXi ℓ x y ≤ ⟨c, hc⟩ := Finset.sup_le fun k _ => Real.toNNReal_le_iff_le_coe.2 (h k)
  exact this

lemma bet_nonneg (x : X d) (y : Fin K → X d) : 0 ≤ bet ℓ x y := by
  unfold bet
  have : (supXi ℓ x y : ℝ) ≤ 1 := by exact_mod_cast supXi_le_one x y
  linarith

lemma bet_le_one (x : X d) (y : Fin K → X d) : bet ℓ x y ≤ 1 := by
  unfold bet; linarith [(supXi ℓ x y).coe_nonneg]

lemma abs_bet_le_one (x : X d) (y : Fin K → X d) : |bet ℓ x y| ≤ 1 := by
  rw [abs_of_nonneg (bet_nonneg x y)]; exact bet_le_one x y

/-- The cutoff vanishes if there is a particle close to `x`. -/
lemma bet_eq_zero (hℓ : ∀ x, 0 < ℓ x) {x : X d} {y : Fin K → X d} {k : Fin K}
    (h : dist x (y k) ≤ ℓ x) : bet ℓ x y = 0 := by
  refine le_antisymm ?_ (bet_nonneg x y)
  have h1 := xi_le_supXi (ℓ := ℓ) x y k
  rw [xi_eq_one (hℓ x) (by rwa [← dist_eq_norm])] at h1
  unfold bet; linarith

/-- If the cutoff is not `1`, there is a particle at a distance less than `2ℓ(x)`. -/
lemma exists_of_bet_lt_one (hℓ : ∀ x, 0 < ℓ x) {x : X d} {y : Fin K → X d} (h : bet ℓ x y < 1) :
    ∃ k, dist x (y k) < 2 * ℓ x := by
  by_contra hcon
  push Not at hcon
  have h1 : (supXi ℓ x y : ℝ) ≤ 0 := supXi_le le_rfl fun k => by
    rw [xi_eq_zero (hℓ x) (by rw [← dist_eq_norm]; exact hcon k)]
  unfold bet at h; linarith

lemma bet_comp_perm (x : X d) (y : Fin K → X d) (σ : Equiv.Perm (Fin K)) :
    bet ℓ x (y ∘ σ) = bet ℓ x y := by
  unfold bet supXi
  congr 2
  refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.sup_le fun k _ => ?_)
  · exact Finset.le_sup (f := fun k => (xi ‖x - y k‖ (ℓ x)).toNNReal) (Finset.mem_univ (σ k))
  · have := Finset.le_sup (f := fun k => (xi ‖x - (y ∘ σ) k‖ (ℓ x)).toNNReal)
      (Finset.mem_univ (σ.symm k))
    simpa using this

/-- The increments of the cutoff. Only the length `ℓ(x)` at the starting point enters. -/
lemma bet_sub_le (hℓ : ∀ x, 0 < ℓ x) {x x' : X d} {y y' : Fin K → X d} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, ‖x - x'‖ + ‖y k - y' k‖ + 4 * |ℓ x - ℓ x'| ≤ c * ℓ x) :
    bet ℓ x' y' - bet ℓ x y ≤ c := by
  unfold bet
  have h1 : (supXi ℓ x y : ℝ) ≤ supXi ℓ x' y' + c := by
    refine supXi_le (by positivity) fun k => ?_
    have h2 := xi_sub_le (ρ := ‖x - y k‖) (norm_nonneg (x' - y' k)) (hℓ x) (hℓ x')
    have h3 : |‖x - y k‖ - ‖x' - y' k‖| ≤ ‖x - x'‖ + ‖y k - y' k‖ := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show x - y k - (x' - y' k) = (x - x') - (y k - y' k) by abel]
      exact norm_sub_le _ _
    have h4 : (|‖x - y k‖ - ‖x' - y' k‖| + 4 * |ℓ x - ℓ x'|) / ℓ x ≤ c := by
      rw [div_le_iff₀ (hℓ x)]; linarith [h k]
    linarith [xi_le_supXi (ℓ := ℓ) x' y' k]
  linarith

/-- The Lipschitz constant of the cutoff does not depend on the number of particles. -/
lemma abs_bet_sub_le {m : ℝ} {L : ℝ≥0} (hm : 0 < m) (hmℓ : ∀ x, m ≤ ℓ x) (hL : LipschitzWith L ℓ)
    (p p' : X d × (Fin K → X d)) :
    |bet ℓ p.1 p.2 - bet ℓ p'.1 p'.2| ≤ (2 + 4 * L) / m * dist p p' := by
  have hℓ : ∀ x, 0 < ℓ x := fun x => hm.trans_le (hmℓ x)
  have main : ∀ p p' : X d × (Fin K → X d),
      bet ℓ p'.1 p'.2 - bet ℓ p.1 p.2 ≤ (2 + 4 * L) / m * dist p p' := by
    intro p p'
    refine bet_sub_le hℓ (by positivity) fun k => ?_
    have h1 : ‖p.1 - p'.1‖ ≤ dist p p' := by rw [← dist_eq_norm]; exact le_max_left _ _
    have h2 : ‖p.2 k - p'.2 k‖ ≤ dist p p' := by
      rw [← dist_eq_norm]; exact (dist_le_pi_dist _ _ k).trans (le_max_right _ _)
    have h3 : |ℓ p.1 - ℓ p'.1| ≤ L * dist p p' := by
      rw [← Real.dist_eq]
      exact (hL.dist_le_mul _ _).trans (by gcongr; exact le_max_left _ _)
    calc _ ≤ (2 + 4 * L) * dist p p' := by linarith
      _ = (2 + 4 * L) / m * dist p p' * m := by field_simp
      _ ≤ _ := by gcongr; exact hmℓ _
  rw [abs_le]
  have h1 := main p p'
  have h2 := main p' p
  rw [dist_comm] at h2
  constructor <;> linarith

lemma bl_bet {m : ℝ} {L : ℝ≥0} (hm : 0 < m) (hmℓ : ∀ x, m ≤ ℓ x) (hL : LipschitzWith L ℓ) :
    BL fun p : X d × (Fin K → X d) => bet ℓ p.1 p.2 :=
  ⟨⟨((2 + 4 * L) / m).toNNReal, LipschitzWith.of_dist_le_mul fun p p' => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact abs_bet_sub_le hm hmℓ hL p p'⟩, 1, fun p => abs_bet_le_one _ _⟩

/-- The directions in `ℝ^d × (ℝ^d)^K`. -/
noncomputable def dirB (K : ℕ) : Fin d ⊕ (Fin K × Fin d) → X d × (Fin K → X d)
  | .inl c => (coord c, 0)
  | .inr (k, c) => (0, dirP k c)

/-- **The gradient of the cutoff**: `|∇_{x,Y} β|² ≤ (1 + (1+4L)²)/ℓ(x)²`, and the gradient vanishes
where `β = 1`. -/
lemma sum_sq_lineDeriv_bet_le {L : ℝ≥0} (hℓ : ∀ x, 0 < ℓ x) (hL : LipschitzWith L ℓ)
    {p : X d × (Fin K → X d)}
    (hp : DifferentiableAt ℝ (fun p : X d × (Fin K → X d) => bet ℓ p.1 p.2) p) :
    ∑ a, (lineDeriv ℝ (fun p : X d × (Fin K → X d) => bet ℓ p.1 p.2) p (dirB K a)) ^ 2
      ≤ if bet ℓ p.1 p.2 < 1 then (1 + (1 + 4 * L) ^ 2) / ℓ p.1 ^ 2 else 0 := by
  split_ifs with h1
  · have hsq : (√(1 + (1 + 4 * (L : ℝ)) ^ 2) / ℓ p.1) ^ 2 = (1 + (1 + 4 * L) ^ 2) / ℓ p.1 ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [← hsq]
    have hpos := hℓ p.1
    refine sum_sq_lineDeriv_le hp _ fun r t ht => ?_
    set h : X d := ∑ c, r (Sum.inl c) • coord c with hh
    set H : Fin K → X d := fun k => ∑ c, r (Sum.inr (k, c)) • coord c with hH
    have e1 : ∑ a, r a • dirB (d := d) K a = (h, H) := by
      rw [Fintype.sum_sum_type]
      have a1 : ∑ c, r (Sum.inl c) • dirB (d := d) K (Sum.inl c) = (h, 0) := by
        simp only [dirB, Prod.smul_mk, smul_zero]
        rw [hh]; ext1
        · rw [Prod.fst_sum]
        · rw [Prod.snd_sum]; simp
      have a2 : ∑ b : Fin K × Fin d, r (Sum.inr b) • dirB (d := d) K (Sum.inr b) = (0, H) := by
        simp only [dirB, Prod.smul_mk, smul_zero]
        ext1
        · rw [Prod.fst_sum]; simp
        · rw [Prod.snd_sum]
          ext1 k
          rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
          · simp [dirP, hH]
          · intro k' _ hk'; simp [dirP, hk'.symm]
          · simp
      rw [a1, a2]; simp
    have hnorm : ∀ g : Fin d → ℝ, ‖∑ c, g c • (coord c : X d)‖ ^ 2 = ∑ c, g c ^ 2 := by
      intro g
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single c]
      · simp
      · intro b _ hb; simp [hb.symm]
      · simp
    rw [e1]
    refine bet_sub_le hℓ (by positivity) fun k => ?_
    simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply]
    rw [sub_add_cancel_left, sub_add_cancel_left, norm_neg, norm_neg, norm_smul, norm_smul,
      Real.norm_of_nonneg ht.le]
    have h2 : |ℓ p.1 - ℓ (p.1 + t • h)| ≤ L * (t * ‖h‖) := by
      have := hL.dist_le_mul p.1 (p.1 + t • h)
      rw [Real.dist_eq, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht.le] at this
      exact this
    have h3 : ‖h‖ ^ 2 + ‖H k‖ ^ 2 ≤ ∑ a, r a ^ 2 := by
      rw [Fintype.sum_sum_type, hh, hnorm, hH]
      simp only [hnorm]
      gcongr
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun k => ∑ c, r (Sum.inr (k, c)) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have h4 : (1 + 4 * (L : ℝ)) * ‖h‖ + ‖H k‖
        ≤ √(1 + (1 + 4 * (L : ℝ)) ^ 2) * √(∑ a, r a ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      calc _ ≤ (1 + (1 + 4 * (L : ℝ)) ^ 2) * (‖h‖ ^ 2 + ‖H k‖ ^ 2) := by
            nlinarith [sq_nonneg (‖h‖ - (1 + 4 * (L : ℝ)) * ‖H k‖)]
        _ ≤ _ := by gcongr
    calc t * ‖h‖ + t * ‖H k‖ + 4 * |ℓ p.1 - ℓ (p.1 + t • h)|
        ≤ t * ((1 + 4 * (L : ℝ)) * ‖h‖ + ‖H k‖) := by linarith
      _ ≤ t * (√(1 + (1 + 4 * (L : ℝ)) ^ 2) * √(∑ a, r a ^ 2)) := by gcongr
      _ = _ := by field_simp
  · refine le_of_eq (Finset.sum_eq_zero fun a _ => ?_)
    have h2 : bet ℓ p.1 p.2 = 1 := le_antisymm (bet_le_one _ _) (not_lt.1 h1)
    have h3 := (hp.lineDifferentiableAt (v := dirB K a)).hasLineDerivAt
    have h4 : IsLocalMax (fun t : ℝ => bet ℓ (p + t • dirB K a).1 (p + t • dirB K a).2) 0 := by
      refine Eventually.of_forall fun t => ?_
      simp only [zero_smul, add_zero]
      rw [h2]; exact bet_le_one _ _
    have := h4.hasDerivAt_eq_zero h3
    rw [this]; simp

end bet
end GCOT
