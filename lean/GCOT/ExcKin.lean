import GCOT.ExcInsert

/-!
# Removal and insertion of a particle: the kinetic energies

The kinetic energy of the removed particles (`GC.sum_kinOne_loc`) and of the inserted particle (`insert_identity`). Both
contain the von Weizsäcker energy of `a √ρ`, which cancels in the variational inequality. What remains is the excess.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

namespace Flow

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν] {τ : Flow Z ν}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Multiplication by a bounded function which is Lipschitz along the flow. -/
lemma Reg.smul_bl {f : Z → E} (hf : τ.Reg f) {G : Z → ℝ} (hG : Measurable G) {M : ℝ} {L : ℝ≥0} (hM : ∀ z, |G z| ≤ M)
    (hL : ∀ t z, |G (τ.act t z) - G z| ≤ L * |t|) : τ.Reg fun z => G z • f z := by
  refine hf.smul_lip hG (C := M.toNNReal) (K := L) (fun z => ?_) fun k z => ?_
  · rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hM z)
  · have h0 : (0 : ℝ) < 2 ^ k := by positivity
    have h1 : |τ.dq k G z| ≤ L := by
      unfold dq
      rw [smul_eq_mul, abs_mul, abs_of_pos h0]
      refine (mul_le_mul_of_nonneg_left (hL (step k) z) h0.le).trans (le_of_eq ?_)
      have : (2 : ℝ) ^ k * |step k| = 1 := by
        unfold step
        rw [abs_of_pos (by positivity), ← mul_pow]; norm_num
      calc (2 : ℝ) ^ k * (L * |step k|) = L * ((2 : ℝ) ^ k * |step k|) := by ring
        _ = L := by rw [this, mul_one]
    rw [Real.eNorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    exact ENNReal.ofReal_coe_nnreal

end Flow

variable {d q K : ℕ} {s : Stat}

lemma norm_coord_le (c : Fin d) : ‖coord c‖ ≤ 1 := by
  unfold coord; simp

lemma bl_shift {a : X d → ℝ} {L : ℝ≥0} (hL : LipschitzWith L a) (c : Fin d) (t : ℝ) (x : X d) :
    |a (x + t • coord c) - a x| ≤ L * |t| := by
  have h := hL.dist_le_mul (x + t • coord c) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (norm_coord_le c)) L.2)

lemma ae_hasDerivAt_shift {a : X d → ℝ} {L : ℝ≥0} (hL : LipschitzWith L a) (c : Fin d) :
    ∀ᵐ x, HasDerivAt (fun t => a ((trFlow d (coord c)).act t x)) (lineDeriv ℝ a x (coord c)) 0 := by
  filter_upwards [hL.ae_lineDifferentiableAt (μ := volume) (coord c)] with x hx
  exact hx.hasLineDerivAt

/-! ### The removed particles -/

section remove

variable (Γ : GC d q s)

lemma GC.ob_energy_mul {a : X d → ℝ} (ha : Measurable a) (c : Fin d) :
    (Γ.obF c).energy (fun z => a z.2 • Γ.obV z)
      = ∑' p : PIdx, (Γ.paF p c).energy fun z => (a (z.2 p.2).1 : ℂ) * (Γ (p.1 + 1)).ψ z := by
  have hW : Measurable fun z : Γ.Ob × X d => a z.2 • Γ.obV z := (ha.comp measurable_snd).smul Γ.measurable_obV
  have hF : ∀ p : PIdx, Measurable fun z : (Γ (p.1 + 1)).Ω × (Fin (p.1 + 1) → Pt d q) =>
      (a (z.2 p.2).1 : ℂ) * (Γ (p.1 + 1)).ψ z := fun p =>
    (Complex.measurable_ofReal.comp (ha.comp (measurable_fst.comp ((measurable_pi_apply p.2).comp measurable_snd)))).mul
      (Γ (p.1 + 1)).meas
  have hact : ∀ (t : ℝ) (p : PIdx) (y : Γ.ObA p) (x : X d),
      a (x + t • coord c) • Γ.obV ((Γ.obF c).act t (⟨p, y⟩, x))
      = (a (((Γ.paF p c).act t (ins p.2 (y, x))).2 p.2).1 : ℂ)
        * (Γ (p.1 + 1)).ψ ((Γ.paF p c).act t (ins p.2 (y, x))) := by
    intro t p y x
    rw [Γ.ob_act, Complex.real_smul]
    congr 3
    have e : ((Γ.paF p c).act t (ins p.2 (y, x))) = ins p.2 (y, x + t • coord c) := (ins_shift _ _ _ _).symm
    rw [e]
    unfold ins; simp
  unfold Flow.energy
  rw [tsum_iSup_of_monotone fun p => Flow.quot_mono _ (hF p)]
  congr 1; ext1 k
  unfold Flow.quot Flow.incr
  rw [ENNReal.tsum_mul_left]
  congr 1
  have hm : Measurable fun z => ‖a ((Γ.obF c).act (step k) z).2 • Γ.obV ((Γ.obF c).act (step k) z)
      - a z.2 • Γ.obV z‖ₑ ^ 2 := ((hW.comp ((Γ.obF c).mp _).measurable).sub hW).eNorm.pow_const 2
  refine Γ.lintegral_ob hm (fun p z => ‖(a (((Γ.paF p c).act (step k) z).2 p.2).1 : ℂ)
      * (Γ (p.1 + 1)).ψ ((Γ.paF p c).act (step k) z) - (a (z.2 p.2).1 : ℂ) * (Γ (p.1 + 1)).ψ z‖ₑ ^ 2)
    (fun p => (((hF p).comp ((Γ.paF p c).mp _).measurable).sub (hF p)).eNorm.pow_const 2) fun p y x => ?_
  have h1 := hact (step k) p y x
  have h2 : a x • Γ.obV (⟨p, y⟩, x) = (a ((ins p.2 (y, x)).2 p.2).1 : ℂ) * (Γ (p.1 + 1)).ψ (ins p.2 (y, x)) := by
    rw [Complex.real_smul]
    congr 3
    unfold ins; simp
  show ‖a (x + step k • coord c) • Γ.obV ((Γ.obF c).act (step k) (⟨p, y⟩, x)) - a x • Γ.obV (⟨p, y⟩, x)‖ₑ ^ 2 = _
  rw [h1, h2]

/-- **The kinetic energy of the removed particles.** -/
theorem GC.sum_kinOne_loc (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) {a : X d → ℝ} {L : ℝ≥0} {M : ℝ}
    (hL : LipschitzWith L a) (hM : ∀ x, |a x| ≤ M) :
    ∑' n, ∑ i, kinOne (Γ n).μ i (fun z => (a (z.2 i).1 : ℂ) * (Γ n).ψ z)
      = (∫⁻ x, ENNReal.ofReal (a x ^ 2) * Γ.theta x) + weiz fun x => a x * Γ.sqrtD x := by
  have ham := hL.continuous.measurable
  have e1 : ∑' n, ∑ i, kinOne (Γ n).μ i (fun z => (a (z.2 i).1 : ℂ) * (Γ n).ψ z)
      = ∑ c, (Γ.obF c).energy fun z => a z.2 • Γ.obV z := by
    simp only [Γ.ob_energy_mul ham]
    have h1 : ∑ c, ∑' p : PIdx, (Γ.paF p c).energy (fun z => (a (z.2 p.2).1 : ℂ) * (Γ (p.1 + 1)).ψ z)
        = ∑' p : PIdx, ∑ c, (Γ.paF p c).energy (fun z => (a (z.2 p.2).1 : ℂ) * (Γ (p.1 + 1)).ψ z) :=
      (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
    rw [h1, tsum_pidx, tsum_drop (g := fun n => ∑ i, kinOne (Γ n).μ i (fun z => (a (z.2 i).1 : ℂ) * (Γ n).ψ z)) (by simp)]
    refine tsum_congr fun n => ?_
    unfold kinOne; rfl
  rw [e1]
  have hV := fun c => Γ.reg_ob hk hd c
  have hr := fun c => Γ.reg_sqrtD hk hd c
  have haV : ∀ c, (Γ.obF c).Reg fun z => a z.2 • Γ.obV z := fun c =>
    (hV c).smul_bl (ham.comp measurable_snd) (fun z => hM z.2) fun t z => bl_shift hL c t z.2
  have har : ∀ c, (trFlow d (coord c)).Reg fun x => a x * Γ.sqrtD x := fun c =>
    (hr c).smul_bl ham hM fun t z => bl_shift hL c t z
  have hmd : ∀ c, Measurable fun z => ‖(Γ.obF c).deriv (fun z => a z.2 • Γ.obV z) z‖ₑ ^ 2 := fun c =>
    (Flow.measurable_deriv _).eNorm.pow_const 2
  have hmr : ∀ c, Measurable fun x => ‖(trFlow d (coord c)).deriv (fun x => a x * Γ.sqrtD x) x‖ₑ ^ 2 := fun c =>
    (Flow.measurable_deriv _).eNorm.pow_const 2
  have hma : Measurable fun x => ENNReal.ofReal (a x ^ 2) := (ham.pow_const 2).ennreal_ofReal
  have key : ∀ c, (Γ.obF c).energy (fun z => a z.2 • Γ.obV z)
      = (∫⁻ x, ENNReal.ofReal (a x ^ 2) * Γ.thetaC c x) + (trFlow d (coord c)).energy fun x => a x * Γ.sqrtD x := by
    intro c
    have hm := hma.fun_mul (Γ.measurable_thetaC c)
    rw [← (haV c).lintegral_deriv, lintegral_prod_symm' _ (hmd c), ← (har c).lintegral_deriv,
      ← lintegral_add_left hm]
    refine lintegral_congr_ae ?_
    filter_upwards [Flow.loc_marg Γ.obM (hV c) (haV c) (har c) (ae_hasDerivAt_shift hL c), Γ.tauC_eq hk hd c] with x h1 h2
    rw [h2, mul_add, add_right_comm] at h1
    exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness))).1 h1
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← lintegral_finsetSum _ fun c _ => hma.fun_mul (Γ.measurable_thetaC c)]
  congr 1
  refine lintegral_congr fun x => ?_
  unfold GC.theta
  rw [Finset.mul_sum]

end remove

/-! ### The inserted particle -/

section insert

/-- The positions of one particle at `x` and of the others. -/
def atP (x : X d) (Y : Fin K → X d) : Fin 1 ⊕ Fin K → X d := Sum.elim (fun _ => x) Y

lemma measurable_atP : Measurable fun p : (Fin K → X d) × X d => atP p.2 p.1 := by
  refine Measurable.of_eval fun i => ?_
  rcases i with i | i
  · exact measurable_snd
  · exact (measurable_pi_apply i).comp measurable_fst

lemma dist_atP (x y : X d) (Y : Fin K → X d) : dist (atP x Y) (atP y Y) ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).2 ?_
  rintro (i | i)
  · exact le_rfl
  · show dist (Y i) (Y i) ≤ _
    rw [dist_self]; exact dist_nonneg

lemma atP_shift (x : X d) (Y : Fin K → X d) (c : Fin d) (t : ℝ) :
    atP (x + t • coord c) Y = atP x Y + t • dirP (Sum.inl 0) c := by
  ext1 i
  rcases i with i | i
  · rw [Subsingleton.elim i 0]; simp [atP, dirP]
  · simp [atP, dirP]

variable {r : X d → ℝ} (hr : Measurable r) (hr2 : ∫⁻ x, ‖r x‖ₑ ^ 2 ≠ ∞) (σ₀ : Fin q) (C : Comp d q s K)

/-- The law of the inserted particle and of the others. -/
lemma expect_insert {H : (Fin 1 ⊕ Fin K → X d) → ℝ≥0∞} (hH : Measurable H) :
    expect ((oneComp s hr hr2 σ₀).μ.prod C.μ) (tens (oneComp s hr hr2 σ₀).ψ C.ψ) (fun z => H (pos z))
      = ∫⁻ x, (∫⁻ Y, H (atP x Y) ∂C.plaw) * ‖r x‖ₑ ^ 2 := by
  have hHp : Measurable fun z : Fin 1 ⊕ Fin K → Pt d q => H (pos z) := hH.comp measurable_pos
  refine (expect_tens _ C hHp).trans ?_
  have hj : Measurable fun p : X d × (Fin K → X d) => H (atP p.1 p.2) :=
    (hH.comp measurable_atP).comp measurable_swap
  have hG : Measurable fun x => ∫⁻ Y, H (atP x Y) ∂C.plaw := hj.lintegral_prod_right'
  have hF : Measurable fun p : Pt d q => ∫⁻ Y, H (atP p.1 Y) ∂C.plaw := hG.comp measurable_fst
  have hF0 : Measurable fun z : Fin 1 → Pt d q => ∫⁻ Y, H (atP (z 0).1 Y) ∂C.plaw := hF.comp (measurable_pi_apply 0)
  rw [← oneComp_ex (s := s) hr hr2 σ₀ hF, ← Comp.lintegral_law _ hF0]
  refine lintegral_congr fun x => ?_
  have h2 : Measurable fun Y => H (atP (x 0).1 Y) := hj.comp measurable_prodMk_left
  unfold Comp.plaw
  rw [lintegral_map h2 measurable_pos]
  refine lintegral_congr fun y => ?_
  congr 1
  ext1 i
  rcases i with i | i
  · rw [Subsingleton.elim i 0]; rfl
  · rfl

/-- The kinetic energy of the inserted particle, in the direction `c`. -/
lemma energy_insert {α : (Fin 1 ⊕ Fin K → X d) → ℝ} (hα : Measurable α) (c : Fin d) :
    ((partFlow d q (Fin 1 ⊕ Fin K) (Sum.inl 0) (coord c)).prodRight ((oneComp s hr hr2 σ₀).μ.prod C.μ)).energy
        (fun z => (α (pos z.2) : ℂ) * tens (oneComp s hr hr2 σ₀).ψ C.ψ z)
      = ((trFlow d (coord c)).prodRight C.plaw).energy
        (fun p : (Fin K → X d) × X d => α (atP p.2 p.1) * r p.2) := by
  unfold Flow.energy
  congr 1; ext1 k
  unfold Flow.quot Flow.incr
  congr 1
  set v := step k • coord c with hv
  set D : (Fin K → X d) × X d → ℝ≥0∞ := fun p =>
    ‖α (atP (p.2 + v) p.1) * r (p.2 + v) - α (atP p.2 p.1) * r p.2‖ₑ ^ 2 with hD
  have hαr : Measurable fun p : (Fin K → X d) × X d => α (atP p.2 p.1) * r p.2 :=
    (hα.comp measurable_atP).mul (hr.comp measurable_snd)
  have hDm : Measurable D := by
    refine Measurable.pow_const (Measurable.eNorm ?_) 2
    exact (hαr.comp (g := fun p : (Fin K → X d) × X d => α (atP p.2 p.1) * r p.2)
      (f := fun p : (Fin K → X d) × X d => (p.1, p.2 + v)) (by fun_prop)).sub hαr
  set D' : Pt d q × (Fin K → X d) → ℝ≥0∞ := fun p => if p.1.2 = σ₀ then D (p.2, p.1.1) else 0 with hD'
  have hD'm : Measurable D' := by
    refine Measurable.ite ?_ (hDm.comp (by fun_prop)) measurable_const
    exact (measurable_snd.comp measurable_fst) (measurableSet_singleton σ₀)
  set H : ((oneComp s hr hr2 σ₀).Ω × (Fin 1 → Pt d q)) × (C.Ω × (Fin K → Pt d q)) → ℝ≥0∞ := fun p =>
    D' (p.1.2 0, pos p.2.2) * ‖C.ψ p.2‖ₑ ^ 2 with hH
  have hHm : Measurable H := by
    refine Measurable.mul (hD'm.comp ?_) (C.measurable_sq.comp measurable_snd)
    exact ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_pos.comp (measurable_snd.comp measurable_snd))
  have e1 : ∀ z : ((oneComp s hr hr2 σ₀).Ω × C.Ω) × (Fin 1 ⊕ Fin K → Pt d q),
      ‖(α (pos (moveOne (Sum.inl 0) v z.2)) : ℂ) * tens (oneComp s hr hr2 σ₀).ψ C.ψ (z.1, moveOne (Sum.inl 0) v z.2)
        - (α (pos z.2) : ℂ) * tens (oneComp s hr hr2 σ₀).ψ C.ψ z‖ₑ ^ 2 = H (unmix z) := by
    intro z
    have e := moveOne_inl_comp (ι₂ := Fin K) (0 : Fin 1) v z.2
    have p0 : pos z.2 = atP (z.2 (Sum.inl 0)).1 (pos (z.2 ∘ Sum.inr)) := by
      ext1 i
      rcases i with i | i
      · rw [Subsingleton.elim i 0]; rfl
      · rfl
    have p1 : pos (moveOne (Sum.inl 0) v z.2) = atP ((z.2 (Sum.inl 0)).1 + v) (pos (z.2 ∘ Sum.inr)) := by
      ext1 i
      rcases i with i | i
      · rw [Subsingleton.elim i 0]; simp [pos, atP, Pt.shift]
      · simp [pos, atP, moveOne_apply]
    unfold tens
    show ‖_ * ((oneComp s hr hr2 σ₀).ψ (z.1.1, moveOne (Sum.inl 0) v z.2 ∘ Sum.inl)
      * C.ψ (z.1.2, moveOne (Sum.inl 0) v z.2 ∘ Sum.inr)) - _‖ₑ ^ 2 = _
    rw [e.1, e.2, p0, p1]
    simp only [hH, hD', hD, unmix]
    show ‖_ * ((if (moveOne 0 v (z.2 ∘ Sum.inl) 0).2 = σ₀ then (r (moveOne 0 v (z.2 ∘ Sum.inl) 0).1 : ℂ) else 0) * _)
      - _ * ((if (z.2 (Sum.inl 0)).2 = σ₀ then (r (z.2 (Sum.inl 0)).1 : ℂ) else 0) * _)‖ₑ ^ 2 = _
    have m1 : (moveOne 0 v (z.2 ∘ Sum.inl) 0) = ((z.2 (Sum.inl 0)).1 + v, (z.2 (Sum.inl 0)).2) := by
      simp [Pt.shift]
    rw [m1]
    by_cases hσ : (z.2 (Sum.inl 0)).2 = σ₀
    · simp only [hσ, ite_true, Function.comp_apply]
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, eNorm_mul, mul_pow]
      congr 2
      rw [← enorm_ofReal']; push_cast; rfl
    · simp [hσ]
  have e2 : ∫⁻ z, H (unmix z) ∂(((oneComp s hr hr2 σ₀).μ.prod C.μ).prod (confMeas d q (Fin 1 ⊕ Fin K)))
      = ∫⁻ p, D p ∂(C.plaw.prod volume) := by
    rw [lintegral_unmix _ _ hHm]
    set F : Pt d q → ℝ≥0∞ := fun p => ∫⁻ Y, D' (p, Y) ∂C.plaw with hF
    have hFm : Measurable F := hD'm.lintegral_prod_right'
    have e3 : ∀ a : (oneComp s hr hr2 σ₀).Ω × (Fin 1 → Pt d q),
        ∫⁻ b, H (a, b) ∂(C.μ.prod (confMeas d q (Fin K))) = F (a.2 0) := by
      intro a
      have hm : Measurable fun Y => D' (a.2 0, Y) := hD'm.comp measurable_prodMk_left
      have hm' : Measurable fun y : Fin K → Pt d q => D' (a.2 0, pos y) := hm.comp measurable_pos
      simp only [hF]
      unfold Comp.plaw
      rw [lintegral_map hm measurable_pos, C.lintegral_law hm']
      rfl
    simp_rw [e3]
    refine (lintegral_one hFm).trans ?_
    rw [Finset.sum_eq_single σ₀]
    · rw [lintegral_prod_symm' _ hDm]
      refine lintegral_congr fun x => ?_
      simp only [hF, hD', ite_true]
    · intro σ _ hσ
      simp [hF, hD', hσ]
    · simp
  exact (lintegral_congr e1).trans e2

/-- The amplitude of the insertion at `x`: `a(x)² = ∫ α(x, Y)² dP(Y)`. -/
noncomputable def ampA' (P : Measure (Fin K → X d)) (α : (Fin 1 ⊕ Fin K → X d) → ℝ) : X d → ℝ :=
  Flow.marg P fun p : (Fin K → X d) × X d => α (atP p.2 p.1)

section amp

variable (P : Measure (Fin K → X d)) [IsFiniteMeasure P] {α : (Fin 1 ⊕ Fin K → X d) → ℝ} {L : ℝ≥0} {M : ℝ}
  (hL : LipschitzWith L α) (hM : ∀ x, |α x| ≤ M)
include hL hM

lemma measurable_atPα : Measurable fun p : (Fin K → X d) × X d => α (atP p.2 p.1) :=
  hL.continuous.measurable.comp measurable_atP

lemma memLp_atPα (x : X d) : MemLp (fun Y => α (atP x Y)) 2 P :=
  MemLp.of_bound ((measurable_atPα hL hM).comp measurable_prodMk_right).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun Y => by rw [Real.norm_eq_abs]; exact hM _)

lemma lintegral_atPα_ne_top (x : X d) : ∫⁻ Y, ‖α (atP x Y)‖ₑ ^ 2 ∂P ≠ ∞ := by
  rw [← Flow.norm_toLp_two (memLp_atPα P hL hM x)]; exact ENNReal.ofReal_ne_top

lemma ampA'_sq (x : X d) : ENNReal.ofReal (ampA' P α x ^ 2) = ∫⁻ Y, ENNReal.ofReal (α (atP x Y) ^ 2) ∂P := by
  have h := Flow.enorm_marg_sq P (fun p : (Fin K → X d) × X d => α (atP p.2 p.1)) x (lintegral_atPα_ne_top P hL hM x)
  rw [Flow.enorm_real_sq] at h
  simp_rw [← Flow.enorm_real_sq]
  rw [Flow.enorm_real_sq]
  exact h

lemma ampA'_lip : LipschitzWith (L * (√(P univ).toReal).toNNReal) (ampA' P α) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have n1 : ∀ x, ampA' P α x = ‖(memLp_atPα P hL hM x).toLp _‖ := fun x => (Flow.norm_toLp_marg _).symm
  rw [Real.dist_eq, n1 x, n1 y]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← MemLp.toLp_sub, Flow.norm_toLp_marg]
  have h1 : ∫⁻ Y, ‖((fun Y => α (atP x Y)) - fun Y => α (atP y Y)) Y‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal ((L * dist x y) ^ 2) * P univ := by
    rw [← lintegral_const]
    refine lintegral_mono fun Y => ?_
    show ‖α (atP x Y) - α (atP y Y)‖ₑ ^ 2 ≤ _
    rw [Flow.enorm_real_sq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs, ← Real.dist_eq]
    exact pow_le_pow_left₀ dist_nonneg ((hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (dist_atP x y Y) L.2)) 2
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h2
  refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  push_cast
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]; ring

lemma ampA'_nonneg (x : X d) : 0 ≤ ampA' P α x := Flow.marg_nonneg _ _ _

lemma ampA'_le (hM0 : 0 ≤ M) (x : X d) : |ampA' P α x| ≤ M * √(P univ).toReal := by
  rw [abs_of_nonneg (ampA'_nonneg P hL hM x)]
  have h1 : ∫⁻ Y, ‖α (atP x Y)‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (M ^ 2) * P univ := by
    rw [← lintegral_const]
    refine lintegral_mono fun Y => ?_
    rw [Flow.enorm_real_sq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h2
  refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM0]

end amp

/-- A function of the second variable. -/
lemma Flow.Reg.snd {Z P' : Type*} [MeasurableSpace Z] [MeasurableSpace P'] {ν : Measure Z} [SFinite ν] {τ : Flow Z ν}
    (μ : Measure P') [IsFiniteMeasure μ] {f : Z → ℝ} (hf : τ.Reg f) :
    (τ.prodRight μ).Reg fun p : P' × Z => f p.2 := by
  have hc : ∀ {F : Z → ℝ≥0∞}, Measurable F → ∫⁻ p, F p.2 ∂(μ.prod ν) = μ univ * ∫⁻ z, F z ∂ν := by
    intro F hF
    have hm : Measurable fun p : P' × Z => F p.2 := hF.comp measurable_snd
    rw [lintegral_prod _ hm.aemeasurable]
    show ∫⁻ _ : P', (∫⁻ z, F z ∂ν) ∂μ = _
    rw [lintegral_const, mul_comm]
  refine ⟨hf.meas.comp measurable_snd, ?_, ?_⟩
  · rw [hc (F := fun z => ‖f z‖ₑ ^ 2) (hf.meas.eNorm.pow_const 2)]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) hf.sq
  · have h : (τ.prodRight μ).energy (fun p : P' × Z => f p.2) = μ univ * τ.energy f := by
      unfold Flow.energy
      rw [ENNReal.mul_iSup]
      congr 1; ext1 k
      unfold Flow.quot Flow.incr
      rw [mul_left_comm]
      congr 1
      exact hc (F := fun z => ‖f (τ.act (step k) z) - f z‖ₑ ^ 2)
        (((hf.meas.comp (τ.mp _).measurable).sub hf.meas).eNorm.pow_const 2)
    rw [h]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) hf.en

/-- **The kinetic energy of the inserted particle.** -/
theorem insert_identity (hreg : ∀ c, (trFlow d (coord c)).Reg r) (hr0 : ∀ x, 0 ≤ r x)
    {α : (Fin 1 ⊕ Fin K → X d) → ℝ} {L : ℝ≥0} {M : ℝ} (hL : LipschitzWith L α) (hM : ∀ x, |α x| ≤ M) :
    kinOne ((oneComp s hr hr2 σ₀).μ.prod C.μ) (Sum.inl 0)
        (fun z => (α (pos z.2) : ℂ) * tens (oneComp s hr hr2 σ₀).ψ C.ψ z)
        + ∫⁻ x, gradSq (ampA' C.plaw α) x * ‖r x‖ₑ ^ 2
      = weiz (fun x => ampA' C.plaw α x * r x)
        + expect ((oneComp s hr hr2 σ₀).μ.prod C.μ) (tens (oneComp s hr hr2 σ₀).ψ C.ψ)
          fun z => gradOne α (Sum.inl 0) (pos z) := by
  set P := C.plaw with hP
  set a := ampA' P α with ha
  have hαm := hL.continuous.measurable
  have hG := measurable_atPα (K := K) hL hM
  have haL := ampA'_lip P hL hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have haM := ampA'_le P hL hM hM0
  set α' : Fin d → (Fin K → X d) × X d → ℝ := fun c p => lineDeriv ℝ α (atP p.2 p.1) (dirP (Sum.inl 0) c) with hα'
  have hα'm : ∀ c, Measurable (α' c) := fun c => (measurable_lineDeriv hL.continuous).comp measurable_atP
  have hlipY : ∀ Y : Fin K → X d, LipschitzWith L fun x => α (atP x Y) := fun Y =>
    LipschitzWith.of_dist_le_mul fun x y =>
      (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (dist_atP x y Y) L.2)
  have hder : ∀ c, ∀ Y : Fin K → X d, ∀ᵐ x, HasDerivAt (fun t => α (atP ((trFlow d (coord c)).act t x) Y)) (α' c (Y, x)) 0 := by
    intro c Y
    filter_upwards [ae_hasDerivAt_shift (hlipY Y) c] with x hx
    have e : lineDeriv ℝ (fun x => α (atP x Y)) x (coord c) = α' c (Y, x) := by
      simp only [hα']
      unfold lineDeriv
      congr 1; ext1 t
      exact congrArg α (atP_shift x Y c t)
    rw [← e]; exact hx
  have hv : ∀ c, ((trFlow d (coord c)).prodRight P).Reg fun p => α (atP p.2 p.1) * r p.2 := fun c =>
    ((hreg c).snd P).smul_bl hG (fun p => hM _) fun t p => bl_shift (hlipY p.1) c t p.2
  have hvp : ∀ c Y, (trFlow d (coord c)).Reg fun x => α (atP x Y) * r x := fun c Y =>
    (hreg c).smul_bl (hG.comp measurable_prodMk_left) (fun x => hM _) fun t x => bl_shift (hlipY Y) c t x
  have har : ∀ c, (trFlow d (coord c)).Reg fun x => a x * r x := fun c =>
    (hreg c).smul_bl haL.continuous.measurable haM fun t x => bl_shift haL c t x
  have hα2' : ∀ c x, ∫⁻ Y, ‖α' c (Y, x)‖ₑ ^ 2 ∂P ≠ ∞ := by
    intro c x
    have h1 : ∫⁻ Y, ‖α' c (Y, x)‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((L : ℝ) ^ 2) * P univ := by
      rw [← lintegral_const]
      refine lintegral_mono fun Y => ?_
      rw [Flow.enorm_sq_eq_ofReal]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      exact (norm_lineDeriv_le_of_lipschitz (𝕜 := ℝ) hL).trans (mul_le_of_le_one_right L.2 (norm_dirP _ c))
    exact ne_top_of_le_ne_top (by finiteness) h1
  have hmd : ∀ c, Measurable fun p => ‖((trFlow d (coord c)).prodRight P).deriv
      (fun p => α (atP p.2 p.1) * r p.2) p‖ₑ ^ 2 := fun c => (Flow.measurable_deriv _).eNorm.pow_const 2
  have hmr : ∀ c, Measurable fun x => ‖(trFlow d (coord c)).deriv (fun x => a x * r x) x‖ₑ ^ 2 := fun c =>
    (Flow.measurable_deriv _).eNorm.pow_const 2
  have hmg : ∀ c : Fin d, Measurable fun x => ‖lineDeriv ℝ a x (coord c)‖ₑ ^ 2 * ‖r x‖ₑ ^ 2 := fun c =>
    ((measurable_lineDeriv haL.continuous).eNorm.pow_const 2).mul (hr.eNorm.pow_const 2)
  have hmα : ∀ c, Measurable fun x => ∫⁻ Y, ‖α' c (Y, x)‖ₑ ^ 2 ∂P := fun c =>
    ((hα'm c).eNorm.pow_const 2).lintegral_prod_left'
  have hmα2 : ∀ c, Measurable fun x => (∫⁻ Y, ‖α' c (Y, x)‖ₑ ^ 2 ∂P) * ‖r x‖ₑ ^ 2 := fun c =>
    (hmα c).mul (hr.eNorm.pow_const 2)
  have key : ∀ c, ((trFlow d (coord c)).prodRight P).energy (fun p => α (atP p.2 p.1) * r p.2)
      + ∫⁻ x, ‖lineDeriv ℝ a x (coord c)‖ₑ ^ 2 * ‖r x‖ₑ ^ 2
      = (trFlow d (coord c)).energy (fun x => a x * r x) + ∫⁻ x, (∫⁻ Y, ‖α' c (Y, x)‖ₑ ^ 2 ∂P) * ‖r x‖ₑ ^ 2 := by
    intro c
    rw [← (hv c).lintegral_deriv, lintegral_prod_symm' _ (hmd c), ← (har c).lintegral_deriv,
      ← lintegral_add_right _ (hmg c), ← lintegral_add_right _ (hmα2 c)]
    refine lintegral_congr_ae ?_
    filter_upwards [Flow.loc_param P hG (hα'm c) (hreg c) (hv c) (hvp c) (hder c) (lintegral_atPα_ne_top P hL hM)
      (Filter.Eventually.of_forall (hα2' c)) (ampA'_nonneg P hL hM) hr0
      (fun x => by rw [ampA'_sq P hL hM]; simp_rw [Flow.enorm_real_sq]) (har c) (ae_hasDerivAt_shift haL c)] with x h1
    rw [Flow.enorm_real_sq (r x), mul_comm _ (ENNReal.ofReal _), mul_comm _ (ENNReal.ofReal _)]
    exact h1
  have e1 : kinOne ((oneComp s hr hr2 σ₀).μ.prod C.μ) (Sum.inl 0)
        (fun z => (α (pos z.2) : ℂ) * tens (oneComp s hr hr2 σ₀).ψ C.ψ z)
      = ∑ c, ((trFlow d (coord c)).prodRight P).energy (fun p => α (atP p.2 p.1) * r p.2) := by
    unfold kinOne
    exact Finset.sum_congr rfl fun c _ => energy_insert hr hr2 σ₀ C hαm c
  have e2 : ∫⁻ x, gradSq a x * ‖r x‖ₑ ^ 2 = ∑ c : Fin d, ∫⁻ x, ‖lineDeriv ℝ a x (coord c)‖ₑ ^ 2 * ‖r x‖ₑ ^ 2 := by
    rw [← lintegral_finsetSum _ fun c _ => hmg c]
    refine lintegral_congr fun x => ?_
    unfold gradSq; rw [Finset.sum_mul]
  have e3 : expect ((oneComp s hr hr2 σ₀).μ.prod C.μ) (tens (oneComp s hr hr2 σ₀).ψ C.ψ)
      (fun z => gradOne α (Sum.inl 0) (pos z)) = ∑ c, ∫⁻ x, (∫⁻ Y, ‖α' c (Y, x)‖ₑ ^ 2 ∂P) * ‖r x‖ₑ ^ 2 := by
    rw [expect_insert hr hr2 σ₀ C (measurable_gradOne hL.continuous _), ← lintegral_finsetSum _ fun c _ => hmα2 c]
    refine lintegral_congr fun x => ?_
    have hm : ∀ c, Measurable fun Y => ‖α' c (Y, x)‖ₑ ^ 2 := fun c =>
      ((hα'm c).comp measurable_prodMk_right).eNorm.pow_const 2
    rw [← Finset.sum_mul, ← lintegral_finsetSum _ fun c _ => hm c]
    rfl
  rw [e1, e2, e3, ← Finset.sum_add_distrib]
  unfold weiz
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => key c

end insert

end GCOT
