import GCOT.Fermi
import GCOT.PosType

/-!
# Exchange monotonicity for fermions

`exchangeBound_fermion`: the inequality of `thm:qmonot` for fermions, where the exchange term `𝔛_θ`
is estimated by `|𝔛_θ| ≤ ∬ w m_θ ρ_N ⊗ ρ_K`, and
`exchangeBound_fermion_posType`: the same inequality when `w` is of positive type, where `𝔛_θ ≥ 0`.

These two bounds are used in the applications. The inequality with the exact exchange term is in
`GCOT.FermiExact`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### The weight of a pair of particles of the two systems -/

section pair

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : Type} [MeasurableSpace P]

/-- Exchange of the positions of two particles. -/
def swp (i j : ι) (y : P × (ι → Pt d q)) : P × (ι → Pt d q) := (y.1, y.2 ∘ Equiv.swap i j)

/-- The weight of a pair of particles belonging to the two different systems. -/
noncomputable def excP (θ : X d → ℝ) (f : P × (ι → Pt d q) → ℂ) (i j : ι)
    (y : P × (ι → Pt d q)) : ℝ :=
  1 / 2 * (Real.cos (θ (y.2 i).1) ^ 2 * Real.sin (θ (y.2 j).1) ^ 2
        + Real.sin (θ (y.2 i).1) ^ 2 * Real.cos (θ (y.2 j).1) ^ 2)
      * (‖f y‖ ^ 2 + ‖f (swp i j y)‖ ^ 2)
    - 1 / 2 * (Real.sin (2 * θ (y.2 i).1) * Real.sin (2 * θ (y.2 j).1))
      * (f y * conj (f (swp i j y))).re

variable {τ₀ : ι → Bool} {f : P × (ι → Pt d q) → ℂ}

lemma famW_swap (hf : AntiSp τ₀ f) {i j : ι} (hij : i ≠ j) (y : P × (ι → Pt d q)) :
    famW τ₀ f (τ₀ ∘ Equiv.swap i j) y = -f (swp i j y) := by
  have h := famW_comp hf τ₀ (Equiv.swap i j) y.1 (y.2 ∘ Equiv.swap i j)
  have e : (y.2 ∘ Equiv.swap i j) ∘ Equiv.swap i j = y.2 := by ext1 k; simp
  rw [e, famW_self hf, Equiv.Perm.sign_swap hij] at h
  unfold swp
  simpa using h

lemma pairK_eq (hf : AntiSp τ₀ f) (θ : X d → ℝ) {i j : ι} (hij : i ≠ j) (h : τ₀ i ≠ τ₀ j)
    (y : P × (ι → Pt d q)) : pairK θ τ₀ f i j τ₀ y = ENNReal.ofReal (excP θ f i j y) := by
  unfold pairK
  rw [ite_eq_right h]
  unfold excH excP
  simp only [famW_swap hf hij, famW_self hf, norm_neg, map_neg, mul_neg, Complex.neg_re]
  rw [sub_eq_add_neg]

lemma excP_comm (θ : X d → ℝ) (f : P × (ι → Pt d q) → ℂ) (i j : ι) (y : P × (ι → Pt d q)) :
    excP θ f j i y = excP θ f i j y := by
  unfold excP swp
  rw [Equiv.swap_comm j i]; ring

variable (μ : Measure P) [SFinite μ]

lemma measurePreserving_swp (i j : ι) :
    MeasurePreserving (swp (P := P) (d := d) (q := q) i j) (μ.prod (confMeas d q ι))
      (μ.prod (confMeas d q ι)) :=
  (MeasurePreserving.id μ).prod (measurePreserving_relabel (Equiv.swap i j))

lemma mTh_comm (θ : X d → ℝ) (x y : X d) : mTh θ x y = mTh θ y x := by
  unfold mTh; exact congrArg ENNReal.ofReal (by ring)

lemma ofReal_exc_le {m A B E : ℝ} (hm : 0 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hE : -(1 / 2 * m * (A + B)) ≤ E) :
    ENNReal.ofReal (1 / 2 * m * (A + B) - E)
      ≤ ENNReal.ofReal m * ENNReal.ofReal A + ENNReal.ofReal m * ENNReal.ofReal B := by
  rw [← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma excP_le (θ : X d → ℝ) (f : P × (ι → Pt d q) → ℂ) (i j : ι) (y : P × (ι → Pt d q)) :
    ENNReal.ofReal (excP θ f i j y)
      ≤ mTh θ (y.2 i).1 (y.2 j).1 * ‖f y‖ₑ ^ 2
        + mTh θ (y.2 i).1 (y.2 j).1 * ‖f (swp i j y)‖ₑ ^ 2 := by
  rw [Flow.enorm_sq_eq_ofReal, Flow.enorm_sq_eq_ofReal]
  exact ofReal_exc_le (by positivity) (by positivity) (by positivity)
    (abs_le.1 (abs_exc_le (θ (y.2 i).1) (θ (y.2 j).1) (f y) (f (swp i j y)))).1

/-- Comparison of integrals by integrating two of the variables first. -/
lemma lintegral_le_of_pair {F G : P × (ι → Pt d q) → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    {i j : ι} (hij : i ≠ j)
    (h : ∀ p z, ∫⁻ x, ∫⁻ y, F (p, Function.update (Function.update z i x) j y)
          ∂(ptMeas d q) ∂(ptMeas d q)
        ≤ ∫⁻ x, ∫⁻ y, G (p, Function.update (Function.update z i x) j y)
          ∂(ptMeas d q) ∂(ptMeas d q)) :
    ∫⁻ y, F y ∂(μ.prod (confMeas d q ι)) ≤ ∫⁻ y, G y ∂(μ.prod (confMeas d q ι)) := by
  rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ hG.aemeasurable]
  refine lintegral_mono fun p => ?_
  have hFp : Measurable fun z => F (p, z) := hF.comp measurable_prodMk_left
  have hGp : Measurable fun z => G (p, z) := hG.comp measurable_prodMk_left
  refine lintegral_le_of_lmarginal_le (μ := fun _ => ptMeas d q) {i, j} hFp hGp fun z => ?_
  have hne : i ∉ ({j} : Finset ι) := by simpa using hij
  rw [lmarginal_insert _ hFp hne, lmarginal_insert _ hGp hne]
  simp_rw [lmarginal_singleton]
  exact h p z

/-- The general bound on the exchange term. -/
lemma lintegral_excP_le {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hfm : Measurable f) {θ : X d → ℝ} (hθ : Measurable θ) (i j : ι) :
    ∫⁻ y, w ((y.2 i).1 - (y.2 j).1) * ENNReal.ofReal (excP θ f i j y) ∂(μ.prod (confMeas d q ι))
      ≤ 2 * ∫⁻ y, w ((y.2 i).1 - (y.2 j).1) * mTh θ (y.2 i).1 (y.2 j).1 * ‖f y‖ₑ ^ 2
          ∂(μ.prod (confMeas d q ι)) := by
  set G : P × (ι → Pt d q) → ℝ≥0∞ := fun y =>
    w ((y.2 i).1 - (y.2 j).1) * mTh θ (y.2 i).1 (y.2 j).1 * ‖f y‖ₑ ^ 2 with hG
  have hGm : Measurable G := by
    have h1 : Measurable fun y : P × (ι → Pt d q) => w ((y.2 i).1 - (y.2 j).1) :=
      hw.comp (by fun_prop)
    have h2 : Measurable fun y : P × (ι → Pt d q) => mTh θ (y.2 i).1 (y.2 j).1 :=
      (measurable_mTh hθ).comp (f := fun y : P × (ι → Pt d q) => ((y.2 i).1, (y.2 j).1))
        (by fun_prop)
    exact (h1.mul h2).mul (hfm.eNorm.pow_const 2)
  have h1 : ∫⁻ y, G (swp i j y) ∂(μ.prod (confMeas d q ι)) = ∫⁻ y, G y ∂(μ.prod (confMeas d q ι)) :=
    (measurePreserving_swp μ i j).lintegral_comp hGm
  have h2 : ∀ y, w ((y.2 i).1 - (y.2 j).1) * ENNReal.ofReal (excP θ f i j y)
      ≤ G y + G (swp i j y) := by
    intro y
    refine (mul_le_mul_right (excP_le θ f i j y) _).trans (le_of_eq ?_)
    have e1 : (swp i j y).2 i = y.2 j := by simp [swp]
    have e2 : (swp i j y).2 j = y.2 i := by simp [swp]
    simp only [hG, e1, e2]
    rw [← hwe ((y.2 j).1 - (y.2 i).1), neg_sub, mTh_comm θ (y.2 j).1]
    ring
  calc _ ≤ ∫⁻ y, (G y + G (swp i j y)) ∂(μ.prod (confMeas d q ι)) := lintegral_mono h2
    _ = _ := by rw [lintegral_add_left hGm, h1, two_mul]

end pair

/-! ### Product states -/

section product

variable {d q N K : ℕ} {P P' : Type} [MeasurableSpace P] [MeasurableSpace P']

lemma antiSp_tens (C : Comp d q .fermion N) (C' : Comp d q .fermion K) :
    AntiSp (Sum.isLeft : Fin N ⊕ Fin K → Bool) (tens C.ψ C'.ψ) := by
  intro ρ hρ p z
  have h1 : Set.MapsTo ρ (Set.range (Sum.inl : Fin N → Fin N ⊕ Fin K)) (Set.range Sum.inl) := by
    rintro _ ⟨a, rfl⟩
    have := congrFun hρ (Sum.inl a)
    simp only [Function.comp_apply, Sum.isLeft_inl] at this
    obtain ⟨b, hb⟩ := Sum.isLeft_iff.1 this
    exact ⟨b, hb.symm⟩
  obtain ⟨⟨σ₁, σ₂⟩, hσ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl h1
  have h2 : ρ = Equiv.Perm.sumCongr σ₁ σ₂ := hσ.symm
  subst h2
  have e1 : (z ∘ (Equiv.Perm.sumCongr σ₁ σ₂ : Equiv.Perm (Fin N ⊕ Fin K))) ∘ Sum.inl
      = (z ∘ Sum.inl) ∘ σ₁ := by ext1 k; simp
  have e2 : (z ∘ (Equiv.Perm.sumCongr σ₁ σ₂ : Equiv.Perm (Fin N ⊕ Fin K))) ∘ Sum.inr
      = (z ∘ Sum.inr) ∘ σ₂ := by ext1 k; simp
  unfold tens
  rw [e1, e2, C.symm, C'.symm, Equiv.Perm.sign_sumCongr]
  simp only [Stat.sgn]
  push_cast
  ring

/-- For an interaction of positive type the exchange term has the good sign. -/
lemma lintegral_excP_le_posType (μ : Measure P) [SFinite μ] (μ' : Measure P') [SFinite μ']
    {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hp : PosType w) {ψ : P × (Fin N → Pt d q) → ℂ} {ψ' : P' × (Fin K → Pt d q) → ℂ}
    (hψ : Measurable ψ) (hψ' : Measurable ψ') {θ : X d → ℝ} (hθ : Measurable θ) (j : Fin N)
    (k : Fin K) :
    ∫⁻ y, w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1)
        * ENNReal.ofReal (excP θ (tens ψ ψ') (Sum.inl j) (Sum.inr k) y)
        ∂((μ.prod μ').prod (confMeas d q (Fin N ⊕ Fin K)))
      ≤ ∫⁻ y, w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1)
        * mTh θ (y.2 (Sum.inl j)).1 (y.2 (Sum.inr k)).1 * ‖tens ψ ψ' y‖ₑ ^ 2
          ∂((μ.prod μ').prod (confMeas d q (Fin N ⊕ Fin K))) := by
  set f := tens ψ ψ' with hf
  have hfm : Measurable f := measurable_tens hψ hψ'
  set ν := μ.prod μ'
  -- symmetrize the right side
  set G : (P × P') × (Fin N ⊕ Fin K → Pt d q) → ℝ≥0∞ := fun y =>
    w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1)
        * mTh θ (y.2 (Sum.inl j)).1 (y.2 (Sum.inr k)).1 * ‖f y‖ₑ ^ 2 with hG
  let mR : ((P × P') × (Fin N ⊕ Fin K → Pt d q)) → ℝ := fun y =>
    Real.cos (θ (y.2 (Sum.inl j)).1) ^ 2 * Real.sin (θ (y.2 (Sum.inr k)).1) ^ 2
      + Real.sin (θ (y.2 (Sum.inl j)).1) ^ 2 * Real.cos (θ (y.2 (Sum.inr k)).1) ^ 2
  have hswpm : Measurable (swp (P := P × P') (d := d) (q := q) (Sum.inl j : Fin N ⊕ Fin K)
      (Sum.inr k)) := (measurePreserving_swp ν _ _).measurable
  have hwm : Measurable fun y : (P × P') × (Fin N ⊕ Fin K → Pt d q) =>
      w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1) := hw.comp (by fun_prop)
  have ht1 : Measurable fun y : (P × P') × (Fin N ⊕ Fin K → Pt d q) => θ (y.2 (Sum.inl j)).1 :=
    hθ.comp (by fun_prop)
  have ht2 : Measurable fun y : (P × P') × (Fin N ⊕ Fin K → Pt d q) => θ (y.2 (Sum.inr k)).1 :=
    hθ.comp (by fun_prop)
  have hmR : Measurable mR := by
    simp only [mR]; fun_prop
  have hf2 : Measurable fun y => f (swp (Sum.inl j) (Sum.inr k) y) := hfm.comp hswpm
  let A : ((P × P') × (Fin N ⊕ Fin K → Pt d q)) → ℝ := fun y =>
    1 / 2 * mR y * (‖f y‖ ^ 2 + ‖f (swp (Sum.inl j) (Sum.inr k) y)‖ ^ 2)
  have hAm : Measurable A := by
    have h1 := hfm.norm
    have h2 := hf2.norm
    simp only [A]; fun_prop
  have hGm : Measurable G := by
    have h2 : Measurable fun y : (P × P') × (Fin N ⊕ Fin K → Pt d q) =>
        mTh θ (y.2 (Sum.inl j)).1 (y.2 (Sum.inr k)).1 :=
      (measurable_mTh hθ).comp (f := fun y : (P × P') × (Fin N ⊕ Fin K → Pt d q) =>
        ((y.2 (Sum.inl j)).1, (y.2 (Sum.inr k)).1)) (by fun_prop)
    exact (hwm.mul h2).mul (hfm.eNorm.pow_const 2)
  have hsym : ∫⁻ y, G y ∂(ν.prod (confMeas d q (Fin N ⊕ Fin K)))
      = ∫⁻ y, w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1) * ENNReal.ofReal (A y)
        ∂(ν.prod (confMeas d q (Fin N ⊕ Fin K))) := by
    have h1 : ∫⁻ y, G (swp (Sum.inl j) (Sum.inr k) y) ∂(ν.prod (confMeas d q (Fin N ⊕ Fin K)))
        = ∫⁻ y, G y ∂(ν.prod (confMeas d q (Fin N ⊕ Fin K))) :=
      (measurePreserving_swp ν _ _).lintegral_comp hGm
    have h2 : ∀ y, w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1) * ENNReal.ofReal (A y)
        = 2⁻¹ * (G y + G (swp (Sum.inl j) (Sum.inr k) y)) := by
      intro y
      have e1 : (swp (Sum.inl j) (Sum.inr k) y).2 (Sum.inl j) = y.2 (Sum.inr k) := by simp [swp]
      have e2 : (swp (Sum.inl j) (Sum.inr k) y).2 (Sum.inr k) = y.2 (Sum.inl j) := by simp [swp]
      have h3 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      have hmn : 0 ≤ mR y := by simp only [mR]; positivity
      have h4 : mTh θ (y.2 (Sum.inl j)).1 (y.2 (Sum.inr k)).1 = ENNReal.ofReal (mR y) := rfl
      simp only [hG, e1, e2]
      rw [← hwe ((y.2 (Sum.inr k)).1 - (y.2 (Sum.inl j)).1), neg_sub,
        mTh_comm θ (y.2 (Sum.inr k)).1, h4, h3, Flow.enorm_sq_eq_ofReal, Flow.enorm_sq_eq_ofReal]
      have h5 : ENNReal.ofReal (A y) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (mR y)
          * (ENNReal.ofReal (‖f y‖ ^ 2)
            + ENNReal.ofReal (‖f (swp (Sum.inl j) (Sum.inr k) y)‖ ^ 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      rw [h5]; ring
    simp_rw [h2]
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hGm, h1, ← two_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  rw [hsym]
  -- integrate over the two particles only
  have hEm : Measurable fun y => excP θ f (Sum.inl j) (Sum.inr k) y := by
    have h1 := hfm.norm
    have h2 := hf2.norm
    have h5 : Measurable fun y => (f y * conj (f (swp (Sum.inl j) (Sum.inr k) y))).re :=
      Complex.measurable_re.comp (hfm.mul (Complex.continuous_conj.measurable.comp hf2))
    unfold excP
    fun_prop
  have hF1 : Measurable fun y : (P × P') × (Fin N ⊕ Fin K → Pt d q) =>
      w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1)
        * ENNReal.ofReal (excP θ f (Sum.inl j) (Sum.inr k) y) := hwm.mul hEm.ennreal_ofReal
  have hF2 : Measurable fun y : (P × P') × (Fin N ⊕ Fin K → Pt d q) =>
      w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1) * ENNReal.ofReal (A y) :=
    hwm.mul hAm.ennreal_ofReal
  refine lintegral_le_of_pair ν hF1 hF2 (i := Sum.inl j) (j := Sum.inr k) (by simp) fun p z => ?_
  -- the two functions
  let a : Pt d q → ℂ := fun x => ψ (p.1, Function.update (z ∘ Sum.inl) j x)
  let b : Pt d q → ℂ := fun x => ψ' (p.2, Function.update (z ∘ Sum.inr) k x)
  have ham : Measurable a := hψ.comp (measurable_const.prodMk (measurable_update _))
  have hbm : Measurable b := hψ'.comp (measurable_const.prodMk (measurable_update _))
  let Z : Pt d q → Pt d q → Fin N ⊕ Fin K → Pt d q := fun x y =>
    Function.update (Function.update z (Sum.inl j) x) (Sum.inr k) y
  have hZ1 : ∀ x y, Z x y (Sum.inl j) = x := fun x y => by simp [Z]
  have hZ2 : ∀ x y, Z x y (Sum.inr k) = y := fun x y => by simp [Z]
  have hfZ : ∀ x y, f (p, Z x y) = a x * b y := by
    intro x y
    simp only [hf, tens, a, b, Z]
    congr 3
    · ext1 i
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    · ext1 i
      by_cases h : i = k
      · subst h; simp
      · simp [h]
  have hfZ' : ∀ x y, f (swp (Sum.inl j) (Sum.inr k) (p, Z x y)) = a y * b x := by
    intro x y
    rw [← hfZ y x]
    unfold swp
    congr 2
    ext1 i
    by_cases h1 : i = Sum.inl j
    · subst h1; simp [hZ1, hZ2]
    · by_cases h2 : i = Sum.inr k
      · subst h2; simp [hZ1, hZ2]
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp [Z, h1, h2]
  let S : Pt d q → ℝ := fun x => Real.sin (2 * θ x.1)
  have hSm : Measurable S := by
    have : Measurable fun x : Pt d q => θ x.1 := hθ.comp measurable_fst
    simp only [S]; fun_prop
  -- `h = S a conj b / √2`
  let H : Pt d q → ℂ := fun x => a x * conj (b x)
  have hHm : Measurable H := ham.mul (Complex.continuous_conj.measurable.comp hbm)
  let c : ℝ := √(1 / 2)
  have hc : c * c = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  let h₁ : Pt d q → ℝ := fun x => c * (S x * (H x).re)
  let h₂ : Pt d q → ℝ := fun x => c * (S x * (H x).im)
  have key := PosType.exchange_le hw hwe hp (h₁ := h₁) (h₂ := h₂)
    ((hSm.mul (Complex.measurable_re.comp hHm)).const_mul c)
    ((hSm.mul (Complex.measurable_im.comp hHm)).const_mul c)
    (A := fun x y => A (p, Z x y)) ?_ ?_
  · refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
    · refine lintegral_congr fun x => lintegral_congr fun y => ?_
      show w ((Z x y (Sum.inl j)).1 - (Z x y (Sum.inr k)).1)
        * ENNReal.ofReal (excP θ f (Sum.inl j) (Sum.inr k) (p, Z x y)) = _
      rw [hZ1, hZ2]
      congr 2
      simp only [excP, A, mR, hZ1, hZ2, hfZ, hfZ', h₁, h₂, S, H]
      congr 1
      simp only [Complex.mul_re, Complex.mul_im, map_mul, Complex.conj_re, Complex.conj_im]
      linear_combination (-(Real.sin (2 * θ x.1) * Real.sin (2 * θ y.1))
        * (((a x).re * (b x).re + (a x).im * (b x).im) * ((a y).re * (b y).re + (a y).im * (b y).im)
          + ((a x).im * (b x).re - (a x).re * (b x).im)
            * ((a y).im * (b y).re - (a y).re * (b y).im))) * hc
    · refine lintegral_congr fun x => lintegral_congr fun y => ?_
      show _ = w ((Z x y (Sum.inl j)).1 - (Z x y (Sum.inr k)).1) * ENNReal.ofReal (A (p, Z x y))
      rw [hZ1, hZ2]
  · refine hAm.comp (measurable_const.prodMk ?_)
    refine Measurable.of_eval fun i => ?_
    by_cases h2 : i = Sum.inr k
    · subst h2; simp only [hZ2]; exact measurable_snd
    · by_cases h1 : i = Sum.inl j
      · subst h1; simp only [hZ1]; exact measurable_fst
      · simp only [Z, Function.update_of_ne h1, Function.update_of_ne h2]; exact measurable_const
  · intro x y
    simp only [A, mR, hZ1, hZ2, hfZ, hfZ', h₁, h₂]
    have hcs : |(H x).re| * |(H y).re| + |(H x).im| * |(H y).im| ≤ ‖H x‖ * ‖H y‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have e1 : ∀ u : ℂ, ‖u‖ ^ 2 = |u.re| ^ 2 + |u.im| ^ 2 := fun u => by
        rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
      rw [mul_pow, e1, e1]
      nlinarith [sq_nonneg (|(H x).re| * |(H y).im| - |(H x).im| * |(H y).re|)]
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hS := abs_sin_two_mul_le (θ x.1) (θ y.1)
    have hn : ‖H x‖ * ‖H y‖ ≤ 1 / 2 * (‖a x * b y‖ ^ 2 + ‖a y * b x‖ ^ 2) := by
      simp only [H, norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖a x‖ * ‖b y‖ - ‖a y‖ * ‖b x‖)]
    simp only [abs_mul, abs_of_nonneg hc0]
    calc _ = (c * c) * (|S x| * |S y|) * (|(H x).re| * |(H y).re| + |(H x).im| * |(H y).im|) := by
          ring
      _ ≤ (c * c) * (|S x| * |S y|) * (‖H x‖ * ‖H y‖) := by gcongr
      _ = |1 / 2 * (Real.sin (2 * θ x.1) * Real.sin (2 * θ y.1))| * (‖H x‖ * ‖H y‖) := by
          rw [hc, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ (Real.cos (θ x.1) ^ 2 * Real.sin (θ y.1) ^ 2
            + Real.sin (θ x.1) ^ 2 * Real.cos (θ y.1) ^ 2)
          * (1 / 2 * (‖a x * b y‖ ^ 2 + ‖a y * b x‖ ^ 2)) := by gcongr
      _ = _ := by ring

/-- The weight of the interaction for the original species. -/
lemma intG_tens {w : X d → ℝ≥0∞} (hwe : ∀ x, w (-x) = w x) (θ : X d → ℝ)
    {f : P × (Fin N ⊕ Fin K → Pt d q) → ℂ} (hf : AntiSp (Sum.isLeft : Fin N ⊕ Fin K → Bool) f)
    (y : P × (Fin N ⊕ Fin K → Pt d q)) :
    intG w θ Sum.isLeft f Sum.isLeft y
      = (sameSum w θ (y.2 ∘ Sum.inl) + sameSum w θ (y.2 ∘ Sum.inr)) * ‖f y‖ₑ ^ 2
        + 2 * ∑ j, ∑ k, w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1)
          * ENNReal.ofReal (excP θ f (Sum.inl j) (Sum.inr k) y) := by
  have he : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (i : κ) (g : κ → ℝ≥0∞),
      ∑ j ∈ Finset.univ.erase i, g j = ∑ j, if j ≠ i then g j else 0 := by
    intro κ _ _ i g
    rw [← Finset.filter_ne' , Finset.sum_filter]
  have hll : ∀ i j : Fin N, pairK θ Sum.isLeft f (Sum.inl i) (Sum.inl j) Sum.isLeft y
      = nTh θ (y.2 (Sum.inl i)).1 (y.2 (Sum.inl j)).1 * ‖f y‖ₑ ^ 2 := by
    intro i j
    unfold pairK
    rw [ite_eq_left (by simp), famW_self hf]
  have hrr : ∀ i j : Fin K, pairK θ Sum.isLeft f (Sum.inr i) (Sum.inr j) Sum.isLeft y
      = nTh θ (y.2 (Sum.inr i)).1 (y.2 (Sum.inr j)).1 * ‖f y‖ₑ ^ 2 := by
    intro i j
    unfold pairK
    rw [ite_eq_left (by simp), famW_self hf]
  have hlr : ∀ (j : Fin N) (k : Fin K),
      pairK θ Sum.isLeft f (Sum.inl j) (Sum.inr k) Sum.isLeft y
        = ENNReal.ofReal (excP θ f (Sum.inl j) (Sum.inr k) y) := fun j k =>
    pairK_eq hf θ (by simp) (by simp) y
  have hrl : ∀ (k : Fin K) (j : Fin N),
      pairK θ Sum.isLeft f (Sum.inr k) (Sum.inl j) Sum.isLeft y
        = ENNReal.ofReal (excP θ f (Sum.inl j) (Sum.inr k) y) := fun k j => by
    rw [pairK_eq hf θ (by simp) (by simp) y, excP_comm]
  unfold intG sameSum
  simp_rw [he, Fintype.sum_sum_type]
  simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, ite_true,
    Function.comp_apply, hll, hrr, hlr, hrl]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap : ∑ k : Fin K, ∑ j : Fin N, w ((y.2 (Sum.inr k)).1 - (y.2 (Sum.inl j)).1)
        * ENNReal.ofReal (excP θ f (Sum.inl j) (Sum.inr k) y)
      = ∑ j : Fin N, ∑ k : Fin K, w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1)
        * ENNReal.ofReal (excP θ f (Sum.inl j) (Sum.inr k) y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← hwe ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1), neg_sub]
  rw [hswap, two_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul, ← mul_assoc]
  ring

end product

/-! ### The exchange monotonicity -/

/-- Exchange monotonicity for fermions, before normalizing the components. The constant `a` comes
from the estimate of the exchange term. -/
theorem exchange_aux_fermion {d q : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) (N K : ℕ)
    {θ : X d → ℝ} {L : ℝ≥0} (hθ : LipschitzWith L θ) {a : ℝ≥0∞}
    (hX : ∀ (j : Fin N) (k : Fin K),
      ∫⁻ y, w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1)
        * ENNReal.ofReal (excP θ (tens (Γ N).ψ (Γ K).ψ) (Sum.inl j) (Sum.inr k) y)
        ∂(((Γ N).μ.prod (Γ K).μ).prod (confMeas d q (Fin N ⊕ Fin K)))
      ≤ a * ∫⁻ y, w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1)
        * mTh θ (y.2 (Sum.inl j)).1 (y.2 (Sum.inr k)).1 * ‖tens (Γ N).ψ (Γ K).ψ y‖ₑ ^ 2
          ∂(((Γ N).μ.prod (Γ K).μ).prod (confMeas d q (Fin N ⊕ Fin K)))) :
    (Γ K).trace * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ N).pair
        + (Γ N).trace * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ K).pair
      ≤ 2 * (ENNReal.ofReal (ħ ^ 2) * ((Γ K).trace * ∫⁻ x, gradSq θ x ∂(Γ N).dens
          + (Γ N).trace * ∫⁻ x, gradSq θ x ∂(Γ K).dens))
        + a * (2 * ∫⁻ x, ∫⁻ y, w (x - y) * mTh θ x y ∂(Γ K).dens ∂(Γ N).dens) := by
  have hθm := hθ.continuous.measurable
  set C := Γ N with hC
  set C' := Γ K with hC'
  set μ := C.μ.prod C'.μ
  set f := tens C.ψ C'.ψ with hf
  have hfm : Measurable f := measurable_tens C.meas C'.meas
  have hfa : AntiSp (Sum.isLeft : Fin N ⊕ Fin K → Bool) f := antiSp_tens C C'
  have hfmass : mass μ f = C.trace * C'.trace := mass_tens C C'
  have hffin : mass μ f ≠ ∞ := by
    rw [hfmass]; exact ENNReal.mul_ne_top C.trace_ne_top C'.trace_ne_top
  -- the normalization
  set m := orb (Sum.isLeft : Fin N ⊕ Fin K → Bool) with hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast orb_pos _
  let c : ℂ := ((√(m : ℝ))⁻¹ : ℝ)
  have hc : ‖c‖ₑ ^ 2 * (m : ℝ≥0∞) = 1 := by
    rw [Flow.enorm_sq_eq_ofReal]
    have h1 : ‖c‖ ^ 2 = (m : ℝ)⁻¹ := by
      rw [Complex.norm_real, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [h1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hm0.ne', ENNReal.ofReal_one]
  let g : (Fin N ⊕ Fin K → Bool) → (C.Ω × C'.Ω) × (Fin N ⊕ Fin K → Pt d q) → ℂ :=
    fun τ y => c * famV θ Sum.isLeft f τ y
  have hgm : ∀ τ, Measurable (g τ) := fun τ => (measurable_famV hθm hfm τ).const_mul c
  have hge : ∀ τ F, expect μ (g τ) F = ‖c‖ₑ ^ 2 * expect μ (famV θ Sum.isLeft f τ) F := by
    intro τ F
    unfold expect
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun y => ?_
    simp only [g]
    rw [eNorm_mul, mul_pow]; ring
  have hgk : ∀ τ, kin μ (g τ) = ‖c‖ₑ ^ 2 * kin μ (famV θ Sum.isLeft f τ) := by
    intro τ
    unfold kin kinOne
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => Flow.energy_const_mul _ _ _
  have hsumF : ∀ {F : (Fin N ⊕ Fin K → Pt d q) → ℝ≥0∞}, Measurable F →
      (∀ (ρ : Equiv.Perm (Fin N ⊕ Fin K)) z, F (z ∘ ρ) = F z) →
      ∑ τ, expect μ (g τ) F = expect μ f F := by
    intro F hF hFs
    simp_rw [hge]
    rw [← Finset.mul_sum, sum_expect_famV μ hfa hfm hθm hF hFs, ← mul_assoc, hc, one_mul]
  have hadm : ∀ τ, Stat.fermion.Adm (spSet τ) (g τ) ∧ Stat.fermion.Adm (spSet τ)ᶜ (g τ) := by
    intro τ
    obtain ⟨h1, h2⟩ := famV_adm hfa θ τ
    refine ⟨fun π hπ p z => ?_, fun π hπ p z => ?_⟩
    · simp only [g]; rw [h1 π hπ p z]; ring
    · simp only [g]; rw [h2 π hπ p z]; ring
  -- the variational inequality
  have key := h.master hw hwe N K μ spSet (f := g) hgm (fun τ => (hadm τ).1)
    (fun τ => (hadm τ).2)
    (by
      simp_rw [mass_eq_expect]
      rw [hsumF measurable_one fun _ _ => rfl, mul_comm, ← hfmass, mass_eq_expect])
    (by
      intro φ hφ
      rw [hsumF (measurable_oneSum hφ _) fun ρ z => Equiv.sum_comp ρ fun i => φ (z i).1]
      exact expect_tens_oneSum C C' hφ)
  -- the kinetic energy
  have hgr := measurable_gradSq hθ.continuous
  have hkin : ∑ τ, kin μ (g τ) ≤ (C'.trace * C.kinetic + C.trace * C'.kinetic)
      + (C'.trace * ∫⁻ x, gradSq θ x ∂C.dens + C.trace * ∫⁻ x, gradSq θ x ∂C'.dens) := by
    have e1 : kin μ f = C'.trace * C.kinetic + C.trace * C'.kinetic := by
      rw [hf, kin_tens C.μ C'.μ C.meas C'.meas, mul_comm]; rfl
    rw [← expect_tens_oneSum C C' hgr, ← e1]
    simp_rw [hgk]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_right (sum_kin_famV_le μ hfm hffin hfa hθ) _).trans (le_of_eq ?_)
    rw [← mul_assoc, hc, one_mul]
  -- the interaction
  have hnm := measurable_nTh hθm
  have hmm := measurable_mTh hθm
  have hsm : ∀ n : ℕ, Measurable (sameSum (q := q) (n := n) w θ) := by
    intro n
    have h1 : ∀ i j : Fin n, Measurable fun x : Fin n → Pt d q => nTh θ (x i).1 (x j).1 :=
      fun i j => hnm.comp (f := fun x : Fin n → Pt d q => ((x i).1, (x j).1)) (by fun_prop)
    unfold sameSum
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      (hw.comp (by fun_prop)).mul (h1 i j)
  have hwn : Measurable fun p : X d × X d => w (p.1 - p.2) * nTh θ p.1 p.2 :=
    (hw.comp (by fun_prop)).mul hnm
  have hwm : Measurable fun p : X d × X d => w (p.1 - p.2) * mTh θ p.1 p.2 :=
    (hw.comp (by fun_prop)).mul hmm
  have hsame : ∀ {n : ℕ} (D : Comp d q .fermion n),
      D.ex (sameSum w θ) = ∫⁻ p, w (p.1 - p.2) * nTh θ p.1 p.2 ∂D.pair := fun D =>
    (D.lintegral_pair hwn).symm
  have m1 : Measurable fun z : Fin N ⊕ Fin K → Pt d q => sameSum w θ (z ∘ Sum.inl) :=
    (hsm N).comp (by fun_prop)
  have m2 : Measurable fun z : Fin N ⊕ Fin K → Pt d q => sameSum w θ (z ∘ Sum.inr) :=
    (hsm K).comp (by fun_prop)
  have hcost : ∑ τ, (expect μ (g τ) (pairSum w (spSet τ)) + expect μ (g τ) (pairSum w (spSet τ)ᶜ))
      ≤ (C'.trace * ∫⁻ p, w (p.1 - p.2) * nTh θ p.1 p.2 ∂C.pair
          + C.trace * ∫⁻ p, w (p.1 - p.2) * nTh θ p.1 p.2 ∂C'.pair)
        + a * (2 * ∫⁻ x, ∫⁻ y, w (x - y) * mTh θ x y ∂C'.dens ∂C.dens) := by
    simp_rw [hge, ← mul_add]
    rw [← Finset.mul_sum, sum_cost_famV μ hw hfa hfm hθm, ← mul_assoc, hc, one_mul]
    simp_rw [intG_tens hwe θ hfa]
    have hfst : Measurable fun y : (C.Ω × C'.Ω) × (Fin N ⊕ Fin K → Pt d q) =>
        (sameSum w θ (y.2 ∘ Sum.inl) + sameSum w θ (y.2 ∘ Sum.inr)) * ‖f y‖ₑ ^ 2 :=
      ((m1.comp measurable_snd).add (m2.comp measurable_snd)).mul (hfm.eNorm.pow_const 2)
    rw [lintegral_add_left hfst]
    refine add_le_add (le_of_eq ?_) ?_
    · have e1 := expect_add μ hfm (F := fun z => sameSum w θ (z ∘ Sum.inl))
        (G := fun z => sameSum w θ (z ∘ Sum.inr)) m1
      rw [expect_tens_left C C' (hsm N), expect_tens_right C C' (hsm K), hsame, hsame,
        mul_comm _ C'.trace] at e1
      exact e1
    · rw [← expect_tens_cross C C' hwm, lintegral_const_mul' _ _ (by simp), mul_left_comm a]
      gcongr
      unfold expect
      simp_rw [Finset.sum_mul]
      have hsw : Measurable fun y => f y := hfm
      have t1 : ∀ (j : Fin N) (k : Fin K),
          Measurable fun y : (C.Ω × C'.Ω) × (Fin N ⊕ Fin K → Pt d q) =>
          w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1)
            * ENNReal.ofReal (excP θ f (Sum.inl j) (Sum.inr k) y) := by
        intro j k
        have e : (fun y : (C.Ω × C'.Ω) × (Fin N ⊕ Fin K → Pt d q) =>
            ENNReal.ofReal (excP θ f (Sum.inl j) (Sum.inr k) y))
            = pairK θ Sum.isLeft f (Sum.inl j) (Sum.inr k) Sum.isLeft :=
          funext fun y => (pairK_eq hfa θ (by simp) (by simp) y).symm
        have e' : Measurable fun y : (C.Ω × C'.Ω) × (Fin N ⊕ Fin K → Pt d q) =>
            ENNReal.ofReal (excP θ f (Sum.inl j) (Sum.inr k) y) := by
          rw [e]; exact measurable_pairK hθm hfm _ _ _
        exact (hw.comp (by fun_prop)).mul e'
      have t2 : ∀ (j : Fin N) (k : Fin K),
          Measurable fun y : (C.Ω × C'.Ω) × (Fin N ⊕ Fin K → Pt d q) =>
          w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr k)).1)
            * mTh θ (y.2 (Sum.inl j)).1 (y.2 (Sum.inr k)).1 * ‖f y‖ₑ ^ 2 := fun j k =>
        (hwm.comp (f := fun y : (C.Ω × C'.Ω) × (Fin N ⊕ Fin K → Pt d q) =>
          ((y.2 (Sum.inl j)).1, (y.2 (Sum.inr k)).1)) (by fun_prop)).mul (hfm.eNorm.pow_const 2)
      rw [lintegral_finsetSum _ fun j _ => Finset.measurable_fun_sum _ fun k _ => t1 j k,
        lintegral_finsetSum _ fun j _ => Finset.measurable_fun_sum _ fun k _ => t2 j k,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [lintegral_finsetSum _ fun k _ => t1 j k, lintegral_finsetSum _ fun k _ => t2 j k,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hX j k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at key
  exact exchange_conclusion hw hwe h N K hθm key hkin hcost

/-- **Exchange monotonicity for fermions** (`thm:qmonot`), where the exchange term is estimated by
`|𝔛_θ| ≤ ∬ w m_θ ρ_N ⊗ ρ_K`. -/
theorem exchangeBound_fermion {d q : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) :
    Γ.ExchangeBound ħ w 2 := fun N hN K hK _ _ hθ =>
  exchange_normalize hN hK hθ (exchange_aux_fermion hw hwe h N K hθ fun _ _ =>
    lintegral_excP_le _ hw hwe (measurable_tens (Γ N).meas (Γ K).meas) hθ.continuous.measurable _ _)

/-- **Exchange monotonicity for fermions** (`thm:qmonot`), for an interaction of positive type. In
this case the exchange term satisfies `𝔛_θ ≥ 0`. -/
theorem exchangeBound_fermion_posType {d q : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hp : PosType w) {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) :
    Γ.ExchangeBound ħ w 1 := fun N hN K hK _ _ hθ =>
  exchange_normalize hN hK hθ (exchange_aux_fermion hw hwe h N K hθ fun _ _ => by
    rw [one_mul]
    exact lintegral_excP_le_posType _ _ hw hwe hp (Γ N).meas (Γ K).meas hθ.continuous.measurable
      _ _)

end GCOT
