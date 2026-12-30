import GCOT.Minimizers
import GCOT.Orb

/-!
# The exact exchange term for fermions

`GCOT.FermiExchange` contains the exchange monotonicity where the exchange term `𝔛_θ` is replaced by its
upper bound. Here we prove `thm:qmonot` and `cor:uniform` with the exact exchange term.

* `Comp.ker` is the kernel of the one-particle density matrix of a component, `GC.nker` the one of the
  normalized component.
* `excW w θ γ γ'` is the exchange term
  `½ ∬ w(x-y) sin 2θ(x) sin 2θ(y) tr_{ℂ^q} [γ(x,y) γ'(y,x)] dx dy`. The variables of `Pt d q` contain the
  spin, so that the integral over `Pt d q × Pt d q` contains the trace over `ℂ^q`.
* `exchange_monotonicity_fermion` is `thm:qmonot` and `random_exchange_fermion_exact` is `cor:uniform`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ}

/-! ### The weight of one pair -/

section pair

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Type} [MeasurableSpace P]

/-- The exchange part of the weight of a pair. -/
noncomputable def excQ (θ : X d → ℝ) (f : P × (ι → Pt d q) → ℂ) (i j : ι) (y : P × (ι → Pt d q)) : ℝ :=
  1 / 2 * (Real.sin (2 * θ (y.2 i).1) * Real.sin (2 * θ (y.2 j).1)) * (f y * conj (f (swp i j y))).re

/-- The direct part of the weight of a pair. -/
noncomputable def excA (θ : X d → ℝ) (f : P × (ι → Pt d q) → ℂ) (i j : ι) (y : P × (ι → Pt d q)) : ℝ :=
  1 / 2 * (Real.cos (θ (y.2 i).1) ^ 2 * Real.sin (θ (y.2 j).1) ^ 2
        + Real.sin (θ (y.2 i).1) ^ 2 * Real.cos (θ (y.2 j).1) ^ 2)
      * (‖f y‖ ^ 2 + ‖f (swp i j y)‖ ^ 2)

lemma excP_eq_sub (θ : X d → ℝ) (f : P × (ι → Pt d q) → ℂ) (i j : ι) (y : P × (ι → Pt d q)) :
    excP θ f i j y = excA θ f i j y - excQ θ f i j y := rfl

lemma excA_nonneg (θ : X d → ℝ) (f : P × (ι → Pt d q) → ℂ) (i j : ι) (y : P × (ι → Pt d q)) :
    0 ≤ excA θ f i j y := by unfold excA; positivity

lemma excP_nonneg (θ : X d → ℝ) (f : P × (ι → Pt d q) → ℂ) (i j : ι) (y : P × (ι → Pt d q)) :
    0 ≤ excP θ f i j y :=
  sub_nonneg.2 (abs_le.1 (abs_exc_le (θ (y.2 i).1) (θ (y.2 j).1) (f y) (f (swp i j y)))).2

variable (μ : Measure P) [SFinite μ] {f : P × (ι → Pt d q) → ℂ}

lemma measurable_wpair {w : X d → ℝ≥0∞} (hw : Measurable w) (i j : ι) :
    Measurable fun y : P × (ι → Pt d q) => w ((y.2 i).1 - (y.2 j).1) := hw.comp (by fun_prop)

lemma measurable_swp (i j : ι) : Measurable (swp (P := P) (d := d) (q := q) i j) := by
  unfold swp; fun_prop

lemma measurable_excA (hfm : Measurable f) {θ : X d → ℝ} (hθ : Measurable θ) (i j : ι) :
    Measurable (excA θ f i j) := by
  have h1 : Measurable fun y : P × (ι → Pt d q) => θ (y.2 i).1 := hθ.comp (by fun_prop)
  have h2 : Measurable fun y : P × (ι → Pt d q) => θ (y.2 j).1 := hθ.comp (by fun_prop)
  have h3 := hfm.norm
  have h4 : Measurable fun y => ‖f (swp i j y)‖ := (hfm.comp (measurable_swp i j)).norm
  unfold excA
  fun_prop

lemma measurable_excQ (hfm : Measurable f) {θ : X d → ℝ} (hθ : Measurable θ) (i j : ι) :
    Measurable (excQ θ f i j) := by
  have h1 : Measurable fun y : P × (ι → Pt d q) => θ (y.2 i).1 := hθ.comp (by fun_prop)
  have h2 : Measurable fun y : P × (ι → Pt d q) => θ (y.2 j).1 := hθ.comp (by fun_prop)
  have h3 : Measurable fun y => (f y * conj (f (swp i j y))).re :=
    Complex.measurable_re.comp (hfm.mul (Complex.continuous_conj.measurable.comp (hfm.comp (measurable_swp i j))))
  unfold excQ
  fun_prop

/-- The direct weight of a pair, integrated against the interaction. -/
lemma lintegral_excA {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hfm : Measurable f) {θ : X d → ℝ} (hθ : Measurable θ) (i j : ι) :
    ∫⁻ y, w ((y.2 i).1 - (y.2 j).1) * ENNReal.ofReal (excA θ f i j y) ∂(μ.prod (confMeas d q ι))
      = ∫⁻ y, w ((y.2 i).1 - (y.2 j).1) * mTh θ (y.2 i).1 (y.2 j).1 * ‖f y‖ₑ ^ 2
          ∂(μ.prod (confMeas d q ι)) := by
  set G : P × (ι → Pt d q) → ℝ≥0∞ := fun y =>
    w ((y.2 i).1 - (y.2 j).1) * mTh θ (y.2 i).1 (y.2 j).1 * ‖f y‖ₑ ^ 2 with hG
  have hGm : Measurable G := by
    have h2 : Measurable fun y : P × (ι → Pt d q) => mTh θ (y.2 i).1 (y.2 j).1 :=
      (measurable_mTh hθ).comp (f := fun y : P × (ι → Pt d q) => ((y.2 i).1, (y.2 j).1)) (by fun_prop)
    exact ((measurable_wpair hw i j).mul h2).mul (hfm.eNorm.pow_const 2)
  have h1 : ∫⁻ y, G (swp i j y) ∂(μ.prod (confMeas d q ι)) = ∫⁻ y, G y ∂(μ.prod (confMeas d q ι)) :=
    (measurePreserving_swp μ i j).lintegral_comp hGm
  have h2 : ∀ y, w ((y.2 i).1 - (y.2 j).1) * ENNReal.ofReal (excA θ f i j y)
      = 2⁻¹ * (G y + G (swp i j y)) := by
    intro y
    have e1 : (swp i j y).2 i = y.2 j := by simp [swp]
    have e2 : (swp i j y).2 j = y.2 i := by simp [swp]
    have h3 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    have h5 : ENNReal.ofReal (excA θ f i j y) = 2⁻¹ * mTh θ (y.2 i).1 (y.2 j).1
        * (‖f y‖ₑ ^ 2 + ‖f (swp i j y)‖ₑ ^ 2) := by
      unfold excA mTh
      rw [h3, Flow.enorm_sq_eq_ofReal, Flow.enorm_sq_eq_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    simp only [hG, e1, e2]
    rw [← hwe ((y.2 j).1 - (y.2 i).1), neg_sub, mTh_comm θ (y.2 j).1, h5]
    ring
  simp_rw [h2]
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hGm, h1, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- The exact value of the interaction of one pair. -/
lemma pair_exact {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hfm : Measurable f) {θ : X d → ℝ} (hθ : Measurable θ) (i j : ι)
    (hJ : ∫⁻ y, w ((y.2 i).1 - (y.2 j).1) * mTh θ (y.2 i).1 (y.2 j).1 * ‖f y‖ₑ ^ 2
          ∂(μ.prod (confMeas d q ι)) ≠ ∞) :
    Integrable (fun y => (w ((y.2 i).1 - (y.2 j).1)).toReal * excQ θ f i j y) (μ.prod (confMeas d q ι))
    ∧ (∫⁻ y, w ((y.2 i).1 - (y.2 j).1) * ENNReal.ofReal (excP θ f i j y) ∂(μ.prod (confMeas d q ι))).toReal
      = (∫⁻ y, w ((y.2 i).1 - (y.2 j).1) * mTh θ (y.2 i).1 (y.2 j).1 * ‖f y‖ₑ ^ 2
          ∂(μ.prod (confMeas d q ι))).toReal
        - ∫ y, (w ((y.2 i).1 - (y.2 j).1)).toReal * excQ θ f i j y ∂(μ.prod (confMeas d q ι)) := by
  have hT := (lintegral_excP_le μ hw hwe hfm hθ i j).trans_lt (ENNReal.mul_lt_top (by simp) hJ.lt_top)
  rw [← lintegral_excA μ hw hwe hfm hθ] at hJ ⊢
  have mA : Measurable fun y : P × (ι → Pt d q) => w ((y.2 i).1 - (y.2 j).1) * ENNReal.ofReal (excA θ f i j y) :=
    (measurable_wpair hw i j).mul (measurable_excA hfm hθ i j).ennreal_ofReal
  have mP : Measurable fun y : P × (ι → Pt d q) => w ((y.2 i).1 - (y.2 j).1) * ENNReal.ofReal (excP θ f i j y) :=
    (measurable_wpair hw i j).mul ((measurable_excA hfm hθ i j).sub (measurable_excQ hfm hθ i j)).ennreal_ofReal
  have iA := integrable_toReal_of_lintegral_ne_top mA.aemeasurable hJ
  have iP := integrable_toReal_of_lintegral_ne_top mP.aemeasurable hT.ne
  have e : (fun y : P × (ι → Pt d q) => (w ((y.2 i).1 - (y.2 j).1)).toReal * excQ θ f i j y)
      = fun y => (w ((y.2 i).1 - (y.2 j).1) * ENNReal.ofReal (excA θ f i j y)).toReal
        - (w ((y.2 i).1 - (y.2 j).1) * ENNReal.ofReal (excP θ f i j y)).toReal := by
    ext1 y
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (excA_nonneg θ f i j y),
      ENNReal.toReal_ofReal (excP_nonneg θ f i j y), excP_eq_sub]
    ring
  refine ⟨by rw [e]; exact iA.sub iP, ?_⟩
  rw [e, integral_sub iA iP, integral_toReal mA.aemeasurable (ae_lt_top mA hJ),
    integral_toReal mP.aemeasurable (ae_lt_top mP hT.ne)]
  ring

end pair

/-! ### The kernel of the one-particle density matrix -/

section ker

variable {s : Stat} {n k : ℕ}

/-- The kernel `γ(x,y)` of the one-particle density matrix of a component, where `x` and `y` contain the
position and the spin: `n` times the integral of `ψ(x,·) conj ψ(y,·)` over the other variables. -/
noncomputable def Comp.ker : {n : ℕ} → Comp d q s n → Pt d q → Pt d q → ℂ
  | 0, _ => fun _ _ => 0
  | m + 1, C => fun x y =>
      ((m + 1 : ℕ) : ℂ) * ∫ b, C.ψ (insO 0 (b, x)) * conj (C.ψ (insO 0 (b, y))) ∂(cfgM (ptMeas d q) C.μ m)

lemma Comp.ker_zero (C : Comp d q s 0) (x y : Pt d q) : C.ker x y = 0 := rfl

lemma Comp.ker_succ (C : Comp d q s (n + 1)) (x y : Pt d q) :
    C.ker x y = ((n + 1 : ℕ) : ℂ)
      * ∫ b, C.ψ (insO 0 (b, x)) * conj (C.ψ (insO 0 (b, y))) ∂(cfgM (ptMeas d q) C.μ n) := rfl

/-- The density matrix is self-adjoint. -/
lemma Comp.ker_conj : ∀ {n : ℕ} (C : Comp d q s n) (x y : Pt d q), conj (C.ker x y) = C.ker y x
  | 0, C, x, y => by simp [Comp.ker_zero]
  | n + 1, C, x, y => by
    rw [C.ker_succ, C.ker_succ, map_mul, Complex.conj_natCast, ← integral_conj]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only [map_mul, Complex.conj_conj]
    ring

/-- By symmetry, inserting a particle at the place `j` or at the first place gives the same wave function up
to a phase. -/
lemma Comp.psi_insO (C : Comp d q s (n + 1)) (j : Fin (n + 1)) (b : C.Ω × (Fin n → Pt d q)) (x : Pt d q) :
    C.ψ (insO j (b, x)) = s.sgn j.cycleRange * C.ψ (insO 0 (b, x)) := by
  rw [← C.symm]
  unfold insO
  congr 2
  ext1 i
  show (j.insertNth (α := fun _ => Pt d q) x b.2 : Fin (n + 1) → Pt d q) i
    = (Fin.insertNth (α := fun _ => Pt d q) 0 x b.2 : Fin (n + 1) → Pt d q) (j.cycleRange i)
  rw [Fin.insertNth_zero', ← Fin.insertNth_apply_cycleRange_symm j, Equiv.symm_apply_apply]

lemma Stat.sgn_mul_conj (s : Stat) (π : Equiv.Perm (Fin n)) : s.sgn π * conj (s.sgn π) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h := s.enorm_sgn π
  rw [← ofReal_norm, ENNReal.ofReal_eq_one] at h
  rw [h]; norm_num

lemma ae_slice (C : Comp d q s (n + 1)) :
    ∀ᵐ x ∂(ptMeas d q), ∫⁻ b, ‖C.ψ (insO 0 (b, x))‖ₑ ^ 2 ∂(cfgM (ptMeas d q) C.μ n) < ∞ := by
  have hm : Measurable fun z : C.Ω × (Fin (n + 1) → Pt d q) => ‖C.ψ z‖ₑ ^ 2 := C.measurable_sq
  have hm2 : Measurable fun p : (C.Ω × (Fin n → Pt d q)) × Pt d q => ‖C.ψ (insO 0 p)‖ₑ ^ 2 :=
    hm.comp (measurable_insO 0)
  refine ae_lt_top hm2.lintegral_prod_left' ?_
  rw [← lintegral_prod_symm' _ hm2, (measurePreserving_insO (ptMeas d q) C.μ 0).lintegral_comp hm]
  exact C.trace_ne_top

/-- The diagonal before summing over the spin variable. -/
noncomputable def Comp.spinDens (C : Comp d q s n) (x : Pt d q) : ℝ≥0∞ := ENNReal.ofReal (C.ker x x).re

lemma Comp.spinDens_succ (C : Comp d q s (n + 1)) :
    ∀ᵐ x ∂ptMeas d q, C.spinDens x = ((n + 1 : ℕ) : ℝ≥0∞) *
      ∫⁻ b, ‖C.ψ (insO 0 (b, x))‖ₑ ^ 2 ∂cfgM (ptMeas d q) C.μ n := by
  filter_upwards [ae_slice C] with x hx
  have hb : Measurable fun b => C.ψ (insO 0 (b, x)) :=
    C.meas.comp ((measurable_insO 0).comp measurable_prodMk_right)
  have e : ∀ b, C.ψ (insO 0 (b, x)) * conj (C.ψ (insO 0 (b, x)))
      = ((‖C.ψ (insO 0 (b, x))‖ₑ ^ 2).toReal : ℂ) := by
    intro b
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Flow.enorm_sq_eq_ofReal,
      ENNReal.toReal_ofReal (by positivity)]
  rw [spinDens, C.ker_succ]
  simp_rw [e]
  rw [integral_complex_ofReal, integral_toReal (hb.eNorm.pow_const 2).aemeasurable
    (ae_lt_top (hb.eNorm.pow_const 2) hx.ne), ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hx.ne,
    ENNReal.ofReal_natCast]

/-- The diagonal of the density matrix is the density: `ρ(x) = tr_{ℂ^q} γ(x,x)`. -/
lemma Comp.lintegral_dens_ker : ∀ {n : ℕ} (C : Comp d q s n) {φ : X d → ℝ≥0∞} (_ : Measurable φ),
    ∫⁻ x, φ x ∂C.dens = ∫⁻ x : Pt d q, φ x.1 * ENNReal.ofReal (C.ker x x).re ∂(ptMeas d q)
  | 0, C, φ, hφ => by
    have h : C.dens = 0 := by unfold Comp.dens; simp
    simp [h, Comp.ker_zero]
  | n + 1, C, φ, hφ => by
    set ν := ptMeas d q
    have hm : Measurable fun z : C.Ω × (Fin (n + 1) → Pt d q) => ‖C.ψ z‖ₑ ^ 2 := C.measurable_sq
    have h1 : ∀ j : Fin (n + 1), ∫⁻ z, φ (z.2 j).1 * ‖C.ψ z‖ₑ ^ 2 ∂(C.μ.prod (confMeas d q (Fin (n + 1))))
        = ∫⁻ x, φ x.1 * ∫⁻ b, ‖C.ψ (insO 0 (b, x))‖ₑ ^ 2 ∂(cfgM ν C.μ n) ∂ν := by
      intro j
      have hF : Measurable fun z : C.Ω × (Fin (n + 1) → Pt d q) => φ (z.2 j).1 * ‖C.ψ z‖ₑ ^ 2 :=
        (hφ.comp (by fun_prop)).mul hm
      have h2 := (measurePreserving_insO ν C.μ j).lintegral_comp hF
      refine h2.symm.trans ?_
      refine (lintegral_prod_symm' _ (hF.comp (measurable_insO j))).trans ?_
      refine lintegral_congr fun x => ?_
      have hb : Measurable fun b => ‖C.ψ (insO 0 (b, x))‖ₑ ^ 2 :=
        hm.comp ((measurable_insO 0).comp measurable_prodMk_right)
      rw [← lintegral_const_mul _ hb]
      refine lintegral_congr fun b => ?_
      show φ ((insO j (b, x)).2 j).1 * _ = _
      rw [insO_at, C.psi_insO, eNorm_mul, Stat.enorm_sgn, one_mul]
    rw [C.lintegral_dens hφ]
    unfold Comp.ex expect oneSum
    simp_rw [Finset.sum_mul]
    have hmj : ∀ j : Fin (n + 1), Measurable fun z : C.Ω × (Fin (n + 1) → Pt d q) => φ (z.2 j).1 * ‖C.ψ z‖ₑ ^ 2 :=
      fun j => (hφ.comp (by fun_prop)).mul hm
    rw [lintegral_finsetSum _ fun j _ => hmj j]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr_ae ?_
    filter_upwards [C.spinDens_succ] with x hx
    change _ = φ x.1 * C.spinDens x
    rw [hx]
    ring

end ker

/-! ### The exchange term -/

/-- **The exchange term** (`eq:def_exchange`),
`½ ∬ w(x-y) sin 2θ(x) sin 2θ(y) tr_{ℂ^q} [γ(x,y) γ'(y,x)] dx dy`, for two kernels `γ` and `γ'`. -/
noncomputable def excW (w : X d → ℝ≥0∞) (θ : X d → ℝ) (γ γ' : Pt d q → Pt d q → ℂ) : ℝ :=
  1 / 2 * ∫ p : Pt d q × Pt d q, (w (p.1.1 - p.2.1)).toReal
    * (Real.sin (2 * θ p.1.1) * Real.sin (2 * θ p.2.1)) * (γ p.1 p.2 * γ' p.2 p.1).re
      ∂((ptMeas d q).prod (ptMeas d q))

section change

variable {s : Stat} {n k : ℕ} (C : Comp d q s (n + 1)) (C' : Comp d q s (k + 1))

/-- The variables of the two systems, where the particles `j` and `k` are singled out. -/
def mixO (j : Fin (n + 1)) (l : Fin (k + 1)) {Ω Ω' : Type}
    (p : (Pt d q × Pt d q) × ((Ω × (Fin n → Pt d q)) × (Ω' × (Fin k → Pt d q)))) :
    (Ω × Ω') × (Fin (n + 1) ⊕ Fin (k + 1) → Pt d q) :=
  ((p.2.1.1, p.2.2.1), Sum.elim (insO j (p.2.1, p.1.1)).2 (insO l (p.2.2, p.1.2)).2)

lemma measurePreserving_mix {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] {P P' : Type} [MeasurableSpace P]
    [MeasurableSpace P'] (μ : Measure P) [SFinite μ] (μ' : Measure P') [SFinite μ'] :
    MeasurePreserving (fun a : (P × (ι₁ → Pt d q)) × (P' × (ι₂ → Pt d q)) =>
        (((a.1.1, a.2.1), Sum.elim a.1.2 a.2.2) : (P × P') × (ι₁ ⊕ ι₂ → Pt d q)))
      ((μ.prod (confMeas d q ι₁)).prod (μ'.prod (confMeas d q ι₂)))
      ((μ.prod μ').prod (confMeas d q (ι₁ ⊕ ι₂))) := by
  have hm : Measurable (fun a : (P × (ι₁ → Pt d q)) × (P' × (ι₂ → Pt d q)) =>
        (((a.1.1, a.2.1), Sum.elim a.1.2 a.2.2) : (P × P') × (ι₁ ⊕ ι₂ → Pt d q))) := by
    refine (by fun_prop : Measurable fun a : (P × (ι₁ → Pt d q)) × (P' × (ι₂ → Pt d q)) => (a.1.1, a.2.1)).prodMk ?_
    refine Measurable.of_eval fun i => ?_
    cases i
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  refine ⟨hm, ?_⟩
  have h := measurePreserving_unmix (d := d) (q := q) (ι₁ := ι₁) (ι₂ := ι₂) μ μ'
  rw [← h.map_eq, Measure.map_map hm h.measurable]
  have e : (fun a : (P × (ι₁ → Pt d q)) × (P' × (ι₂ → Pt d q)) =>
        (((a.1.1, a.2.1), Sum.elim a.1.2 a.2.2) : (P × P') × (ι₁ ⊕ ι₂ → Pt d q))) ∘ unmix = id := by
    ext1 z
    refine Prod.ext rfl ?_
    ext1 i
    cases i <;> rfl
  rw [e, Measure.map_id]

lemma measurePreserving_mixO (j : Fin (n + 1)) (l : Fin (k + 1)) :
    MeasurePreserving (mixO (d := d) (q := q) j l (Ω := C.Ω) (Ω' := C'.Ω))
      (((ptMeas d q).prod (ptMeas d q)).prod ((cfgM (ptMeas d q) C.μ n).prod (cfgM (ptMeas d q) C'.μ k)))
      ((C.μ.prod C'.μ).prod (confMeas d q (Fin (n + 1) ⊕ Fin (k + 1)))) := by
  set ν := ptMeas d q
  set A := cfgM ν C.μ n
  set B := cfgM ν C'.μ k
  -- `((x, y), (b, b')) ↦ ((b, x), (b', y))`
  have h1 : MeasurePreserving (fun p : (Pt d q × Pt d q) × ((C.Ω × (Fin n → Pt d q)) × (C'.Ω × (Fin k → Pt d q))) =>
      ((p.2.1, p.1.1), (p.2.2, p.1.2))) ((ν.prod ν).prod (A.prod B)) ((A.prod ν).prod (B.prod ν)) := by
    have a1 := Measure.measurePreserving_swap (μ := ν.prod ν) (ν := A.prod B)
    have a2 := measurePreserving_prodAssoc A B (ν.prod ν)
    have s2 := (measurePreserving_prodAssoc B ν ν).symm
    have s3 : MeasurePreserving (Prod.map Prod.swap id) ((B.prod ν).prod ν) ((ν.prod B).prod ν) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
    have s4 := measurePreserving_prodAssoc ν B ν
    have a3 := (MeasurePreserving.id A).prod ((s4.comp s3).comp s2)
    have a4 := (measurePreserving_prodAssoc A ν (B.prod ν)).symm
    exact ((a4.comp a3).comp a2).comp a1
  have h2 := (measurePreserving_insO ν C.μ j).prod (measurePreserving_insO ν C'.μ l)
  exact (measurePreserving_mix C.μ C'.μ).comp (h2.comp h1)

variable {C C'}

lemma mixO_inl (j : Fin (n + 1)) (l : Fin (k + 1)) (x y : Pt d q) (b : C.Ω × (Fin n → Pt d q))
    (b' : C'.Ω × (Fin k → Pt d q)) : (mixO j l ((x, y), (b, b'))).2 (Sum.inl j) = x := insO_at j (b, x)

lemma mixO_inr (j : Fin (n + 1)) (l : Fin (k + 1)) (x y : Pt d q) (b : C.Ω × (Fin n → Pt d q))
    (b' : C'.Ω × (Fin k → Pt d q)) : (mixO j l ((x, y), (b, b'))).2 (Sum.inr l) = y := insO_at l (b', y)

lemma tens_mixO (j : Fin (n + 1)) (l : Fin (k + 1)) (x y : Pt d q) (b : C.Ω × (Fin n → Pt d q))
    (b' : C'.Ω × (Fin k → Pt d q)) : tens C.ψ C'.ψ (mixO j l ((x, y), (b, b')))
      = C.ψ (insO j (b, x)) * C'.ψ (insO l (b', y)) := rfl

lemma swp_mixO (j : Fin (n + 1)) (l : Fin (k + 1)) (x y : Pt d q) (b : C.Ω × (Fin n → Pt d q))
    (b' : C'.Ω × (Fin k → Pt d q)) : swp (Sum.inl j) (Sum.inr l) (mixO j l ((x, y), (b, b')))
      = mixO j l ((y, x), (b, b')) := by
  refine Prod.ext rfl ?_
  ext1 i
  show (mixO j l ((x, y), (b, b'))).2 (Equiv.swap (Sum.inl j) (Sum.inr l) i) = _
  by_cases h1 : i = Sum.inl j
  · subst h1
    rw [Equiv.swap_apply_left, mixO_inl (C := C) (C' := C'), mixO_inr (C := C) (C' := C')]
  · by_cases h2 : i = Sum.inr l
    · subst h2
      rw [Equiv.swap_apply_right, mixO_inl (C := C) (C' := C'), mixO_inr (C := C) (C' := C')]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rcases i with i | i
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (fun h => h1 (by rw [h]) : i ≠ j)
        simp [mixO, insO]
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (fun h => h2 (by rw [h]) : i ≠ l)
        simp [mixO, insO]

/-- The weights of the pair `(j, l)` do not depend on `j` and `l`. -/
lemma weight_mixO (j : Fin (n + 1)) (l : Fin (k + 1)) (x y : Pt d q) (b : C.Ω × (Fin n → Pt d q))
    (b' : C'.Ω × (Fin k → Pt d q)) :
    ‖tens C.ψ C'.ψ (mixO j l ((x, y), (b, b')))‖ₑ ^ 2 = ‖tens C.ψ C'.ψ (mixO 0 0 ((x, y), (b, b')))‖ₑ ^ 2
    ∧ tens C.ψ C'.ψ (mixO j l ((x, y), (b, b'))) * conj (tens C.ψ C'.ψ (mixO j l ((y, x), (b, b'))))
      = (C.ψ (insO 0 (b, x)) * conj (C.ψ (insO 0 (b, y)))) * (C'.ψ (insO 0 (b', y)) * conj (C'.ψ (insO 0 (b', x)))) := by
  have h1 := s.sgn_mul_conj j.cycleRange
  have h2 := s.sgn_mul_conj l.cycleRange
  simp only [tens_mixO, C.psi_insO j, C'.psi_insO l]
  constructor
  · simp only [eNorm_mul, Stat.enorm_sgn, one_mul]
  · simp only [map_mul]
    linear_combination (C.ψ (insO 0 (b, x)) * conj (C.ψ (insO 0 (b, y))) * (C'.ψ (insO 0 (b', y)) * conj (C'.ψ (insO 0 (b', x)))))
      * (s.sgn l.cycleRange * conj (s.sgn l.cycleRange) * h1 + h2)

lemma integrable_slice (C : Comp d q s (n + 1)) {x y : Pt d q}
    (hx : ∫⁻ b, ‖C.ψ (insO 0 (b, x))‖ₑ ^ 2 ∂(cfgM (ptMeas d q) C.μ n) < ∞)
    (hy : ∫⁻ b, ‖C.ψ (insO 0 (b, y))‖ₑ ^ 2 ∂(cfgM (ptMeas d q) C.μ n) < ∞) :
    Integrable (fun b => C.ψ (insO 0 (b, x)) * conj (C.ψ (insO 0 (b, y)))) (cfgM (ptMeas d q) C.μ n) := by
  have hb : ∀ x, Measurable fun b => C.ψ (insO 0 (b, x)) := fun x =>
    C.meas.comp ((measurable_insO 0).comp measurable_prodMk_right)
  have hL : ∀ {x}, ∫⁻ b, ‖C.ψ (insO 0 (b, x))‖ₑ ^ 2 ∂(cfgM (ptMeas d q) C.μ n) < ∞ →
      MemLp (fun b => C.ψ (insO 0 (b, x))) 2 (cfgM (ptMeas d q) C.μ n) := fun {x} hx =>
    Flow.memLp_two (hb x) hx.ne
  have h2 : MemLp (fun b => conj (C.ψ (insO 0 (b, y)))) 2 (cfgM (ptMeas d q) C.μ n) := (hL hy).star
  exact (hL hx).integrable_mul h2

/-- The exchange energy of a pair, in terms of the density matrices. -/
lemma integral_excQ (C : Comp d q s (n + 1)) (C' : Comp d q s (k + 1)) (w : X d → ℝ≥0∞)
    (θ : X d → ℝ) (j : Fin (n + 1)) (l : Fin (k + 1))
    (hi : Integrable (fun y => (w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr l)).1)).toReal
        * excQ θ (tens C.ψ C'.ψ) (Sum.inl j) (Sum.inr l) y)
      ((C.μ.prod C'.μ).prod (confMeas d q (Fin (n + 1) ⊕ Fin (k + 1))))) :
    ((n + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ∫ y, (w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr l)).1)).toReal
        * excQ θ (tens C.ψ C'.ψ) (Sum.inl j) (Sum.inr l) y
      ∂((C.μ.prod C'.μ).prod (confMeas d q (Fin (n + 1) ⊕ Fin (k + 1))))
    = excW w θ C.ker C'.ker := by
  have hmp := measurePreserving_mixO C C' j l
  have hcomp := hmp.integrable_comp_of_integrable hi
  have e0 := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [hmp.map_eq] at e0
  rw [e0]
  have e1 : ∀ p : (Pt d q × Pt d q) × ((C.Ω × (Fin n → Pt d q)) × (C'.Ω × (Fin k → Pt d q))),
      (w (((mixO j l p).2 (Sum.inl j)).1 - ((mixO j l p).2 (Sum.inr l)).1)).toReal
        * excQ θ (tens C.ψ C'.ψ) (Sum.inl j) (Sum.inr l) (mixO j l p)
      = ((w (p.1.1.1 - p.1.2.1)).toReal * (1 / 2 * (Real.sin (2 * θ p.1.1.1) * Real.sin (2 * θ p.1.2.1))))
        * ((C.ψ (insO 0 (p.2.1, p.1.1)) * conj (C.ψ (insO 0 (p.2.1, p.1.2))))
          * (C'.ψ (insO 0 (p.2.2, p.1.2)) * conj (C'.ψ (insO 0 (p.2.2, p.1.1))))).re := by
    rintro ⟨⟨x, y⟩, ⟨b, b'⟩⟩
    unfold excQ
    rw [swp_mixO, mixO_inl (C := C) (C' := C'), mixO_inr (C := C) (C' := C'), (weight_mixO j l x y b b').2]
    ring
  have hcomp' : Integrable (fun p : (Pt d q × Pt d q) × ((C.Ω × (Fin n → Pt d q)) × (C'.Ω × (Fin k → Pt d q))) =>
      ((w (p.1.1.1 - p.1.2.1)).toReal * (1 / 2 * (Real.sin (2 * θ p.1.1.1) * Real.sin (2 * θ p.1.2.1))))
        * ((C.ψ (insO 0 (p.2.1, p.1.1)) * conj (C.ψ (insO 0 (p.2.1, p.1.2))))
          * (C'.ψ (insO 0 (p.2.2, p.1.2)) * conj (C'.ψ (insO 0 (p.2.2, p.1.1))))).re)
      (((ptMeas d q).prod (ptMeas d q)).prod ((cfgM (ptMeas d q) C.μ n).prod (cfgM (ptMeas d q) C'.μ k))) :=
    hcomp.congr (Eventually.of_forall e1)
  rw [integral_congr_ae (Eventually.of_forall e1), integral_prod _ hcomp']
  unfold excW
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  have g1 := (Measure.quasiMeasurePreserving_fst (μ := ptMeas d q) (ν := ptMeas d q)).ae (ae_slice C)
  have g2 := (Measure.quasiMeasurePreserving_snd (μ := ptMeas d q) (ν := ptMeas d q)).ae (ae_slice C)
  have g3 := (Measure.quasiMeasurePreserving_fst (μ := ptMeas d q) (ν := ptMeas d q)).ae (ae_slice C')
  have g4 := (Measure.quasiMeasurePreserving_snd (μ := ptMeas d q) (ν := ptMeas d q)).ae (ae_slice C')
  filter_upwards [g1, g2, g3, g4] with p h1 h2 h3 h4
  have hF := (integrable_slice C h1 h2).mul_prod (integrable_slice C' h4 h3)
  have e2 := integral_re hF
  rw [integral_const_mul]
  have e3 : ∫ a : (C.Ω × (Fin n → Pt d q)) × (C'.Ω × (Fin k → Pt d q)),
      ((C.ψ (insO 0 (a.1, p.1)) * conj (C.ψ (insO 0 (a.1, p.2))))
          * (C'.ψ (insO 0 (a.2, p.2)) * conj (C'.ψ (insO 0 (a.2, p.1))))).re
        ∂((cfgM (ptMeas d q) C.μ n).prod (cfgM (ptMeas d q) C'.μ k))
      = ((∫ b, C.ψ (insO 0 (b, p.1)) * conj (C.ψ (insO 0 (b, p.2))) ∂(cfgM (ptMeas d q) C.μ n))
        * ∫ b, C'.ψ (insO 0 (b, p.2)) * conj (C'.ψ (insO 0 (b, p.1))) ∂(cfgM (ptMeas d q) C'.μ k)).re := by
    rw [← integral_prod_mul]
    exact e2
  rw [e3, C.ker_succ, C'.ker_succ]
  have e4 : ∀ (a b : ℕ) (u v : ℂ), ((a : ℂ) * u * ((b : ℂ) * v)).re = (a : ℝ) * (b : ℝ) * (u * v).re := by
    intro a b u v
    have : (a : ℂ) * u * ((b : ℂ) * v) = (((a : ℝ) * (b : ℝ) : ℝ) : ℂ) * (u * v) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  rw [e4]
  ring

end change

/-! ### The exchange term of two components -/

/-- The mutual interaction of two components, weighted by `m_θ`. -/
noncomputable def mutM (w : X d → ℝ≥0∞) (θ : X d → ℝ) (ρ ρ' : Measure (X d)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, w (x - y) * mTh θ x y ∂ρ' ∂ρ

/-- The interaction of the pairs of particles of two components after the rotation of the species is
`∬ w m_θ ρ ⊗ ρ' - 𝔛_θ`. The exchange term is bounded by the direct term and it is non-negative when `w` is of
positive type. -/
theorem cross_exact {s : Stat} {N K : ℕ} (C : Comp d q s N) (C' : Comp d q s K) {w : X d → ℝ≥0∞}
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {θ : X d → ℝ} (hθ : Measurable θ)
    (hJ : mutM w θ C.dens C'.dens ≠ ∞) :
    (∃ a : ℝ≥0∞, (∀ (j : Fin N) (l : Fin K),
        ∫⁻ y, w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr l)).1)
          * ENNReal.ofReal (excP θ (tens C.ψ C'.ψ) (Sum.inl j) (Sum.inr l) y)
          ∂((C.μ.prod C'.μ).prod (confMeas d q (Fin N ⊕ Fin K)))
        ≤ a * ∫⁻ y, w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr l)).1)
          * mTh θ (y.2 (Sum.inl j)).1 (y.2 (Sum.inr l)).1 * ‖tens C.ψ C'.ψ y‖ₑ ^ 2
            ∂((C.μ.prod C'.μ).prod (confMeas d q (Fin N ⊕ Fin K))))
      ∧ a * mutM w θ C.dens C'.dens
        = ENNReal.ofReal ((mutM w θ C.dens C'.dens).toReal - excW w θ C.ker C'.ker))
    ∧ |excW w θ C.ker C'.ker| ≤ (mutM w θ C.dens C'.dens).toReal
    ∧ (PosType w → 0 ≤ excW w θ C.ker C'.ker) := by
  set f := tens C.ψ C'.ψ with hf
  have hfm : Measurable f := measurable_tens C.meas C'.meas
  set M := (C.μ.prod C'.μ).prod (confMeas d q (Fin N ⊕ Fin K)) with hM
  let J : Fin N → Fin K → ℝ≥0∞ := fun j l => ∫⁻ y, w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr l)).1)
          * mTh θ (y.2 (Sum.inl j)).1 (y.2 (Sum.inr l)).1 * ‖f y‖ₑ ^ 2 ∂M
  let T : Fin N → Fin K → ℝ≥0∞ := fun j l => ∫⁻ y, w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr l)).1)
          * ENNReal.ofReal (excP θ f (Sum.inl j) (Sum.inr l) y) ∂M
  have hwm : Measurable fun p : X d × X d => w (p.1 - p.2) * mTh θ p.1 p.2 :=
    (hw.comp (by fun_prop)).mul (measurable_mTh hθ)
  have mJ : ∀ (j : Fin N) (l : Fin K), Measurable fun y : (C.Ω × C'.Ω) × (Fin N ⊕ Fin K → Pt d q) =>
      w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr l)).1)
          * mTh θ (y.2 (Sum.inl j)).1 (y.2 (Sum.inr l)).1 * ‖f y‖ₑ ^ 2 := fun j l =>
    (hwm.comp (f := fun y : (C.Ω × C'.Ω) × (Fin N ⊕ Fin K → Pt d q) =>
      ((y.2 (Sum.inl j)).1, (y.2 (Sum.inr l)).1)) (by fun_prop)).mul (hfm.eNorm.pow_const 2)
  have mT : ∀ (j : Fin N) (l : Fin K), Measurable fun y : (C.Ω × C'.Ω) × (Fin N ⊕ Fin K → Pt d q) =>
      w ((y.2 (Sum.inl j)).1 - (y.2 (Sum.inr l)).1) * ENNReal.ofReal (excP θ f (Sum.inl j) (Sum.inr l) y) :=
    fun j l => (measurable_wpair hw _ _).mul
      ((measurable_excA hfm hθ _ _).sub (measurable_excQ hfm hθ _ _)).ennreal_ofReal
  have hsum : mutM w θ C.dens C'.dens = ∑ j, ∑ l, J j l := by
    unfold mutM
    rw [← expect_tens_cross C C' hwm]
    unfold expect
    simp_rw [Finset.sum_mul]
    rw [lintegral_finsetSum _ fun j _ => Finset.measurable_fun_sum _ fun l _ => mJ j l]
    exact Finset.sum_congr rfl fun j _ => lintegral_finsetSum _ fun l _ => mJ j l
  -- trivial cases
  by_cases hN : N = 0
  · subst hN
    have e1 : mutM w θ C.dens C'.dens = 0 := by rw [hsum]; simp
    have e2 : excW w θ C.ker C'.ker = 0 := by unfold excW; simp [C.ker_zero]
    rw [e1, e2]
    exact ⟨⟨0, fun j => j.elim0, by simp⟩, by simp, fun _ => le_rfl⟩
  by_cases hK : K = 0
  · subst hK
    have e1 : mutM w θ C.dens C'.dens = 0 := by rw [hsum]; simp
    have e2 : excW w θ C.ker C'.ker = 0 := by unfold excW; simp [C'.ker_zero]
    rw [e1, e2]
    exact ⟨⟨0, fun _ l => l.elim0, by simp⟩, by simp, fun _ => le_rfl⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  -- all the pairs give the same contribution
  have hJc : ∀ j l, J j l = J 0 0 := by
    intro j l
    simp only [J]
    rw [← (measurePreserving_mixO C C' j l).lintegral_comp (mJ j l),
      ← (measurePreserving_mixO C C' 0 0).lintegral_comp (mJ 0 0)]
    refine lintegral_congr ?_
    rintro ⟨⟨x, y⟩, ⟨b, b'⟩⟩
    rw [mixO_inl (C := C) (C' := C'), mixO_inr (C := C) (C' := C'), mixO_inl (C := C) (C' := C'),
      mixO_inr (C := C) (C' := C'), (weight_mixO j l x y b b').1]
  have hTc : ∀ j l, T j l = T 0 0 := by
    intro j l
    simp only [T]
    rw [← (measurePreserving_mixO C C' j l).lintegral_comp (mT j l),
      ← (measurePreserving_mixO C C' 0 0).lintegral_comp (mT 0 0)]
    refine lintegral_congr ?_
    rintro ⟨⟨x, y⟩, ⟨b, b'⟩⟩
    have e1 : ∀ x y, ‖tens C.ψ C'.ψ (mixO j l ((x, y), (b, b')))‖ ^ 2
        = ‖tens C.ψ C'.ψ (mixO 0 0 ((x, y), (b, b')))‖ ^ 2 := by
      intro x y
      have h := congrArg ENNReal.toReal (weight_mixO (C := C) (C' := C') j l x y b b').1
      rwa [Flow.enorm_sq_eq_ofReal, Flow.enorm_sq_eq_ofReal, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at h
    unfold excP
    simp only [swp_mixO, mixO_inl (C := C) (C' := C'), mixO_inr (C := C) (C' := C'),
      hf, e1, (weight_mixO (C := C) (C' := C') _ _ x y b b').2]
  have hJs : mutM w θ C.dens C'.dens = ((n + 1 : ℕ) : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞) * J 0 0 := by
    rw [hsum]
    simp_rw [hJc]
    simp [mul_assoc]
  have hJ0 : J 0 0 ≠ ∞ := by
    intro h
    rw [hJs, h, ENNReal.mul_top (by positivity)] at hJ
    exact hJ rfl
  obtain ⟨hi, hT0⟩ := pair_exact (C.μ.prod C'.μ) hw hwe hfm hθ (Sum.inl 0 : Fin (n + 1) ⊕ Fin (k + 1)) (Sum.inr 0) hJ0
  have hTle : T 0 0 ≤ 2 * J 0 0 := lintegral_excP_le (C.μ.prod C'.μ) hw hwe hfm hθ (Sum.inl 0) (Sum.inr 0)
  have hTfin : T 0 0 ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hJ0) hTle
  have hE := integral_excQ C C' w θ 0 0 hi
  set B := ∫ y, (w ((y.2 (Sum.inl 0)).1 - (y.2 (Sum.inr 0)).1)).toReal * excQ θ f (Sum.inl 0) (Sum.inr 0) y ∂M with hB
  have hT1 : (T 0 0).toReal = (J 0 0).toReal - B := hT0
  have hJr : (mutM w θ C.dens C'.dens).toReal = ((n + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (J 0 0).toReal := by
    rw [hJs, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hTr : (T 0 0).toReal ≤ 2 * (J 0 0).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hJ0) hTle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  have hT2 : 0 ≤ (T 0 0).toReal := ENNReal.toReal_nonneg
  set c : ℝ := ((n + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨⟨T 0 0 / J 0 0, fun j l => ?_, ?_⟩, ?_, fun hp => ?_⟩
  · show T j l ≤ T 0 0 / J 0 0 * J j l
    rw [hTc j l, hJc j l, ENNReal.div_mul_cancel' (fun h => ?_) (fun h => absurd h hJ0)]
    rw [h, mul_zero] at hTle
    exact le_bot_iff.1 hTle
  · rw [hJr, ← hE, ← mul_sub, ← hT1, hJs, mul_left_comm, ENNReal.div_mul_cancel' (fun h => ?_) (fun h => absurd h hJ0),
      ENNReal.ofReal_mul hc0, ENNReal.ofReal_toReal hTfin, hc, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [h, mul_zero] at hTle
    exact le_bot_iff.1 hTle
  · rw [← hE, hJr, abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hc0
  · rw [← hE]
    refine mul_nonneg hc0 ?_
    have h := ENNReal.toReal_mono hJ0
      (lintegral_excP_le_posType C.μ C'.μ hw hwe hp C.meas C'.meas hθ (0 : Fin (n + 1)) (0 : Fin (k + 1)))
    have h' : (T 0 0).toReal ≤ (J 0 0).toReal := h
    linarith

/-! ### The theorems -/

/-- The kernel `γₙ` of the one-particle density matrix of the normalized component `Γ̂ₙ`. -/
noncomputable def GC.nker {s : Stat} (Γ : GC d q s) (n : ℕ) (x y : Pt d q) : ℂ :=
  (((Γ n).trace.toReal⁻¹ : ℝ) : ℂ) * (Γ n).ker x y

lemma excW_smul (w : X d → ℝ≥0∞) (θ : X d → ℝ) (a b : ℝ) (γ γ' : Pt d q → Pt d q → ℂ) :
    excW w θ (fun x y => (a : ℂ) * γ x y) (fun x y => (b : ℂ) * γ' x y) = a * b * excW w θ γ γ' := by
  unfold excW
  rw [mul_left_comm (a * b)]
  refine congrArg (fun t : ℝ => 1 / 2 * t) ?_
  refine Eq.trans ?_ (integral_const_mul _ _)
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have e : (a : ℂ) * γ p.1 p.2 * ((b : ℂ) * γ' p.2 p.1) = ((a * b : ℝ) : ℂ) * (γ p.1 p.2 * γ' p.2 p.1) := by
    push_cast; ring
  dsimp only
  rw [e, Complex.re_ofReal_mul]
  ring

lemma mutM_smul (w : X d → ℝ≥0∞) (θ : X d → ℝ) {a b : ℝ≥0∞} (hb : b ≠ ∞) (ρ ρ' : Measure (X d)) :
    mutM w θ (a • ρ) (b • ρ') = a * (b * mutM w θ ρ ρ') := by
  unfold mutM
  simp_rw [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ hb]

/-- **Exchange monotonicity** (`thm:qmonot`) for fermions, with the exact exchange term. Let `Γ` be a minimizer for
a pairwise cost given by an even `w ≥ 0` and let `N` and `K` be in its support, with `∬ w m_θ ρ_N ⊗ ρ_K < ∞`. Then

`½ ∬ w m_θ (ρ⁽²⁾_N + ρ⁽²⁾_K) ≤ ∬ w m_θ ρ_N ⊗ ρ_K + ħ² ∫ |∇θ|² (ρ_N + ρ_K) - 𝔛_θ`

for every Lipschitz function `θ`, where
`𝔛_θ = ½ ∬ w(x-y) sin 2θ(x) sin 2θ(y) tr_{ℂ^q} [γ_N(x,y) γ_K(y,x)] dx dy`.
Moreover `|𝔛_θ| ≤ ∬ w m_θ ρ_N ⊗ ρ_K`, and `𝔛_θ ≥ 0` if `w` is of positive type. The first two terms on the right
are written together, as the non-negative number `∬ w m_θ ρ_N ⊗ ρ_K - 𝔛_θ`. -/
theorem exchange_monotonicity_fermion {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) {N K : ℕ} (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp)
    {θ : X d → ℝ} {L : ℝ≥0} (hθ : LipschitzWith L θ) (hfin : mutM w θ (Γ.ndens N) (Γ.ndens K) ≠ ∞) :
    (2⁻¹ * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ.npair N + Γ.npair K)
      ≤ ENNReal.ofReal ((mutM w θ (Γ.ndens N) (Γ.ndens K)).toReal - excW w θ (Γ.nker N) (Γ.nker K))
        + ENNReal.ofReal (ħ ^ 2) * ∫⁻ x, ‖fderiv ℝ θ x‖ₑ ^ 2 ∂(Γ.ndens N + Γ.ndens K))
    ∧ |excW w θ (Γ.nker N) (Γ.nker K)| ≤ (mutM w θ (Γ.ndens N) (Γ.ndens K)).toReal
    ∧ (PosType w → 0 ≤ excW w θ (Γ.nker N) (Γ.nker K)) := by
  have hθm := hθ.continuous.measurable
  have hNi : (Γ N).trace⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hN
  have hKi : (Γ K).trace⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hK
  have hN0 : (Γ N).trace⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (Γ N).trace_ne_top
  have hK0 : (Γ K).trace⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (Γ K).trace_ne_top
  have hs : mutM w θ (Γ.ndens N) (Γ.ndens K)
      = (Γ N).trace⁻¹ * ((Γ K).trace⁻¹ * mutM w θ (Γ N).dens (Γ K).dens) := mutM_smul w θ hKi _ _
  have hJ : mutM w θ (Γ N).dens (Γ K).dens ≠ ∞ := by
    intro h'
    rw [hs, h', ENNReal.mul_top hK0, ENNReal.mul_top hN0] at hfin
    exact hfin rfl
  obtain ⟨⟨a, ha, haJ⟩, hab, hpos⟩ := cross_exact (Γ N) (Γ K) hw hwe hθm hJ
  have key := exchange_normalize hN hK hθ (exchange_aux_fermion hw hwe h N K hθ ha)
  set u := (Γ N).trace.toReal⁻¹ with hu
  set v := (Γ K).trace.toReal⁻¹ with hv
  have hu0 : 0 ≤ u := inv_nonneg.2 ENNReal.toReal_nonneg
  have hv0 : 0 ≤ v := inv_nonneg.2 ENNReal.toReal_nonneg
  have eE : excW w θ (Γ.nker N) (Γ.nker K) = u * v * excW w θ (Γ N).ker (Γ K).ker := excW_smul w θ u v _ _
  have eJ : (mutM w θ (Γ.ndens N) (Γ.ndens K)).toReal = u * v * (mutM w θ (Γ N).dens (Γ K).dens).toReal := by
    rw [hs, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv]; ring
  have eu : ENNReal.ofReal u = (Γ N).trace⁻¹ := by rw [hu, ← ENNReal.toReal_inv, ENNReal.ofReal_toReal hNi]
  have ev : ENNReal.ofReal v = (Γ K).trace⁻¹ := by rw [hv, ← ENNReal.toReal_inv, ENNReal.ofReal_toReal hKi]
  have eA : a * mutM w θ (Γ.ndens N) (Γ.ndens K)
      = ENNReal.ofReal ((mutM w θ (Γ.ndens N) (Γ.ndens K)).toReal - excW w θ (Γ.nker N) (Γ.nker K)) := by
    rw [eE, eJ, ← mul_sub, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hu0, eu, ev, ← haJ, hs]
    ring
  refine ⟨by rw [← eA]; exact key, ?_, fun hp => ?_⟩
  · rw [eE, eJ, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u * v)]
    exact mul_le_mul_of_nonneg_left hab (by positivity)
  · rw [eE]; exact mul_nonneg (by positivity) (hpos hp)

/-- Twice the exchange energy `2 X_w(γ, γ') = ∬ w(x-y) tr_{ℂ^q} [γ(x,y) γ'(y,x)] dx dy`. -/
noncomputable def excX (w : X d → ℝ≥0∞) (γ γ' : Pt d q → Pt d q → ℂ) : ℝ :=
  ∫ p : Pt d q × Pt d q, (w (p.1.1 - p.2.1)).toReal * (γ p.1 p.2 * γ' p.2 p.1).re
    ∂((ptMeas d q).prod (ptMeas d q))

/-- The mutual interaction `2 D_w(ρ, ρ') = ∬ w(x-y) dρ(x) dρ'(y)`. -/
noncomputable def mutW (w : X d → ℝ≥0∞) (ρ ρ' : Measure (X d)) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, w (x - y) ∂ρ' ∂ρ

/-- **Random exchange** (`cor:uniform`) for fermions, with the exact exchange term:
`½ ∬ w(x-y) (ρ⁽²⁾_N + ρ⁽²⁾_K)(x,y) dx dy ≤ 2 D_w(ρ_N, ρ_K) - 2 X_w(γ_N, γ_K)`. Moreover
`|X_w(γ_N, γ_K)| ≤ D_w(ρ_N, ρ_K)`, and `X_w(γ_N, γ_K) ≥ 0` if `w` is of positive type. -/
theorem random_exchange_fermion_exact {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) {N K : ℕ} (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp)
    (hfin : mutW w (Γ.ndens N) (Γ.ndens K) ≠ ∞) :
    (2⁻¹ * ∫⁻ p, w (p.1 - p.2) ∂(Γ.npair N + Γ.npair K)
      ≤ ENNReal.ofReal ((mutW w (Γ.ndens N) (Γ.ndens K)).toReal - excX w (Γ.nker N) (Γ.nker K)))
    ∧ |excX w (Γ.nker N) (Γ.nker K)| ≤ (mutW w (Γ.ndens N) (Γ.ndens K)).toReal
    ∧ (PosType w → 0 ≤ excX w (Γ.nker N) (Γ.nker K)) := by
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
  have eM : mutM w (fun _ : X d => Real.pi / 4) (Γ.ndens N) (Γ.ndens K) = 2⁻¹ * mutW w (Γ.ndens N) (Γ.ndens K) := by
    unfold mutM mutW
    simp_rw [mTh_const, lintegral_mul_const' _ _ h2]
    rw [mul_comm]
  have eX : excW w (fun _ : X d => Real.pi / 4) (Γ.nker N) (Γ.nker K) = 1 / 2 * excX w (Γ.nker N) (Γ.nker K) := by
    unfold excW excX
    have e : Real.sin (2 * (Real.pi / 4)) = 1 := by
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    simp only [e, mul_one]
  obtain ⟨k1, k2, k3⟩ := exchange_monotonicity_fermion hw hwe h hN hK
    (LipschitzWith.const (Real.pi / 4) : LipschitzWith 0 fun _ : X d => Real.pi / 4)
    (by rw [eM]; exact ENNReal.mul_ne_top h2 hfin)
  have hf : ∀ x : X d, ‖fderiv ℝ (fun _ : X d => Real.pi / 4) x‖ₑ ^ 2 = 0 := by
    intro x; rw [fderiv_const_apply, ← ofReal_norm, norm_zero]; simp
  have et : (2⁻¹ * mutW w (Γ.ndens N) (Γ.ndens K)).toReal = 1 / 2 * (mutW w (Γ.ndens N) (Γ.ndens K)).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  rw [eM, eX, et] at k1 k2
  rw [eX] at k3
  rw [lintegral_congr hf, lintegral_zero, mul_zero, add_zero] at k1
  simp_rw [mTh_const] at k1
  refine ⟨?_, ?_, fun hp => ?_⟩
  · rw [lintegral_mul_const' _ _ h2, ← mul_sub, ENNReal.ofReal_mul (by norm_num), ← mul_assoc, mul_right_comm,
      mul_comm (2⁻¹ : ℝ≥0∞) 2⁻¹, mul_assoc] at k1
    have e3 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [e3] at k1
    exact (ENNReal.mul_le_mul_iff_right (by simp) h2).1 k1
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at k2
    linarith
  · have := k3 hp
    linarith

end GCOT
