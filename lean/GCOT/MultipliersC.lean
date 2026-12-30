import GCOT.Multipliers

/-!
# The exact energy of complex multipliers (`thm:fer_multipliers`)
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

lemma enorm_sq_re_im (a : ℂ) : ‖a‖ₑ ^ 2 = ‖((a.re : ℝ) : ℂ)‖ₑ ^ 2 + ‖((a.im : ℝ) : ℂ)‖ₑ ^ 2 := by
  simp only [Flow.enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  congr 1; ring

/-- The energies of the real and imaginary parts add up. -/
lemma Flow.energy_re_im {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} (τ : Flow Z ν) {g : Z → ℂ} (hg : Measurable g) :
    τ.energy g = τ.energy (fun z => (((g z).re : ℝ) : ℂ)) + τ.energy (fun z => (((g z).im : ℝ) : ℂ)) := by
  have m1 : Measurable fun z => (((g z).re : ℝ) : ℂ) := Complex.measurable_ofReal.comp (Complex.measurable_re.comp hg)
  have m2 : Measurable fun z => (((g z).im : ℝ) : ℂ) := Complex.measurable_ofReal.comp (Complex.measurable_im.comp hg)
  unfold Flow.energy
  rw [ENNReal.iSup_add_iSup_of_monotone (Flow.quot_mono _ m1) (Flow.quot_mono _ m2)]
  congr 1; ext1 k
  unfold Flow.quot Flow.incr
  rw [← mul_add]
  congr 1
  have m3 : Measurable fun z => ‖(((g (τ.act (step k) z)).re : ℝ) : ℂ) - (((g z).re : ℝ) : ℂ)‖ₑ ^ 2 :=
    ((m1.comp (τ.mp _).measurable).sub m1).eNorm.pow_const 2
  rw [← lintegral_add_left m3]
  refine lintegral_congr fun z => ?_
  rw [enorm_sq_re_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_sub]

lemma kin_re_im {n : ℕ} {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ] {g : P × (Fin n → Pt d q) → ℂ}
    (hg : Measurable g) : kin μ g = kin μ (fun z => (((g z).re : ℝ) : ℂ)) + kin μ (fun z => (((g z).im : ℝ) : ℂ)) := by
  unfold kin kinOne
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => Flow.energy_re_im _ hg

/-- The real and imaginary parts of complex multipliers. -/
def reIm (f : ∀ n, A → (Fin n → X d) → ℂ) : ∀ n, A × Bool → (Fin n → X d) → ℝ := fun n a x =>
  if a.2 then (f n a.1 x).re else (f n a.1 x).im

/-- Symmetric complex multipliers which are bounded and Lipschitz uniformly in `n`. -/
structure UnifMultC (f : ∀ n, A → (Fin n → X d) → ℂ) : Prop where
  lipn : ∀ n a, ∃ L, LipschitzWith L (f n a)
  sym : ∀ n a (π : Equiv.Perm (Fin n)) x, f n a (x ∘ π) = f n a x
  bdd : ∃ M : ℝ, ∀ n a x, ‖f n a x‖ ≤ M
  lip : ∃ L : ℝ, ∀ n a (x : Fin n → X d) (i : Fin n) (v : X d), ‖f n a (x + Pi.single i v) - f n a x‖ ≤ L * ‖v‖

variable {f : ∀ n, A → (Fin n → X d) → ℂ}

lemma UnifMultC.fam (hf : UnifMultC f) (n : ℕ) : MultFam (f n) where
  meas := fun a => by obtain ⟨L, hL⟩ := hf.lipn n a; exact hL.continuous.measurable
  sym := hf.sym n
  bdd := by obtain ⟨M, hM⟩ := hf.bdd; exact ⟨M, hM n⟩

lemma UnifMultC.reIm (hf : UnifMultC f) : UnifMult (reIm f) where
  bl := by
    rintro n ⟨a, b⟩
    obtain ⟨L, hL⟩ := hf.lipn n a
    obtain ⟨M, hM⟩ := hf.bdd
    cases b
    · exact ⟨⟨1 * L, Complex.imCLM.lipschitzWith.weaken (by simp) |>.comp hL⟩, M,
        fun x => (Complex.abs_im_le_norm _).trans (hM n a x)⟩
    · exact ⟨⟨1 * L, Complex.reCLM.lipschitzWith.weaken (by simp) |>.comp hL⟩, M,
        fun x => (Complex.abs_re_le_norm _).trans (hM n a x)⟩
  sym := by rintro n ⟨a, b⟩ π x; unfold GCOT.reIm; rw [hf.sym]
  bdd := by
    obtain ⟨M, hM⟩ := hf.bdd
    refine ⟨M, ?_⟩
    rintro n ⟨a, b⟩ x
    cases b
    · exact (Complex.abs_im_le_norm _).trans (hM n a x)
    · exact (Complex.abs_re_le_norm _).trans (hM n a x)
  lip := by
    obtain ⟨L, hL⟩ := hf.lip
    refine ⟨L, ?_⟩
    rintro n ⟨a, b⟩ x i v
    cases b
    · show |(f n a (x + Pi.single i v)).im - (f n a x).im| ≤ _
      rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (hL n a x i v)
    · show |(f n a (x + Pi.single i v)).re - (f n a x).re| ≤ _
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hL n a x i v)

/-- The state `∑ₐ f_{n,a} Γ_n \overline{f_{n,a}}`. -/
noncomputable def GC.multC (Γ : GC d q s) (hf : UnifMultC f) : GC d q s := fun n => (Γ n).mult (hf.fam n)

/-- The state is real: its wave functions are real. -/
def GC.IsReal (Γ : GC d q s) : Prop := ∀ n z, ((Γ n).ψ z).im = 0

lemma GC.multC_same (Γ : GC d q s) (hf : UnifMultC f) (hr : Γ.IsReal ∨ ∀ n a x, (f n a x).im = 0) (n : ℕ) :
    (Γ.multC hf n).Same (Γ.multR hf.reIm n) := by
  constructor
  · refine Comp.measure_ext_lintegral fun F hF => ?_
    rw [Comp.lintegral_law _ hF, Comp.lintegral_law _ hF]
    show ((Γ n).mult (hf.fam n)).ex F = ((Γ n).mult (hf.reIm.fam n)).ex F
    rw [Comp.ex_mult _ _ hF, Comp.ex_mult _ _ hF]
    congr 1; ext1 z
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fintype.sum_bool, reIm, ite_true, Bool.false_eq_true, ite_false]
    simp only [← Flow.enorm_sq_eq_ofReal]
    exact enorm_sq_re_im _
  · show ((Γ n).mult (hf.fam n)).kinetic = ((Γ n).mult (hf.reIm.fam n)).kinetic
    rw [Comp.kinetic_mult, Comp.kinetic_mult, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fintype.sum_bool, reIm, ite_true, Bool.false_eq_true, ite_false]
    have hm : Measurable fun z : (Γ n).Ω × (Fin n → Pt d q) => f n a (pos z.2) * (Γ n).ψ z :=
      (((hf.fam n).meas a).comp (measurable_pos.comp measurable_snd)).mul (Γ n).meas
    rcases hr with hr | hr
    · rw [kin_re_im _ hm]
      have e1 : ∀ z : (Γ n).Ω × (Fin n → Pt d q), (Γ n).ψ z = ((((Γ n).ψ z).re : ℝ) : ℂ) := fun z =>
        Complex.ext (by simp) (by simpa using hr n z)
      congr 2 <;> ext1 z
      · rw [e1 z, ← Complex.ofReal_mul, Complex.re_mul_ofReal]
      · rw [e1 z, ← Complex.ofReal_mul, Complex.im_mul_ofReal]
    · have e1 : ∀ x, f n a x = (((f n a x).re : ℝ) : ℂ) := fun x => Complex.ext (by simp) (by simpa using hr n a x)
      have e2 : kin (Γ n).μ (fun z => (((f n a (pos z.2)).im : ℝ) : ℂ) * (Γ n).ψ z) = 0 := by
        simp only [hr n a, Complex.ofReal_zero, zero_mul]
        unfold kin kinOne Flow.energy Flow.quot Flow.incr; simp
      rw [e2, add_zero]
      congr 1; ext1 z
      rw [← e1]

/-- The cost of the gradients, `∑ₙ ∑ₐ ∫ |∇f_{n,a}|² P_n` with `|∇f|² = |∇ Re f|² + |∇ Im f|²`. -/
noncomputable def GC.gradCostC (Γ : GC d q s) (f : ∀ n, A → (Fin n → X d) → ℂ) : ℝ≥0∞ :=
  ∑' n, ∑ a, expect (Γ n).μ (Γ n).ψ fun z =>
    gradSqP (fun x => (f n a x).re) (pos z) + gradSqP (fun x => (f n a x).im) (pos z)

lemma GC.gradCostC_eq (Γ : GC d q s) (hf : UnifMultC f) : Γ.gradCostC f = Γ.gradCost (reIm f) := by
  unfold GC.gradCostC GC.gradCost
  refine tsum_congr fun n => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  exact expect_add _ (Γ n).meas ((measurable_gradSqP (hf.reIm.bl n (a, true)).continuous).comp measurable_pos)

lemma GC.congr_same {Γ Γ' : GC d q s} (h : ∀ n, (Γ n).Same (Γ' n)) {w : X d → ℝ≥0∞} (hw : Measurable w) (ħ : ℝ) :
    Γ.tot = Γ'.tot ∧ Γ.dens = Γ'.dens ∧ Γ.energy ħ w = Γ'.energy ħ w := by
  refine ⟨tsum_congr fun n => Comp.trace_congr (h n).1, ?_, ?_⟩
  · unfold GC.dens
    congr 1; ext1 n
    exact Comp.dens_congr (h n).1
  · rw [GC.energy_eq_tsum, GC.energy_eq_tsum]
    exact tsum_congr fun n => (h n).energy ħ hw

/-- **Exact energy of multipliers** (`thm:fer_multipliers`). Let `Γ*` be a minimizer and let `f_{n,a}` be symmetric
multipliers, bounded and Lipschitz uniformly in `n`, such that `Γ_n = ∑ₐ f_{n,a} Γ*_n \overline{f_{n,a}}` is a state with the
density of `Γ*`. If `Γ*` or the functions `f_{n,a}` are real, then `E(Γ) = F^ħ(ρ) + ħ² ∑ₙ ∑ₐ ∫ |∇f_{n,a}|² P_n`. -/
theorem GC.IsMinimizer.multipliers {Γ : GC d q s} {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w)
    (h : Γ.IsMinimizer ħ w) (hf : UnifMultC f) (hr : Γ.IsReal ∨ ∀ n a x, (f n a x).im = 0)
    (ht : (Γ.multC hf).tot = 1) (hd : (Γ.multC hf).dens = Γ.dens) :
    (Γ.multC hf).energy ħ w
      = GC.universalF d q s ħ w Γ.dens + ENNReal.ofReal (ħ ^ 2) * Γ.gradCostC f := by
  obtain ⟨h1, h2, h3⟩ := GC.congr_same (Γ.multC_same hf hr) hw ħ
  rw [h3, Γ.gradCostC_eq hf, ← h.energy_eq]
  exact h.energy_multR hħ hw hf.reIm (h1.symm.trans ht) (h2.symm.trans hd)

/-- Such a state is a minimizer if and only if `∇f_{n,a} = 0` almost everywhere on `{P_n > 0}`. -/
theorem GC.IsMinimizer.multipliers_min_iff {Γ : GC d q s} {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w)
    (h : Γ.IsMinimizer ħ w) (hf : UnifMultC f) (hr : Γ.IsReal ∨ ∀ n a x, (f n a x).im = 0)
    (ht : (Γ.multC hf).tot = 1) (hd : (Γ.multC hf).dens = Γ.dens) :
    (Γ.multC hf).IsMinimizer ħ w ↔ Γ.gradCostC f = 0 := by
  have h1 := h.multipliers hħ hw hf hr ht hd
  rw [← h.energy_eq] at h1
  have he : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by simpa using hħ
  constructor
  · intro h2
    have h3 := h2.min Γ h.tot_eq hd.symm
    rw [h1] at h3
    have h4 := (ENNReal.add_le_add_iff_left h.energy_fin).1 (h3.trans (add_zero _).ge)
    rcases mul_eq_zero.1 (le_antisymm h4 zero_le) with h5 | h5
    · exact absurd h5 he
    · exact h5
  · intro h2
    rw [h2, mul_zero, add_zero] at h1
    exact ⟨ht, by rw [hd]; exact h.dens_fin, by rw [h1]; exact h.energy_fin,
      fun Γ' a1 a2 => by rw [h1]; exact h.min Γ' a1 (a2.trans hd)⟩

end GCOT
