import GCOT.Mult
import GCOT.BosonExcess

/-!
# The states obtained by multiplication operators

For functions `Fₐ` of the positions, `Comp.mult` is the component `∑ₐ Fₐ Γ_n \overline{Fₐ}`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### Finite families -/

section fam

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The energy of a finite family. -/
lemma energy_count_prod {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (ν : Measure Y) [SFinite ν]
    {m : Measure Z} [SFinite m] (τ : Flow Z m) {G : (A × Y) × Z → ℂ} (hG : Measurable G) :
    (τ.prodRight ((Measure.count : Measure A).prod ν)).energy G
      = ∑ a, (τ.prodRight ν).energy fun z : Y × Z => G ((a, z.1), z.2) := by
  have hGa : ∀ a, Measurable fun z : Y × Z => G ((a, z.1), z.2) := fun a => by fun_prop
  unfold Flow.energy
  rw [ENNReal.finsetSum_iSup_of_monotone fun a => Flow.quot_mono _ (hGa a)]
  congr 1; ext1 k
  unfold Flow.quot Flow.incr
  rw [← Finset.mul_sum]
  congr 1
  have hm : Measurable fun w : (A × Y) × Z => ‖G ((τ.prodRight ((Measure.count : Measure A).prod ν)).act (step k) w)
      - G w‖ₑ ^ 2 :=
    ((hG.comp ((τ.prodRight _).mp _).measurable).sub hG).eNorm.pow_const 2
  rw [lintegral_count_prod ν m hm]
  rfl

end fam

/-! ### Square roots of bounded Lipschitz functions -/

lemma abs_sqrt_sub_le {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) : |√a - √b| ≤ |a - b| := by
  have hp := Real.sq_sqrt (show 0 ≤ a by linarith)
  have hr := Real.sq_sqrt (show 0 ≤ b by linarith)
  have hp0 := Real.sqrt_nonneg a
  have hr0 := Real.sqrt_nonneg b
  have e : a - b = (√a - √b) * (√a + √b) := by linear_combination hr - hp
  have h3 : 1 ≤ √a + √b := by nlinarith [mul_nonneg hp0 hr0]
  rw [e, abs_mul, abs_of_nonneg (show 0 ≤ √a + √b by linarith)]
  nlinarith [abs_nonneg (√a - √b)]

lemma BL.add {E : Type*} [PseudoMetricSpace E] {f g : E → ℝ} (hf : BL f) (hg : BL g) : BL fun x => f x + g x := by
  obtain ⟨⟨L, hL⟩, M, hM⟩ := hf
  obtain ⟨⟨L', hL'⟩, M', hM'⟩ := hg
  exact ⟨⟨L + L', hL.add hL'⟩, M + M', fun x => (abs_add_le _ _).trans (add_le_add (hM x) (hM' x))⟩

lemma BL.sum {E : Type*} [PseudoMetricSpace E] {A : Type*} (S : Finset A) {f : A → E → ℝ} (hf : ∀ a, BL (f a)) :
    BL fun x => ∑ a ∈ S, f a x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using BL.const (0 : ℝ)
  | insert a T ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih

lemma BL.sqrt {E : Type*} [PseudoMetricSpace E] {f : E → ℝ} (hf : BL f) (h : ∀ x, 1 / 2 ≤ f x) : BL fun x => √(f x) := by
  obtain ⟨⟨L, hL⟩, M, hM⟩ := hf
  refine ⟨⟨L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, M + 1, fun x => ?_⟩
  · rw [Real.dist_eq]
    refine (abs_sqrt_sub_le (h x) (h y)).trans ?_
    rw [← Real.dist_eq]; exact hL.dist_le_mul x y
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by have := (abs_nonneg _).trans (hM x); linarith)]
    have := hM x
    rw [abs_of_nonneg (by linarith [h x])] at this
    nlinarith [h x]

/-! ### The states -/

variable {d q n : ℕ} {s : Stat} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- A family of symmetric bounded multipliers. -/
structure MultFam (F : A → (Fin n → X d) → ℂ) : Prop where
  meas : ∀ a, Measurable (F a)
  sym : ∀ a (π : Equiv.Perm (Fin n)) x, F a (x ∘ π) = F a x
  bdd : ∃ M : ℝ, ∀ a x, ‖F a x‖ ≤ M

variable {F : A → (Fin n → X d) → ℂ} (C : Comp d q s n)

lemma MultFam.measurable_ψ (hF : MultFam F) : Measurable fun w : (A × C.Ω) × (Fin n → Pt d q) =>
    F w.1.1 (pos w.2) * C.ψ (w.1.2, w.2) := by
  have h1 : Measurable fun w : A × (Fin n → X d) => F w.1 w.2 :=
    measurable_from_prod_countable_right fun a => hF.meas a
  have h2 : Measurable fun w : (A × C.Ω) × (Fin n → Pt d q) => F w.1.1 (pos w.2) :=
    h1.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_pos.comp measurable_snd))
  exact h2.mul (C.meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-- The component `∑ₐ Fₐ Γ_n \overline{Fₐ}`. -/
noncomputable def Comp.mult (hF : MultFam F) : Comp d q s n where
  Ω := A × C.Ω
  mΩ := inferInstance
  μ := (Measure.count : Measure A).prod C.μ
  sf := inferInstance
  ψ w := F w.1.1 (pos w.2) * C.ψ (w.1.2, w.2)
  meas := hF.measurable_ψ C
  symm := fun π ω z => by
    have h1 : pos (z ∘ π) = pos z ∘ π := rfl
    dsimp only
    rw [h1, hF.sym, C.symm]; ring
  fin := by
    obtain ⟨M, hM⟩ := hF.bdd
    unfold mass
    rw [lintegral_count_prod C.μ _ ((hF.measurable_ψ C).eNorm.pow_const 2)]
    refine ENNReal.sum_ne_top.2 fun a _ => ?_
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (M ^ 2) * mass C.μ C.ψ)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top C.fin) ?_
    unfold mass
    rw [← lintegral_const_mul _ C.measurable_sq]
    refine lintegral_mono fun z => ?_
    rw [eNorm_mul, mul_pow]
    gcongr
    rw [Flow.enorm_sq_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hM _ _) 2)

lemma Comp.kernel_mult (hF : MultFam F) (z z' : Fin n → Pt d q) :
    (C.mult hF).kernel z z' = ∑ a, F a (pos z) * C.kernel z z' * (starRingEnd ℂ) (F a (pos z')) := by
  have e : ∀ w : A × C.Ω, F w.1 (pos z) * C.ψ (w.2, z) * (starRingEnd ℂ) (F w.1 (pos z') * C.ψ (w.2, z'))
      = (F w.1 (pos z) * (starRingEnd ℂ) (F w.1 (pos z'))) * (C.ψ (w.2, z) * (starRingEnd ℂ) (C.ψ (w.2, z'))) := by
    intro w; rw [map_mul]; ring
  show ∫ w : A × C.Ω, F w.1 (pos z) * C.ψ (w.2, z) * (starRingEnd ℂ) (F w.1 (pos z') * C.ψ (w.2, z'))
    ∂((Measure.count : Measure A).prod C.μ) = _
  simp only [e]
  rw [integral_prod_mul (fun a => F a (pos z) * (starRingEnd ℂ) (F a (pos z')))
    (fun ω => C.ψ (ω, z) * (starRingEnd ℂ) (C.ψ (ω, z')))]
  rw [integral_count, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by unfold Comp.kernel; ring

lemma Comp.ex_mult (hF : MultFam F) {O : (Fin n → Pt d q) → ℝ≥0∞} (hO : Measurable O) :
    (C.mult hF).ex O = C.ex fun z => (∑ a, ENNReal.ofReal (‖F a (pos z)‖ ^ 2)) * O z := by
  have hm := hF.measurable_ψ C
  unfold Comp.ex expect
  show ∫⁻ w : (A × C.Ω) × (Fin n → Pt d q), O w.2 * ‖F w.1.1 (pos w.2) * C.ψ (w.1.2, w.2)‖ₑ ^ 2
    ∂(((Measure.count : Measure A).prod C.μ).prod (confMeas d q (Fin n))) = _
  have hm' : Measurable fun w : (A × C.Ω) × (Fin n → Pt d q) =>
      O w.2 * ‖F w.1.1 (pos w.2) * C.ψ (w.1.2, w.2)‖ₑ ^ 2 := (hO.comp measurable_snd).mul (hm.eNorm.pow_const 2)
  rw [lintegral_count_prod C.μ _ hm']
  have hma : ∀ a, Measurable fun z : C.Ω × (Fin n → Pt d q) =>
      O z.2 * ‖F a (pos z.2) * C.ψ (z.1, z.2)‖ₑ ^ 2 := fun a =>
    (hO.comp measurable_snd).mul ((((hF.meas a).comp (measurable_pos.comp measurable_snd)).mul C.meas).eNorm.pow_const 2)
  rw [← lintegral_finsetSum _ fun a _ => hma a]
  refine lintegral_congr fun z => ?_
  show _ = (∑ a, ENNReal.ofReal (‖F a (pos z.2)‖ ^ 2)) * O z.2 * ‖C.ψ z‖ₑ ^ 2
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eNorm_mul, mul_pow, Flow.enorm_sq_eq_ofReal (F a _)]
  ring

lemma Comp.kinetic_mult (hF : MultFam F) :
    (C.mult hF).kinetic = ∑ a, kin C.μ fun z => F a (pos z.2) * C.ψ z := by
  have e : ∀ (i : Fin n) (c : Fin d), ((partFlow d q (Fin n) i (coord c)).prodRight (C.mult hF).μ).energy (C.mult hF).ψ
      = ∑ a, ((partFlow d q (Fin n) i (coord c)).prodRight C.μ).energy fun z => F a (pos z.2) * C.ψ z := fun i c =>
    energy_count_prod C.μ (partFlow d q (Fin n) i (coord c)) (hF.measurable_ψ C)
  have h1 : (C.mult hF).kinetic = ∑ i, ∑ c, ∑ a, ((partFlow d q (Fin n) i (coord c)).prodRight C.μ).energy
      fun z => F a (pos z.2) * C.ψ z := by
    unfold Comp.kinetic kin kinOne
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => e i c
  rw [h1]
  unfold kin kinOne
  have e2 : ∀ i : Fin n, ∑ c : Fin d, ∑ a : A, ((partFlow d q (Fin n) i (coord c)).prodRight C.μ).energy
        (fun z => F a (pos z.2) * C.ψ z)
      = ∑ a : A, ∑ c : Fin d, ((partFlow d q (Fin n) i (coord c)).prodRight C.μ).energy
        (fun z => F a (pos z.2) * C.ψ z) := fun i => Finset.sum_comm
  simp only [e2]
  exact Finset.sum_comm

end GCOT
