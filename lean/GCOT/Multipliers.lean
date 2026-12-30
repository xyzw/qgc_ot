import GCOT.MultState
import GCOT.TransferCore

/-!
# The exact energy of multipliers (`thm:fer_multipliers`)

Let `Γ*` be a bosonic or fermionic minimizer and let `f_{n,a}` be symmetric functions of the positions, bounded and
Lipschitz uniformly in `n`, such that the state `Γ_n = ∑ₐ f_{n,a} Γ*_n \overline{f_{n,a}}` has the density of `Γ*`. Then
`E(Γ) = F^ħ(ρ) + ħ² ∑ₙ ∑ₐ ∫ |∇f_{n,a}|² P_n`, if `Γ*` is real or if the functions are real.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The cost of the gradients of a family of real multipliers, `∑ₙ ∑ₐ ∫ |∇f_{n,a}|² P_n`. -/
noncomputable def GC.gradCost (Γ : GC d q s) (F : ∀ n, A → (Fin n → X d) → ℝ) : ℝ≥0∞ :=
  ∑' n, ∑ a, expect (Γ n).μ (Γ n).ψ fun z => gradSqP (F n a) (pos z)

/-- Uniformly bounded and Lipschitz symmetric real multipliers. The Lipschitz constant is the one with respect to the
position of each particle, hence the condition is weaker than a uniform Lipschitz constant on `(ℝ^d)^n`. -/
structure UnifMult (F : ∀ n, A → (Fin n → X d) → ℝ) : Prop where
  bl : ∀ n a, BL (F n a)
  sym : ∀ n a (π : Equiv.Perm (Fin n)) x, F n a (x ∘ π) = F n a x
  bdd : ∃ M : ℝ, ∀ n a x, |F n a x| ≤ M
  lip : ∃ L : ℝ, ∀ n a (x : Fin n → X d) (i : Fin n) (v : X d), |F n a (x + Pi.single i v) - F n a x| ≤ L * ‖v‖

lemma UnifMult.fam {F : ∀ n, A → (Fin n → X d) → ℝ} (hF : UnifMult F) (n : ℕ) :
    MultFam fun a x => ((F n a x : ℝ) : ℂ) where
  meas := fun a => Complex.measurable_ofReal.comp (hF.bl n a).continuous.measurable
  sym := fun a π x => by rw [hF.sym]
  bdd := by
    obtain ⟨M, hM⟩ := hF.bdd
    exact ⟨M, fun a x => by rw [Complex.norm_real]; exact hM n a x⟩

/-- The state `∑ₐ f_{n,a} Γ_n f_{n,a}`. -/
noncomputable def GC.multR (Γ : GC d q s) {F : ∀ n, A → (Fin n → X d) → ℝ} (hF : UnifMult F) : GC d q s :=
  fun n => (Γ n).mult (hF.fam n)

/-- A partial derivative of a function which is Lipschitz with respect to each particle. -/
lemma enorm_lineDeriv_le {n : ℕ} {u : (Fin n → X d) → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (h : ∀ (x : Fin n → X d) (i : Fin n) (v : X d), |u (x + Pi.single i v) - u x| ≤ L * ‖v‖) (x : Fin n → X d)
    (i : Fin n) (c : Fin d) : ‖lineDeriv ℝ u x (dirP i c)‖ₑ ^ 2 ≤ ENNReal.ofReal (L ^ 2) := by
  have h1 : ‖lineDeriv ℝ u x (dirP i c)‖ ≤ L := by
    unfold lineDeriv
    refine norm_deriv_le_of_lip' hL0 ?_
    refine Eventually.of_forall fun t => ?_
    have e : ∀ t : ℝ, t • (dirP i c : Fin n → X d) = Pi.single i (t • coord c) := fun t => by
      unfold dirP; rw [← Pi.single_smul]
    have h2 := h x i (t • coord c)
    rw [zero_smul, add_zero, sub_zero, e, Real.norm_eq_abs]
    refine h2.trans ?_
    rw [norm_smul]
    simp
  rw [Flow.enorm_sq_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h1 2)

lemma GC.gradCost_le (Γ : GC d q s) {F : ∀ n, A → (Fin n → X d) → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ n a (x : Fin n → X d) (i : Fin n) (v : X d), |F n a (x + Pi.single i v) - F n a x| ≤ L * ‖v‖) :
    Γ.gradCost F ≤ ENNReal.ofReal (L ^ 2) * ((Fintype.card A * d : ℕ) * Γ.dens Set.univ) := by
  unfold GC.gradCost
  rw [Γ.dens_univ, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  have h1 : ∀ a, expect (Γ n).μ (Γ n).ψ (fun z => gradSqP (F n a) (pos z))
      ≤ (n * d : ℕ) * ENNReal.ofReal (L ^ 2) * (Γ n).trace := by
    intro a
    unfold expect Comp.trace mass
    rw [← lintegral_const_mul _ (Γ n).measurable_sq]
    refine lintegral_mono fun z => ?_
    gcongr
    unfold gradSqP
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ =>
      enorm_lineDeriv_le hL0 (hL n a) (pos z.2) i c).trans (le_of_eq ?_)
    simp [mul_assoc]
  refine (Finset.sum_le_sum fun a _ => h1 a).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast; ring

/-! ### The polarization identities -/

section polar

variable {n : ℕ} (C : Comp d q s n)

lemma kin_polarize (hk : C.kinetic ≠ ∞) {B : Type*} [Fintype B] {p : B → ℝ} (hp : ∀ a, 0 ≤ p a)
    {H : B → (Fin n → X d) → ℝ} {G : (Fin n → X d) → ℝ} (hH : ∀ a, BL (H a)) (hG : BL G)
    (h : ∀ x, ∑ a, p a * H a x ^ 2 = G x ^ 2) :
    ∑ a, ENNReal.ofReal (p a) * kin C.μ (fun z => (H a (pos z.2) : ℂ) * C.ψ z)
        + expect C.μ C.ψ (fun z => gradSqP G (pos z))
      = kin C.μ (fun z => (G (pos z.2) : ℂ) * C.ψ z)
        + ∑ a, ENNReal.ofReal (p a) * expect C.μ C.ψ (fun z => gradSqP (H a) (pos z)) := by
  have hi : ∀ i, kinOne C.μ i C.ψ ≠ ∞ := fun i h => hk (ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ _, h⟩)
  have key := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ) fun i _ =>
    kinOne_polarize C.μ C.meas C.fin i (hi i) hp hH hG h
  have e1 : ∀ u : (Fin n → X d) → ℝ, Continuous u → expect C.μ C.ψ (fun z => gradSqP u (pos z))
      = ∑ i, expect C.μ C.ψ (fun z => gradOne u i (pos z)) := by
    intro u hu
    simp only [← sum_gradOne]
    exact expect_sum C.μ C.meas fun i => (measurable_gradOne hu i).comp measurable_pos
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at key
  nth_rewrite 2 [Finset.sum_comm] at key
  rw [e1 G hG.continuous]
  simp only [fun a => e1 (H a) (hH a).continuous]
  unfold kin
  simp only [Finset.mul_sum]
  exact key

lemma gradSqP_const (c : ℝ) (x : Fin n → X d) : gradSqP (fun _ => c) x = 0 := by
  unfold gradSqP
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun c' _ => ?_
  have : lineDeriv ℝ (fun _ : Fin n → X d => c) x (dirP i c') = 0 := by unfold lineDeriv; simp
  rw [this]; simp

lemma expect_zero {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ] (f : P × (Fin n → Pt d q) → ℂ) :
    expect μ f (fun _ => 0) = 0 := by unfold expect; simp

/-- The expectation in the state of the multipliers, for a real family. -/
lemma Comp.ex_multR {F : A → (Fin n → X d) → ℝ} (hF : MultFam fun a x => ((F a x : ℝ) : ℂ))
    {O : (Fin n → Pt d q) → ℝ≥0∞} (hO : Measurable O) :
    (C.mult hF).ex O = C.ex fun z => ENNReal.ofReal (∑ a, F a (pos z) ^ 2) * O z := by
  rw [C.ex_mult hF hO]
  congr 1; ext1 z
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => sq_nonneg _]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

end polar

lemma GC.energy_multR (Γ : GC d q s) {F : ∀ n, A → (Fin n → X d) → ℝ} (hF : UnifMult F) (ħ : ℝ) (w : X d → ℝ≥0∞) (n : ℕ) : (Γ.multR hF n).energy ħ w
    = ENNReal.ofReal (ħ ^ 2) * ∑ a, kin (Γ n).μ (fun z => (F n a (pos z.2) : ℂ) * (Γ n).ψ z)
      + (Γ.multR hF n).cost w := by
  unfold Comp.energy
  congr 2
  exact (Γ n).kinetic_mult (hF.fam n)

section main

variable (Γ : GC d q s) {F : ∀ n, A → (Fin n → X d) → ℝ} (hF : UnifMult F)
  {G : ∀ n, Unit → (Fin n → X d) → ℝ} (hG : UnifMult G) {t : ℝ}
include hF hG

lemma measurable_sumSq (n : ℕ) : Measurable fun z : Fin n → Pt d q => ENNReal.ofReal (∑ a, F n a (pos z) ^ 2) :=
  (Finset.measurable_fun_sum _ fun a _ =>
    ((hF.bl n a).continuous.measurable.comp measurable_pos).pow_const 2).ennreal_ofReal

lemma GC.ex_polar1 (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : ∀ n x, (1 - t) + t * ∑ a, F n a x ^ 2 = G n () x ^ 2) (n : ℕ)
    {O : (Fin n → Pt d q) → ℝ≥0∞} (hO : Measurable O) :
    ENNReal.ofReal t * (Γ.multR hF n).ex O + ENNReal.ofReal (1 - t) * (Γ n).ex O = (Γ.multR hG n).ex O := by
  have e1 := (Γ n).ex_multR (hF.fam n) hO
  have e2 := (Γ n).ex_multR (hG.fam n) hO
  have m1 := measurable_sumSq (q := q) hF hG n
  show ENNReal.ofReal t * ((Γ n).mult (hF.fam n)).ex O + _ = ((Γ n).mult (hG.fam n)).ex O
  rw [e1, e2]
  unfold Comp.ex
  rw [← expect_const_mul _ ENNReal.ofReal_ne_top, ← expect_const_mul _ ENNReal.ofReal_ne_top,
    ← expect_add _ (Γ n).meas ((m1.fun_mul hO).const_mul _)]
  congr 1; ext1 z
  rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_add
    (mul_nonneg ht0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by linarith)]
  congr 2
  rw [add_comm, h]; simp

lemma GC.ex_polar2 (ht0 : 0 ≤ t) (h : ∀ n x, G n () x ^ 2 + t * ∑ a, F n a x ^ 2 = 1 + t) (n : ℕ)
    {O : (Fin n → Pt d q) → ℝ≥0∞} (hO : Measurable O) :
    (Γ.multR hG n).ex O + ENNReal.ofReal t * (Γ.multR hF n).ex O = ENNReal.ofReal (1 + t) * (Γ n).ex O := by
  have e1 := (Γ n).ex_multR (hF.fam n) hO
  have e2 := (Γ n).ex_multR (hG.fam n) hO
  have m2 : Measurable fun z : Fin n → Pt d q => ENNReal.ofReal (∑ a, G n a (pos z) ^ 2) :=
    (Finset.measurable_fun_sum _ fun a _ =>
      ((hG.bl n a).continuous.measurable.comp measurable_pos).pow_const 2).ennreal_ofReal
  show ((Γ n).mult (hG.fam n)).ex O + ENNReal.ofReal t * ((Γ n).mult (hF.fam n)).ex O = _
  rw [e1, e2]
  unfold Comp.ex
  rw [← expect_const_mul _ ENNReal.ofReal_ne_top, ← expect_const_mul _ ENNReal.ofReal_ne_top,
    ← expect_add _ (Γ n).meas (m2.fun_mul hO)]
  congr 1; ext1 z
  rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_add
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg ht0 (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  congr 2
  rw [← h n (pos z)]; simp

/-- The first polarization identity. -/
lemma GC.polar1 (hk : Γ.kinetic ≠ ∞) {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : ∀ n x, (1 - t) + t * ∑ a, F n a x ^ 2 = G n () x ^ 2) :
    ENNReal.ofReal t * (Γ.multR hF).energy ħ w + ENNReal.ofReal (1 - t) * Γ.energy ħ w
        + ENNReal.ofReal (ħ ^ 2) * Γ.gradCost G
      = (Γ.multR hG).energy ħ w + ENNReal.ofReal t * (ENNReal.ofReal (ħ ^ 2) * Γ.gradCost F) := by
  simp only [GC.energy_eq_tsum, GC.gradCost]
  simp only [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun n => ?_
  have hkn : (Γ n).kinetic ≠ ∞ := fun h => hk (tsum_eq_top_of_eq_top ⟨n, h⟩)
  rw [Γ.energy_multR hF, Γ.energy_multR hG]
  have hc := Γ.ex_polar1 hF hG ht0 ht1 h n (Comp.measurable_cost (q := q) (n := n) hw)
  have hc' : ENNReal.ofReal t * (Γ.multR hF n).cost w + ENNReal.ofReal (1 - t) * (Γ n).cost w
    = (Γ.multR hG n).cost w := hc
  have hp := kin_polarize (Γ n) hkn (B := Option A) (p := fun a => a.elim (1 - t) fun _ => t)
    (by rintro (_ | a); · simpa using ht1
        · simpa using ht0)
    (H := fun a => a.elim (fun _ => 1) (F n)) (G := G n ())
    (by rintro (_ | a); · exact BL.const 1
        · exact hF.bl n a) (hG.bl n ())
    (by intro x; rw [Fintype.sum_option, ← h n x, Finset.mul_sum]; simp)
  simp only [Fintype.sum_option, Option.elim] at hp
  simp only [gradSqP_const, expect_zero, mul_zero, zero_add, Complex.ofReal_one, one_mul, ← Finset.mul_sum] at hp
  rw [Fintype.sum_unique (fun a : Unit => kin (Γ n).μ (fun z => (G n a (pos z.2) : ℂ) * (Γ n).ψ z)),
    Fintype.sum_unique (fun a : Unit => expect (Γ n).μ (Γ n).ψ fun z => gradSqP (G n a) (pos z)), ← hc']
  unfold Comp.energy
  calc _ = ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal (1 - t) * kin (Γ n).μ (Γ n).ψ
        + ENNReal.ofReal t * ∑ a, kin (Γ n).μ (fun z => (F n a (pos z.2) : ℂ) * (Γ n).ψ z)
        + expect (Γ n).μ (Γ n).ψ fun z => gradSqP (G n ()) (pos z))
        + (ENNReal.ofReal t * (Γ.multR hF n).cost w + ENNReal.ofReal (1 - t) * (Γ n).cost w) := by
        unfold Comp.kinetic; ring
    _ = _ := by rw [hp]; ring

/-- The second polarization identity. -/
lemma GC.polar2 (hk : Γ.kinetic ≠ ∞) {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w) (ht0 : 0 ≤ t)
    (h : ∀ n x, G n () x ^ 2 + t * ∑ a, F n a x ^ 2 = 1 + t) :
    (Γ.multR hG).energy ħ w + ENNReal.ofReal t * (Γ.multR hF).energy ħ w
      = ENNReal.ofReal (1 + t) * Γ.energy ħ w + ENNReal.ofReal (ħ ^ 2) * Γ.gradCost G
        + ENNReal.ofReal t * (ENNReal.ofReal (ħ ^ 2) * Γ.gradCost F) := by
  simp only [GC.energy_eq_tsum, GC.gradCost]
  simp only [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun n => ?_
  have hkn : (Γ n).kinetic ≠ ∞ := fun h => hk (tsum_eq_top_of_eq_top ⟨n, h⟩)
  rw [Γ.energy_multR hF, Γ.energy_multR hG]
  have hc := Γ.ex_polar2 hF hG ht0 h n (Comp.measurable_cost (q := q) (n := n) hw)
  have hc' : (Γ.multR hG n).cost w + ENNReal.ofReal t * (Γ.multR hF n).cost w
    = ENNReal.ofReal (1 + t) * (Γ n).cost w := hc
  have hp := kin_polarize (Γ n) hkn (B := Option A) (p := fun a => a.elim 1 fun _ => t)
    (by rintro (_ | a); · simp
        · simpa using ht0)
    (H := fun a => a.elim (G n ()) (F n)) (G := fun _ => √(1 + t))
    (by rintro (_ | a); · exact hG.bl n ()
        · exact hF.bl n a) (BL.const _)
    (by intro x; rw [Fintype.sum_option, Real.sq_sqrt (by linarith), ← h n x, Finset.mul_sum]; simp)
  simp only [Fintype.sum_option, Option.elim] at hp
  have e1 : kin (Γ n).μ (fun z => ((√(1 + t) : ℝ) : ℂ) * (Γ n).ψ z) = ENNReal.ofReal (1 + t) * (Γ n).kinetic := by
    rw [kin_const_mul, Flow.enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]
    rfl
  simp only [gradSqP_const, expect_zero, add_zero, ENNReal.ofReal_one, one_mul, ← Finset.mul_sum, e1] at hp
  rw [Fintype.sum_unique (fun a : Unit => kin (Γ n).μ (fun z => (G n a (pos z.2) : ℂ) * (Γ n).ψ z)),
    Fintype.sum_unique (fun a : Unit => expect (Γ n).μ (Γ n).ψ fun z => gradSqP (G n a) (pos z))]
  unfold Comp.energy
  calc _ = ENNReal.ofReal (ħ ^ 2) * (kin (Γ n).μ (fun z => (G n () (pos z.2) : ℂ) * (Γ n).ψ z)
        + ENNReal.ofReal t * ∑ a, kin (Γ n).μ (fun z => (F n a (pos z.2) : ℂ) * (Γ n).ψ z))
        + ((Γ.multR hG n).cost w + ENNReal.ofReal t * (Γ.multR hF n).cost w) := by ring
    _ = _ := by rw [hp, hc']; ring

end main

/-! ### The theorem for real multipliers -/

lemma sq_sum_sub_le {ι' : Type*} [Fintype ι'] {a b : ι' → ℝ} {M δ : ℝ} (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ M)
    (hab : ∀ i, |a i - b i| ≤ δ) : |∑ i, a i ^ 2 - ∑ i, b i ^ 2| ≤ Fintype.card ι' * (2 * M) * δ := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : ι', 2 * M * δ := Finset.sum_le_sum fun i _ => by
        have e : a i ^ 2 - b i ^ 2 = (a i + b i) * (a i - b i) := by ring
        rw [e, abs_mul]
        have e2 : |a i + b i| ≤ 2 * M := (abs_add_le _ _).trans (by linarith [ha i, hb i])
        exact mul_le_mul e2 (hab i) (abs_nonneg _) ((abs_nonneg _).trans e2)
    _ = _ := by simp; ring

/-- The square roots `√(α + β ∑ₐ f_{n,a}²)` are admissible multipliers. -/
lemma UnifMult.sqrt {F : ∀ n, A → (Fin n → X d) → ℝ} (hF : UnifMult F) {M L : ℝ} (hM : ∀ n a x, |F n a x| ≤ M)
    (hL : ∀ n a (x : Fin n → X d) (i : Fin n) (v : X d), |F n a (x + Pi.single i v) - F n a x| ≤ L * ‖v‖)
    {α β : ℝ} (h : ∀ n x, 1 / 2 ≤ α + β * ∑ a, F n a x ^ 2) :
    UnifMult (A := Unit) (fun n _ x => √(α + β * ∑ a, F n a x ^ 2)) ∧
      ∀ n (_ : Unit) (x : Fin n → X d) (i : Fin n) (v : X d),
        |√(α + β * ∑ a, F n a (x + Pi.single i v) ^ 2) - √(α + β * ∑ a, F n a x ^ 2)|
          ≤ |β| * (Fintype.card A * (2 * M) * L) * ‖v‖ := by
  have hl : ∀ n (_ : Unit) (x : Fin n → X d) (i : Fin n) (v : X d),
        |√(α + β * ∑ a, F n a (x + Pi.single i v) ^ 2) - √(α + β * ∑ a, F n a x ^ 2)|
          ≤ |β| * (Fintype.card A * (2 * M) * L) * ‖v‖ := by
    intro n _ x i v
    refine (abs_sqrt_sub_le (h n _) (h n x)).trans ?_
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (sq_sum_sub_le (fun a => hM n a _) (fun a => hM n a _) (fun a => hL n a x i v)).trans (le_of_eq ?_)
    ring
  refine ⟨⟨fun n _ => ?_, fun n _ π x => ?_, ?_, _, hl⟩, hl⟩
  · refine BL.sqrt ?_ (h n)
    exact (BL.const α).add ((BL.sum _ fun a => (hF.bl n a).pow 2).const_mul β)
  · simp only [hF.sym]
  · refine ⟨|α| + |β| * (Fintype.card A * M ^ 2) + 1, fun n _ x => ?_⟩
    have h1 : |∑ a, F n a x ^ 2| ≤ Fintype.card A * M ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _a : A, M ^ 2 := Finset.sum_le_sum fun a _ => by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM n a x) 2
        _ = _ := by simp
    have h2 : α + β * ∑ a, F n a x ^ 2 ≤ |α| + |β| * (Fintype.card A * M ^ 2) := by
      refine (le_abs_self _).trans ((abs_add_le _ _).trans ?_)
      rw [abs_mul]; gcongr
    have h3 := h n x
    set y := α + β * ∑ a, F n a x ^ 2
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by linarith)]
    nlinarith

/-- A real number version of "let `t → 0`" in `ℝ≥0∞`. -/
lemma le_of_small {a b c : ℝ≥0∞} (hc : c ≠ ∞) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t : ℝ, 0 < t → t ≤ t₀ → a ≤ b + ENNReal.ofReal t * c) : a ≤ b := by
  have htend : Tendsto (fun n : ℕ => b + ENNReal.ofReal (t₀ * (1 / ((n : ℝ) + 1))) * c) atTop (𝓝 (b + 0 * c)) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (t₀ * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t₀
      rw [mul_zero] at this
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp this
      rw [ENNReal.ofReal_zero] at h2
      exact h2
    exact tendsto_const_nhds.add (ENNReal.Tendsto.mul_const h1 (Or.inr hc))
  rw [zero_mul, add_zero] at htend
  refine ge_of_tendsto' htend fun n => h _ (by positivity) ?_
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact mul_le_of_le_one_right ht₀.le h1

section thm

variable {Γ : GC d q s} {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) (h : Γ.IsMinimizer ħ w)
include hħ hw h

/-- **The exact energy of multipliers**, for real functions. -/
theorem GC.IsMinimizer.energy_multR {F : ∀ n, A → (Fin n → X d) → ℝ} (hF : UnifMult F)
    (ht : (Γ.multR hF).tot = 1) (hd : (Γ.multR hF).dens = Γ.dens) :
    (Γ.multR hF).energy ħ w = Γ.energy ħ w + ENNReal.ofReal (ħ ^ 2) * Γ.gradCost F := by
  have hk := h.kinetic_ne_top hħ
  obtain ⟨M', hM'⟩ := hF.bdd
  obtain ⟨L', hL'⟩ := hF.lip
  -- non-negative constants
  set M := |M'| with hMdef
  set L := |L'| with hLdef
  have hM : ∀ n a x, |F n a x| ≤ M := fun n a x => (hM' n a x).trans (le_abs_self _)
  have hL : ∀ n a (x : Fin n → X d) (i : Fin n) (v : X d), |F n a (x + Pi.single i v) - F n a x| ≤ L * ‖v‖ :=
    fun n a x i v => (hL' n a x i v).trans (by gcongr; exact le_abs_self _)
  set D : ℝ := Fintype.card A * M ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  set K : ℝ := Fintype.card A * (2 * M) * L with hK
  have hK0 : 0 ≤ K := by have := abs_nonneg M'; have := abs_nonneg L'; positivity
  have hg : ∀ n x, ∑ a, F n a x ^ 2 ≤ D := fun n x => by
    calc _ ≤ ∑ _a : A, M ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM n a x) 2
      _ = _ := by simp [hD]
  have hg0 : ∀ n x, 0 ≤ ∑ a, F n a x ^ 2 := fun n x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set e := ENNReal.ofReal (ħ ^ 2) with he
  set E := Γ.energy ħ w with hE
  set E' := (Γ.multR hF).energy ħ w with hE'
  set R := Γ.gradCost F with hR
  set c : ℝ≥0∞ := e * (ENNReal.ofReal (K ^ 2) * ((Fintype.card Unit * d : ℕ) * Γ.dens Set.univ)) with hc
  have hcfin : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by simp) h.dens_fin))
  have hEfin : E ≠ ∞ := h.energy_fin
  -- the cost of the gradients of the square roots
  have hgrad : ∀ {G : ∀ n, Unit → (Fin n → X d) → ℝ} {t : ℝ}, 0 ≤ t →
      (∀ n (a : Unit) (x : Fin n → X d) (i : Fin n) (v : X d), |G n a (x + Pi.single i v) - G n a x| ≤ t * K * ‖v‖) →
      e * Γ.gradCost G ≤ ENNReal.ofReal t * (ENNReal.ofReal t * c) := by
    intro G t ht0 hG
    have h1 := Γ.gradCost_le (F := G) (mul_nonneg ht0 hK0) hG
    refine (mul_le_mul_right h1 e).trans (le_of_eq ?_)
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), sq t, ENNReal.ofReal_mul ht0, hc]
    ring
  set t₀ : ℝ := 1 / (2 * (D + 1)) with ht₀
  have ht₀0 : 0 < t₀ := by positivity
  have ht₀D : t₀ * D ≤ 1 / 2 := by
    rw [ht₀]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ht₀1 : t₀ ≤ 1 / 2 := by
    rw [ht₀, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine le_antisymm ?_ ?_
  · -- the upper bound
    refine le_of_small hcfin ht₀0 fun t ht0 htt => ?_
    have hpos : ∀ n (x : Fin n → X d), 1 / 2 ≤ (1 + t) + -t * ∑ a, F n a x ^ 2 := fun n x => by
      have := mul_le_mul htt (hg n x) (hg0 n x) ht₀0.le
      linarith
    obtain ⟨hG, hGl⟩ := hF.sqrt hM hL hpos
    have hsq : ∀ n (x : Fin n → X d), √((1 + t) + -t * ∑ a, F n a x ^ 2) ^ 2 + t * ∑ a, F n a x ^ 2 = 1 + t := fun n x => by
      rw [Real.sq_sqrt (by linarith [hpos n x])]; ring
    have h1 := Γ.polar2 hF hG hk (ħ := ħ) hw ht0.le hsq
    have htrial : E ≤ (Γ.multR hG).energy ħ w := by
      refine h.min _ ?_ ?_
      · -- the trace
        have h2 : (Γ.multR hG).tot + ENNReal.ofReal t * (Γ.multR hF).tot = ENNReal.ofReal (1 + t) * Γ.tot := by
          unfold GC.tot
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
          refine tsum_congr fun n => ?_
          rw [Comp.trace_eq_ex, Comp.trace_eq_ex, Comp.trace_eq_ex]
          exact Γ.ex_polar2 hF hG ht0.le hsq n measurable_one
        rw [ht, h.tot_eq, mul_one, mul_one, ENNReal.ofReal_add one_pos.le ht0.le, ENNReal.ofReal_one] at h2
        exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h2
      · refine Measure.ext fun S hS => ?_
        have h2 : (Γ.multR hG).dens S + ENNReal.ofReal t * (Γ.multR hF).dens S = ENNReal.ofReal (1 + t) * Γ.dens S := by
          have e1 : ∀ Γ' : GC d q s, Γ'.dens S = ∑' n, (Γ' n).ex (oneSum (S.indicator 1) Finset.univ) := by
            intro Γ'
            have h3 := Γ'.lintegral_dens (S.indicator 1)
            rw [lintegral_indicator_one hS] at h3
            rw [h3]
            exact tsum_congr fun n => (Γ' n).lintegral_dens (measurable_one.indicator hS)
          rw [e1, e1, e1, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
          exact tsum_congr fun n => Γ.ex_polar2 hF hG ht0.le hsq n
            (measurable_oneSum (measurable_one.indicator hS) _)
        rw [hd, ENNReal.ofReal_add one_pos.le ht0.le, ENNReal.ofReal_one, add_mul, one_mul] at h2
        have hfin : ENNReal.ofReal t * Γ.dens S ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ne_top_of_le_ne_top h.dens_fin (measure_mono (Set.subset_univ _)))
        exact (ENNReal.add_left_inj hfin).1 h2
    have h3 := hgrad (G := fun n _ x => √((1 + t) + -t * ∑ a, F n a x ^ 2)) ht0.le (by
      intro n a x i v
      have := hGl n a x i v
      rwa [abs_neg, abs_of_pos ht0] at this)
    have h4 : E + ENNReal.ofReal t * E' ≤ E + ENNReal.ofReal t * (E + e * R + ENNReal.ofReal t * c) := by
      calc _ ≤ (Γ.multR hG).energy ħ w + ENNReal.ofReal t * E' := by gcongr
        _ = _ := h1
        _ ≤ ENNReal.ofReal (1 + t) * E + ENNReal.ofReal t * (ENNReal.ofReal t * c) + ENNReal.ofReal t * (e * R) := by
          gcongr
        _ = _ := by rw [ENNReal.ofReal_add one_pos.le ht0.le, ENNReal.ofReal_one]; ring
    have h5 := (ENNReal.add_le_add_iff_left hEfin).1 h4
    exact (ENNReal.mul_le_mul_iff_right (by simpa using ht0) ENNReal.ofReal_ne_top).1 h5
  · -- the lower bound
    refine le_of_small hcfin ht₀0 fun t ht0 htt => ?_
    have ht1 : t ≤ 1 := by linarith
    have hpos : ∀ n (x : Fin n → X d), 1 / 2 ≤ (1 - t) + t * ∑ a, F n a x ^ 2 := fun n x => by
      have := mul_nonneg ht0.le (hg0 n x)
      linarith
    obtain ⟨hG, hGl⟩ := hF.sqrt hM hL hpos
    have hsq : ∀ n (x : Fin n → X d), (1 - t) + t * ∑ a, F n a x ^ 2 = √((1 - t) + t * ∑ a, F n a x ^ 2) ^ 2 := fun n x => by
      rw [Real.sq_sqrt (by linarith [hpos n x])]
    have h1 := Γ.polar1 hF hG hk (ħ := ħ) hw ht0.le ht1 hsq
    have hsum : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
      rw [← ENNReal.ofReal_add ht0.le (by linarith)]; simp
    have htrial : E ≤ (Γ.multR hG).energy ħ w := by
      refine h.min _ ?_ ?_
      · have h2 : ENNReal.ofReal t * (Γ.multR hF).tot + ENNReal.ofReal (1 - t) * Γ.tot = (Γ.multR hG).tot := by
          unfold GC.tot
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
          refine tsum_congr fun n => ?_
          rw [Comp.trace_eq_ex, Comp.trace_eq_ex, Comp.trace_eq_ex]
          exact Γ.ex_polar1 hF hG ht0.le ht1 hsq n measurable_one
        rw [← h2, ht, h.tot_eq, mul_one, mul_one, hsum]
      · refine Measure.ext fun S hS => ?_
        have h2 : ENNReal.ofReal t * (Γ.multR hF).dens S + ENNReal.ofReal (1 - t) * Γ.dens S = (Γ.multR hG).dens S := by
          have e1 : ∀ Γ' : GC d q s, Γ'.dens S = ∑' n, (Γ' n).ex (oneSum (S.indicator 1) Finset.univ) := by
            intro Γ'
            have h3 := Γ'.lintegral_dens (S.indicator 1)
            rw [lintegral_indicator_one hS] at h3
            rw [h3]
            exact tsum_congr fun n => (Γ' n).lintegral_dens (measurable_one.indicator hS)
          rw [e1, e1, e1, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
          exact tsum_congr fun n => Γ.ex_polar1 hF hG ht0.le ht1 hsq n
            (measurable_oneSum (measurable_one.indicator hS) _)
        rw [← h2, hd, ← add_mul, hsum, one_mul]
    have h3 := hgrad (G := fun n _ x => √((1 - t) + t * ∑ a, F n a x ^ 2)) ht0.le (by
      intro n a x i v
      have := hGl n a x i v
      rwa [abs_of_pos ht0] at this)
    have h1E : ENNReal.ofReal (1 - t) * E ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEfin
    have h4 : ENNReal.ofReal (1 - t) * E + ENNReal.ofReal t * (E + e * R)
        ≤ ENNReal.ofReal (1 - t) * E + ENNReal.ofReal t * (E' + ENNReal.ofReal t * c) := by
      calc _ = (ENNReal.ofReal t + ENNReal.ofReal (1 - t)) * E + ENNReal.ofReal t * (e * R) := by ring
        _ = E + ENNReal.ofReal t * (e * R) := by rw [hsum, one_mul]
        _ ≤ (Γ.multR hG).energy ħ w + ENNReal.ofReal t * (e * R) := by gcongr
        _ = _ := h1.symm
        _ ≤ ENNReal.ofReal t * E' + ENNReal.ofReal (1 - t) * E + ENNReal.ofReal t * (ENNReal.ofReal t * c) := by
          gcongr
        _ = _ := by ring
    have h5 := (ENNReal.add_le_add_iff_left h1E).1 h4
    exact (ENNReal.mul_le_mul_iff_right (by simpa using ht0) ENNReal.ofReal_ne_top).1 h5

end thm

end GCOT
