import GCOT.ExcPieces
import GCOT.DiagBound

/-!
# Removal and insertion of a particle: the removal

From a component `C` we remove the particle `i` at the rate `t a(xᵢ)²`. This gives a family of components whose total mass
is the same, and the change of density, interaction and kinetic energy is computed in `Comp.removal`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q n : ℕ} {s : Stat}

lemma kinOne_const_mul {ι : Type} [Fintype ι] [DecidableEq ι] {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    (i : ι) (c : ℂ) (f : P × (ι → Pt d q) → ℂ) : kinOne μ i (fun z => c * f z) = ‖c‖ₑ ^ 2 * kinOne μ i f := by
  unfold kinOne
  simp_rw [Flow.energy_const_mul, Finset.mul_sum]

lemma enorm_ofSqrt {t : ℝ} (ht : 0 ≤ t) : ‖((√t : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal t := by
  rw [Flow.enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht]

/-- The particles which remain after the removal. -/
def remS (n : ℕ) : Option (Fin n) → Finset (Fin n)
  | none => Finset.univ
  | some i => Finset.univ.erase i

lemma oneSum_rem (φ : X d → ℝ≥0∞) (i : Fin n) (z : Fin n → Pt d q) :
    oneSum φ Finset.univ z = oneSum φ (Finset.univ.erase i) z + φ (z i).1 := by
  unfold oneSum
  rw [add_comm]
  exact (Finset.add_sum_erase _ (fun i => φ (z i).1) (Finset.mem_univ i)).symm

lemma pairSum_rem {w : X d → ℝ≥0∞} (hwe : ∀ x, w (-x) = w x) (i : Fin n) (z : Fin n → Pt d q) :
    pairSum w Finset.univ z = pairSum w (Finset.univ.erase i) z + 2 * selfP w i (pos z) := by
  have h := pairSum_insert hwe (Finset.notMem_erase i Finset.univ) z
  rw [Finset.insert_erase (Finset.mem_univ i)] at h
  exact h

/-- **Removing a particle** at the rate `t a(xᵢ)²`. -/
theorem Comp.removal (C : Comp d q s n) {a : X d → ℝ} {L : ℝ≥0} {M : ℝ} (hL : LipschitzWith L a) (hM : ∀ x, |a x| ≤ M)
    (hM0 : 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) (htM : t * (n * M ^ 2) ≤ 1 / 2) {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) :
    ∃ D : (o : Option (Fin n)) → Comp d q s (remS n o).card,
      (∑ o, (D o).trace = C.trace) ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → ∑ o, ∫⁻ x, φ x ∂(D o).dens
        + ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal (a x ^ 2) * φ x ∂C.dens = ∫⁻ x, φ x ∂C.dens) ∧
      (2 * ∑ o, (D o).cost w
        + 2 * (ENNReal.ofReal t * ∑ i, C.ex fun z => ENNReal.ofReal (a (z i).1 ^ 2) * selfP w i (pos z)) = 2 * C.cost w) ∧
      (∑ o, (D o).kinetic + ENNReal.ofReal t * ∑ i, kinOne C.μ i (fun z => (a (z.2 i).1 : ℂ) * C.ψ z)
        ≤ C.kinetic + ENNReal.ofReal t * ∫⁻ x, gradSq a x ∂C.dens
          + ENNReal.ofReal t * (ENNReal.ofReal t * ((n * d : ℕ) * ENNReal.ofReal ((2 * n * M * L) ^ 2) * C.trace))) := by
  set u : Fin n → (Fin n → X d) → ℝ := fun i x => a (x i) with hu
  have huL : ∀ i, LipschitzWith L (u i) := fun i => by
    have h := hL.comp (LipschitzWith.eval (α := fun _ : Fin n => X d) i)
    rw [mul_one] at h
    exact h
  have huM : ∀ i x, |u i x| ≤ M := fun i x => hM _
  have hn : (Fintype.card (Fin n) : ℝ) = n := by simp
  have htM' : t * (Fintype.card (Fin n) * M ^ 2) ≤ 1 / 2 := by rw [hn]; exact htM
  set g : Option (Fin n) → C.Ω × (Fin n → Pt d q) → ℂ := fun o z => (smallG u t o (pos z.2) : ℂ) * C.ψ z with hg
  have hgG : ∀ o, Measurable fun z : Fin n → Pt d q => smallG u t o (pos z) := fun o =>
    (measurable_smallG (fun i => (huL i).continuous) o).comp measurable_pos
  have hgm : ∀ o, Measurable (g o) := fun o =>
    (Complex.measurable_ofReal.comp ((hgG o).comp measurable_snd)).mul C.meas
  set T := ENNReal.ofReal t with hT
  -- the expectations
  have hone : ∀ z : Fin n → Pt d q, ENNReal.ofReal (smallG u t none (pos z) ^ 2)
      + ∑ i, T * ENNReal.ofReal (a (z i).1 ^ 2) = 1 := by
    intro z
    have h1 := sum_smallG_sq huM ht htM' (pos z)
    rw [Fintype.sum_option] at h1
    rw [← ENNReal.ofReal_one, ← h1, ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smallG]
    rw [mul_pow, Real.sq_sqrt ht, ENNReal.ofReal_mul ht]; rfl
  have ham : ∀ i, Measurable fun z : Fin n → Pt d q => ENNReal.ofReal (a (z i).1 ^ 2) := fun i =>
    ((hL.continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply i))).pow_const 2).ennreal_ofReal
  have hexp : ∀ (H : (Fin n → Pt d q) → ℝ≥0∞) (O E : Fin n → (Fin n → Pt d q) → ℝ≥0∞), Measurable H →
      (∀ i, Measurable (O i)) → (∀ i, Measurable (E i)) → (∀ i z, H z = O i z + E i z) →
      (expect C.μ (g none) H + ∑ i, expect C.μ (g (some i)) (O i))
        + T * ∑ i, C.ex (fun z => ENNReal.ofReal (a (z i).1 ^ 2) * E i z) = C.ex H := by
    intro H O E hH hO hE hHO
    have e0 : expect C.μ (g none) H = C.ex (fun z => ENNReal.ofReal (smallG u t none (pos z) ^ 2) * H z) :=
      expect_mul_left C.μ C.ψ (fun z => smallG u t none (pos z)) H
    have e1 : ∀ i, expect C.μ (g (some i)) (O i) = C.ex (fun z => T * ENNReal.ofReal (a (z i).1 ^ 2) * O i z) := by
      intro i
      refine (expect_mul_left C.μ C.ψ (fun z => smallG u t (some i) (pos z)) (O i)).trans ?_
      congr 1; ext1 z
      simp only [smallG]
      rw [mul_pow, Real.sq_sqrt ht, ENNReal.ofReal_mul ht]; rfl
    have e2 : T * ∑ i, C.ex (fun z => ENNReal.ofReal (a (z i).1 ^ 2) * E i z)
        = ∑ i, C.ex (fun z => T * ENNReal.ofReal (a (z i).1 ^ 2) * E i z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [mul_assoc]
      exact (expect_const_mul C.μ ENNReal.ofReal_ne_top _).symm
    rw [e0, e2, add_assoc, ← Finset.sum_add_distrib]
    simp_rw [e1]
    have e3 : ∀ i, C.ex (fun z => T * ENNReal.ofReal (a (z i).1 ^ 2) * O i z)
        + C.ex (fun z => T * ENNReal.ofReal (a (z i).1 ^ 2) * E i z)
        = C.ex (fun z => T * ENNReal.ofReal (a (z i).1 ^ 2) * H z) := by
      intro i
      refine (expect_add C.μ C.meas (((ham i).const_mul T).mul (hO i))).symm.trans ?_
      congr 1; ext1 z
      show T * _ * O i z + T * _ * E i z = _
      rw [hHO i z, mul_add]
    simp_rw [e3]
    have e4 := (expect_sum C.μ C.meas (F := fun i z => T * ENNReal.ofReal (a (z i).1 ^ 2) * H z)
      fun i => ((ham i).const_mul T).mul hH).symm
    have hQ : Measurable fun z : Fin n → Pt d q => ENNReal.ofReal (smallG u t none (pos z) ^ 2) * H z :=
      (((hgG none).pow_const 2).ennreal_ofReal).mul hH
    refine (congrArg (_ + ·) e4).trans ?_
    refine (expect_add C.μ C.meas hQ).symm.trans ?_
    show expect _ _ _ = expect _ _ _
    congr 1; ext1 z
    show ENNReal.ofReal (smallG u t none (pos z) ^ 2) * H z + ∑ i, T * ENNReal.ofReal (a (z i).1 ^ 2) * H z = _
    rw [← Finset.sum_mul, ← add_mul, hone, one_mul]
  have hmass : ∑ o, mass C.μ (g o) = C.trace := by
    have h := hexp 1 (fun _ => 1) (fun _ => 0) measurable_one (fun _ => measurable_one) (fun _ => measurable_zero)
      (fun _ _ => by simp)
    simp_rw [mass_eq_expect]
    rw [Fintype.sum_option, C.trace_eq_ex, ← h]
    have : ∀ i : Fin n, C.ex (fun z => ENNReal.ofReal (a (z i).1 ^ 2) * (0 : (Fin n → Pt d q) → ℝ≥0∞) z) = 0 := fun i => by
      simp [Comp.ex, expect]
    simp_rw [this]; simp
  have hfin : ∀ o, mass C.μ (g o) ≠ ∞ := fun o =>
    ((Finset.single_le_sum (f := fun o => mass C.μ (g o)) (fun _ _ => zero_le) (Finset.mem_univ o)).trans_lt
      (hmass.trans_lt C.trace_ne_top.lt_top)).ne
  have hadm : ∀ o, s.Adm (remS n o) (g o) := by
    intro o
    cases s with
    | boson => trivial
    | fermion =>
      intro π hπ p z
      have h1 : smallG u t o (pos (z ∘ π)) = smallG u t o (pos z) := by
        cases o with
        | none =>
          simp only [smallG]
          congr 2; congr 1
          exact Equiv.sum_comp π fun i => a (z i).1 ^ 2
        | some i =>
          have : π i = i := hπ i (by simp [remS])
          simp only [smallG, hu, pos, Function.comp_apply, this]
      show (smallG u t o (pos (z ∘ π)) : ℂ) * C.ψ (p, z ∘ π) = _ * ((smallG u t o (pos z) : ℂ) * C.ψ (p, z))
      rw [h1, C.symm]
      simp only [Stat.sgn]; ring
  choose D h1 h2 h3 h4 using fun o => exists_comp s C.μ (remS n o) (hgm o) (hfin o) (hadm o)
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · simp_rw [h1]; exact hmass
  · intro φ hφ
    simp_rw [fun o => h2 o φ hφ]
    have h := hexp (oneSum φ Finset.univ) (fun i => oneSum φ (Finset.univ.erase i)) (fun i z => φ (z i).1)
      (measurable_oneSum hφ _) (fun i => measurable_oneSum hφ _)
      (fun i => hφ.comp (measurable_fst.comp (measurable_pi_apply i))) (fun i z => oneSum_rem φ i z)
    rw [Fintype.sum_option, C.lintegral_dens hφ, ← h]
    congr 2
    have hm : Measurable fun x => ENNReal.ofReal (a x ^ 2) * φ x :=
      ((hL.continuous.measurable.pow_const 2).ennreal_ofReal).mul hφ
    rw [C.lintegral_dens hm]
    exact expect_sum C.μ C.meas fun i => (ham i).mul (hφ.comp (measurable_fst.comp (measurable_pi_apply i)))
  · have h := hexp (pairSum w Finset.univ) (fun i => pairSum w (Finset.univ.erase i)) (fun i z => 2 * selfP w i (pos z))
      (measurable_pairSum hw _) (fun i => measurable_pairSum hw _)
      (fun i => ((measurable_selfP hw i).comp measurable_pos).const_mul 2) (fun i z => pairSum_rem hwe i z)
    rw [Finset.mul_sum]
    simp_rw [fun o => h3 o w hw hwe]
    rw [Fintype.sum_option, C.two_mul_cost hw hwe, ← h]
    congr 1
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (expect_const_mul C.μ (by simp) _).symm.trans ?_
    show expect _ _ _ = expect _ _ _
    congr 1; ext1 z
    ring
  · have k1 := sum_kin_smallG_le C.μ huL huM hM0 ht htM' C.meas C.fin
    have k2 : ∀ i, kinOne C.μ i (g (some i)) = T * kinOne C.μ i (fun z => (a (z.2 i).1 : ℂ) * C.ψ z) := by
      intro i
      rw [hT, ← enorm_ofSqrt ht, ← kinOne_const_mul]
      congr 1; ext1 z
      simp only [hg, smallG, hu, pos]; push_cast; ring
    have k3 : ∑ o, (D o).kinetic + T * ∑ i, kinOne C.μ i (fun z => (a (z.2 i).1 : ℂ) * C.ψ z) ≤ ∑ o, kin C.μ (g o) := by
      rw [Fintype.sum_option, Fintype.sum_option, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine add_le_add (h4 none) (Finset.sum_le_sum fun i _ => ?_)
      rw [← k2]
      refine (add_le_add (h4 (some i)) le_rfl).trans (le_of_eq ?_)
      exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
    refine k3.trans (k1.trans (le_of_eq ?_))
    have k4 : ∑ i, expect C.μ C.ψ (fun z => gradSqP (u i) (pos z)) = ∫⁻ x, gradSq a x ∂C.dens := by
      have hm : Measurable (gradSq a) := measurable_gradSq hL.continuous
      rw [C.lintegral_dens hm]
      refine (expect_sum C.μ C.meas fun i => (measurable_gradSqP (huL i).continuous).comp measurable_pos).symm.trans ?_
      show expect _ _ _ = expect _ _ _
      congr 1; ext1 z
      unfold oneSum
      exact Finset.sum_congr rfl fun i _ => gradSqP_one (pos z)
    have k5 : ENNReal.ofReal (t ^ 2) = T * T := by rw [pow_two, ENNReal.ofReal_mul ht]
    rw [k4, k5, hn]
    simp only [Fintype.card_fin, mul_assoc]
    rfl

end GCOT
