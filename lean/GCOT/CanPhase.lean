import GCOT.CanBranch
import GCOT.CanPacket

/-! # Conservation of observables and kinetic estimate in the last exchange -/
open MeasureTheory
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

namespace GCOT.CanRepair
open CanSwap
variable {d q N : ℕ} {s : Stat} {w : X d → ℝ≥0∞} {ħ : ℝ}

variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
  {u : Fin N → (Fin N ⊕ Fin N → X d) → ℝ} {t M : ℝ} {L : ℝ≥0}

variable (C : Comp d q s N) {V : P × (Fin N → Pt d q) → ℂ} {K : ℝ≥0∞}

lemma selected (hV : Measurable V) (hL : ∀ i, LipschitzWith L (u i))
    (ht : 0 ≤ t) (hn : ∀ j x, ∫⁻ y, ENNReal.ofReal (u j (joinP (x,y)) ^ 2) ∂C.plaw = 1)
    (j : Fin N) {H : (Fin N → Pt d q) → ℝ≥0∞} (hH : Measurable H) :
    expect (μ.prod C.μ) (canBranch (tens V C.ψ) u t (some j)) (fun z => H (z ∘ Sum.inl)) =
      ENNReal.ofReal t * expect μ V H := by
  have h1 : Measurable fun z : Fin N ⊕ Fin N → Pt d q =>
      ENNReal.ofReal (u j (pos z)^2) * H (z ∘ Sum.inl) :=
    (((hL j).continuous.measurable.comp measurable_pos).pow_const 2).ennreal_ofReal.mul
      (hH.comp (by fun_prop))
  rw [expect_canBranch_some _ ht, average μ C hV h1]
  congr 2
  ext1 x
  have hm : Measurable fun y => ENNReal.ofReal (u j (joinP (pos x,y))^2) :=
    (((hL j).continuous.measurable.comp (measurable_joinP.comp measurable_prodMk_left)).pow_const 2).ennreal_ofReal
  have e : ∀ y : Fin N → Pt d q, pos (Sum.elim x y) = joinP (pos x,pos y) := by
    intro y; ext1 k; cases k <;> rfl
  simp_rw [Sum.elim_comp_inl, e]
  rw [lintegral_mul_const _ (f := fun y => ENNReal.ofReal (u j (joinP (pos x,pos y))^2))
        (hm.comp measurable_pos), ← lintegral_map hm measurable_pos]
  exact (congrArg (· * H x) (hn j (pos x))).trans (one_mul _)

lemma all_right (hV : Measurable V) (hL : ∀ i, LipschitzWith L (u i))
    (hM : ∀ i x, |u i x| ≤ M) (ht : 0 ≤ t) (htM : t * (N * M ^ 2) ≤ 1 / 2)
    {H : (Fin N → Pt d q) → ℝ≥0∞} (hH : Measurable H) :
    expect (μ.prod C.μ) (canBranch (tens V C.ψ) u t none) (fun z => H (z ∘ Sum.inr)) +
      (∑ j, expect (μ.prod C.μ) (canBranch (tens V C.ψ) u t (some j)) (fun z => H (z ∘ Sum.inr))) =
      mass μ V * C.ex H := by
  have hm : Measurable fun z : Fin N ⊕ Fin N → Pt d q => H (z ∘ Sum.inr) := hH.comp (by fun_prop)
  rw [← Fintype.sum_option (f := fun o => expect (μ.prod C.μ)
      (canBranch (tens V C.ψ) u t o) (fun z => H (z ∘ Sum.inr))),
    sum_canBranch _ (measurable_tens hV C.meas) hL hM ht htM hm, average μ C hV hm]
  simp only [Sum.elim_comp_inr, C.lintegral_law hH]
  unfold expect
  rw [lintegral_const_mul _ (hV.eNorm.pow_const 2), mul_comm]
  rfl

lemma norm_rest (hc : C.trace = 1) (hL : ∀ i, LipschitzWith L (u i))
    (hM : ∀ i x, |u i x| ≤ M) (ht : 0 ≤ t) (htM : t * (N * M ^ 2) ≤ 1 / 2)
    (hn : ∀ j x, ∫⁻ y, ENNReal.ofReal (u j (joinP (x,y)) ^ 2) ∂C.plaw = 1)
    (x : Fin N → X d) :
    (∫⁻ y, ENNReal.ofReal (smallG u t none (joinP (x,y))^2) ∂C.plaw) +
       ENNReal.ofReal t * N = 1 := by
  have hL' (o : Option (Fin N)) : Measurable fun y =>
      ENNReal.ofReal (smallG u t o (joinP (x,y))^2) :=
    (((measurable_smallG (fun i => (hL i).continuous) o).comp
      (measurable_joinP.comp measurable_prodMk_left)).pow_const 2).ennreal_ofReal
  have hi : (∑ o, ∫⁻ y, ENNReal.ofReal (smallG u t o (joinP (x,y))^2) ∂C.plaw) = 1 := by
    rw [← lintegral_finsetSum _ (fun o _ => hL' o)]
    have htm : t * (Fintype.card (Fin N) * M ^ 2) ≤ 1/2 := by simpa using htM
    simp_rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, sum_smallG_sq hM ht htm]
    simp [C.plaw_univ, hc]
  have he (j : Fin N) : (∫⁻ y, ENNReal.ofReal (smallG u t (some j) (joinP (x,y)) ^ 2) ∂C.plaw) =
      ENNReal.ofReal t := by
    simp only [smallG, mul_pow, Real.sq_sqrt ht, ENNReal.ofReal_mul ht]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hn, mul_one]
  rw [Fintype.sum_option] at hi
  simpa only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm (N : ℝ≥0∞)] using hi

noncomputable def error (d N : ℕ) (M : ℝ) (L : ℝ≥0) (m k : ℝ≥0∞) : ℝ≥0∞ :=
  ((Fintype.card (Fin N ⊕ Fin N) * d : ℕ) : ℝ≥0∞) *
    ENNReal.ofReal ((2 * (N:ℝ) * M * L)^2) * m +
    ENNReal.ofReal ((2 * (N:ℝ) * M * (2*M))^2) * k

lemma energy_bound (hV : Measurable V) (hfin : mass μ V ≠ ∞) (hk : kin μ V ≠ ∞)
    (hc : C.trace = 1) (hL : ∀ i, LipschitzWith L (u i)) (hM : ∀ i x, |u i x| ≤ M)
    (hM0 : 0 ≤ M) (ht : 0 ≤ t) (htM : t * (N * M ^ 2) ≤ 1 / 2)
    (hn : ∀ j x, ∫⁻ y, ENNReal.ofReal (u j (joinP (x,y)) ^ 2) ∂C.plaw = 1)
    (hg : ∀ j, ∀ᵐ x : Fin N → X d, (∫⁻ y, gradSqP (u j) (joinP (x,y)) ∂C.plaw) ≤ K) :
    (∑ l ∈ (leftS N N)ᶜ, kinOne (μ.prod C.μ) l (canBranch (tens V C.ψ) u t none)) +
      (∑ j, kin (μ.prod C.μ) (canBranch (tens V C.ψ) u t (some j))) ≤
      mass μ V * C.kinetic + ENNReal.ofReal t * N * (kin μ V + mass μ V * K) +
        ENNReal.ofReal t ^ 2 * error d N M L (mass μ V) (kin μ V) := by
  let ν := μ.prod C.μ
  let f := tens V C.ψ
  let T := ENNReal.ofReal t
  let c := 1 - T * N
  let A := ENNReal.ofReal ((2 * (N:ℝ) * M * (2*M))^2)
  have htM' : t * (Fintype.card (Fin N) * M ^ 2) ≤ 1/2 := by simpa using htM
  have hmass : mass ν f = mass μ V := by
    rw [mass_eq_expect, average μ C hV (F := 1) measurable_one]
    simp [expect, mass, ← C.trace_eq_law, hc]
  have hkn : kin ν f = kin μ V + mass μ V * C.kinetic := by
    rw [show kin ν f = _ from kin_tens μ C.μ hV C.meas]
    change kin μ V * C.trace + _ = _
    rw [hc, mul_one]; rfl
  have hgr (j) : expect ν f (fun z => gradSqP (u j) (pos z)) ≤ mass μ V * K := by
    have mg := measurable_gradSqP (hL j).continuous
    rw [show expect ν f _ = _ from average μ C hV (F := fun z => gradSqP (u j) (pos z))
      (mg.comp measurable_pos)]
    unfold expect mass
    rw [← lintegral_mul_const _ (hV.eNorm.pow_const 2)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_pos (q := q) μ (hg j)] with x hx
    rw [mul_comm _ K]
    refine mul_le_mul_left (le_trans (le_of_eq ?_) hx) _
    have e : ∀ y : Fin N → Pt d q, pos (Sum.elim x.2 y) = joinP (pos x.2,pos y) := by
      intro y; ext1 k; cases k <;> rfl
    simp_rw [e]
    exact (lintegral_map (mg.comp (measurable_joinP.comp measurable_prodMk_left)) measurable_pos).symm
  have hnorm := norm_rest C hc hL hM ht htM hn
  have hc' : c + T*N = 1 := by
    apply tsub_add_cancel_of_le
    exact le_add_self.trans_eq (hnorm 0)
  have hct : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hl := kin_left μ C hV hc (measurable_smallG (t := t) (fun i => (hL i).continuous) none)
    hct (fun x => (ENNReal.add_left_inj (by finiteness : T * N ≠ ∞)).mp ((hnorm x).trans hc'.symm))
    (K := T^2 * A) (fun x y => by
      have hxy := smallG_none_sub_le hM hM0 ht htM' (x := y) (y := x) (δ := 2*M)
        fun a => (abs_sub _ _).trans (by linarith [hM a x, hM a y])
      rw [Fintype.card_fin] at hxy
      exact (ENNReal.ofReal_le_ofReal hxy).trans_eq (by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ht]))
  have hh := sum_kin_smallG_le ν hL hM hM0 ht htM' (measurable_tens hV C.meas)
    (show mass ν f ≠ ∞ by rwa [hmass])
  rw [Fintype.sum_option, hkn, hmass, Fintype.card_fin] at hh
  let g := canBranch f u t
  let D := ∑ i, kinOne ν (Sum.inl i) (g none)
  let B := ∑ l ∈ (leftS N N)ᶜ, kinOne ν l (g none)
  let S := ∑ j, kin ν (g (some j))
  have e0 : kin ν (g none) = D + B := by
    unfold kin B D
    rw [Fintype.sum_sum_type, sum_leftS_compl]
  have ee : D + (B + S) ≤ kin μ V + mass μ V * C.kinetic +
      T * (N * (mass μ V * K)) +
      T ^ 2 * (((Fintype.card (Fin N ⊕ Fin N) * d : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((2 * (N:ℝ) * M * L)^2) * mass μ V) := by
    rw [← add_assoc, ← e0]
    refine hh.trans (add_le_add (add_le_add le_rfl (mul_le_mul_right ?_ _)) (le_of_eq ?_))
    · simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hgr j)
    · rw [ENNReal.ofReal_pow ht]
  apply (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top hct hk)).mp
  have hl' : c * kin μ V ≤ D + T ^ 2 * A * kin μ V := hl
  refine (add_le_add hl' le_rfl).trans ?_
  rw [add_right_comm D]
  refine (add_le_add ee le_rfl).trans (le_of_eq ?_)
  have he : kin μ V = c * kin μ V + T*N * kin μ V := by rw [← add_mul, hc', one_mul]
  conv_lhs => lhs; lhs; lhs; lhs; rw [he]
  dsimp [error, A, T]
  ring

end GCOT.CanRepair

