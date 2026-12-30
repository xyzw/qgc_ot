import GCOT.CanLeft
import GCOT.CanBase

/-!
# Product of the two remainders

The two remainders have particle numbers one and N−1. We use their product
before imposing statistics on the distinguished particle.
-/
open MeasureTheory
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

namespace GCOT.CanRepair
open CanSwap
variable {d q N : ℕ} {s : Stat} {w : X d → ℝ≥0∞} {ħ : ℝ}

variable {P : Type} [MeasurableSpace P] (ν : Measure P) [SFinite ν]
  {V : P × (Fin N → Pt d q) → ℂ}

/-- A product on N labels with one marked particle. Its interaction omits all
pairs involving the mark, since it will move to another copy. -/
lemma packet (hN : 2 ≤ N) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (D : Comp d q s (N-1)) (E : Comp d q s 1) (he : E.trace = D.trace) :
    ∃ (i : Fin N) (V : (E.Ω × D.Ω) × (Fin N → Pt d q) → ℂ),
      Measurable V ∧ s.Adm (Finset.univ.erase i) V ∧
      mass (E.μ.prod D.μ) V = D.trace * D.trace ∧
      kin (E.μ.prod D.μ) V = D.trace * (E.kinetic + D.kinetic) ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ →
        expect (E.μ.prod D.μ) V (oneSum φ Finset.univ) =
          D.trace * ((∫⁻ x, φ x ∂D.dens) + ∫⁻ x, φ x ∂E.dens)) ∧
      expect (E.μ.prod D.μ) V (pairSum w (Finset.univ.erase i)) = D.trace * (2 * D.cost w) := by
  let e : Fin 1 ⊕ Fin (N-1) ≃ Fin N := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega)
  let i := e (Sum.inl 0)
  let ν := E.μ.prod D.μ
  let F := tens E.ψ D.ψ
  let ρ : (E.Ω × D.Ω) × (Fin N → Pt d q) → (E.Ω × D.Ω) × (Fin 1 ⊕ Fin (N-1) → Pt d q) :=
    fun z => (z.1,z.2 ∘ e)
  have hρ : MeasurePreserving ρ (ν.prod (confMeas d q (Fin N)))
      (ν.prod (confMeas d q (Fin 1 ⊕ Fin (N-1)))) :=
    (MeasurePreserving.id ν).prod (measurePreserving_relabel e)
  have hF : Measurable F := measurable_tens E.meas D.meas
  have hm : ∀ j, j ∈ (leftS 1 (N-1))ᶜ ↔ e j ∈ Finset.univ.erase i := by
    rintro (j | j)
    · have : j = 0 := Subsingleton.elim _ _
      simp [i, this]
    · simp [i]
  have hobs (A : (Fin N → Pt d q) → ℝ≥0∞)
      (B : (Fin 1 ⊕ Fin (N-1) → Pt d q) → ℝ≥0∞) (hB : Measurable B)
      (h : ∀ z, B (z ∘ e) = A z) :
      expect ν (F ∘ ρ) A = expect ν F B := by
    have ht : Measurable fun z => B z.2 * ‖F z‖ₑ^2 :=
      (hB.comp measurable_snd).mul (hF.eNorm.pow_const 2)
    exact (lintegral_congr fun z => congrArg (· * ‖F (ρ z)‖ₑ^2) (h z.2).symm).trans
      (hρ.lintegral_comp ht)
  refine ⟨i,F ∘ ρ,hF.comp hρ.measurable,?_,?_,?_,?_,?_⟩
  · cases s with
    | boson => trivial
    | fermion =>
      intro π hπ p z
      have ha : Stat.fermion.Adm (leftS 1 (N-1))ᶜ (tens E.ψ D.ψ) := by
        simpa using adm_mul_tens E D (Or.inr (Finset.Subset.refl (leftS 1 (N-1))ᶜ))
          (G := fun _ => 1) (by intros; rfl)
      have hp : ∀ j, j ∉ (leftS 1 (N-1))ᶜ → e.symm.permCongr π j = j := by
        intro j hj
        have hh := hπ (e j) (mt (hm j).2 hj)
        simp [Equiv.permCongr_apply, hh]
      have hk := ha _ hp p (z ∘ e)
      have eq : (z ∘ e) ∘ e.symm.permCongr π = (z ∘ π) ∘ e := by
        ext1 j; simp [Equiv.permCongr_apply]
      rw [eq, Equiv.Perm.sign_permCongr] at hk
      exact hk
  · rw [mass_eq_expect, hobs 1 1 measurable_one (fun _ => rfl), ← mass_eq_expect,
      show mass ν F = _ from mass_tens E D, he]
  · have hh : kin ν (F ∘ ρ) = kin ν F := by
      symm
      refine Finset.sum_equiv e (by simp) fun j _ => ?_
      exact (kinOne_comp ν ν hρ j (e j) (fun v p z => by
        simp only [ρ, moveOne_comp]) hF).symm
    rw [hh, show kin ν F = _ from kin_tens E.μ D.μ E.meas D.meas]
    change E.kinetic * D.trace + E.trace * D.kinetic = _
    rw [he]; ring
  · intro φ hφ
    rw [hobs (oneSum φ Finset.univ) (oneSum φ Finset.univ) (measurable_oneSum hφ _)
      (fun z => Equiv.sum_comp e fun j => φ (z j).1),
      show expect ν F _ = _ from expect_tens_oneSum E D hφ, he]
    ring
  · have eq : ∀ z : Fin N → Pt d q, pairSum w (leftS 1 (N-1))ᶜ (z ∘ e) =
        pairSum w (Finset.univ.erase i) z := by
      intro z
      refine Finset.sum_equiv e hm fun j _ => ?_
      refine Finset.sum_equiv e (fun k => ?_) fun k _ => rfl
      simp only [Finset.mem_erase, ne_eq, EmbeddingLike.apply_eq_iff_eq, ← hm]
    rw [hobs _ _ (measurable_pairSum hw _) eq]
    have ee : (pairSum (q := q) w (leftS 1 (N-1))ᶜ) =
        fun z => pairSum w Finset.univ (z ∘ Sum.inr) := funext (pairSum_leftS_compl w)
    rw [ee, show expect ν F _ = _ from expect_tens_right E D (measurable_pairSum hw _),
      ← D.two_mul_cost hw hwe, he]

lemma average (C' : Comp d q s N) (hV : Measurable V) {F : (Fin N ⊕ Fin N → Pt d q) → ℝ≥0∞} (hF : Measurable F) :
    expect (ν.prod C'.μ) (tens V C'.ψ) F
      = expect ν V fun x => ∫⁻ y, F (Sum.elim x y) ∂C'.law := by
  have hE : Measurable fun p : (Fin N → Pt d q) × (Fin N → Pt d q) => F (Sum.elim p.1 p.2) := by
    refine hF.comp (Measurable.of_eval fun i => ?_)
    cases i
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  have hA : Measurable fun a => ‖V a‖ₑ ^ 2 := hV.eNorm.pow_const 2
  have hB : Measurable fun a => ‖C'.ψ a‖ₑ ^ 2 := C'.measurable_sq
  have hH : Measurable fun p : (P × (Fin N → Pt d q)) × (C'.Ω × (Fin N → Pt d q)) =>
      F (Sum.elim p.1.2 p.2.2) * ‖C'.ψ p.2‖ₑ ^ 2 * ‖V p.1‖ₑ ^ 2 :=
    ((hE.comp (g := fun p : (Fin N → Pt d q) × (Fin N → Pt d q) => F (Sum.elim p.1 p.2))
      (f := fun p : (P × (Fin N → Pt d q)) × (C'.Ω × (Fin N → Pt d q)) => (p.1.2, p.2.2))
      (by fun_prop)).mul (hB.comp measurable_snd)).mul (hA.comp measurable_fst)
  have h1 := lintegral_unmix ν C'.μ hH
  have h2 : expect (ν.prod C'.μ) (tens V C'.ψ) F
      = ∫⁻ z, F (Sum.elim (unmix z).1.2 (unmix z).2.2) * ‖C'.ψ (unmix z).2‖ₑ ^ 2
        * ‖V (unmix z).1‖ₑ ^ 2 ∂((ν.prod C'.μ).prod (confMeas d q (Fin N ⊕ Fin N))) := by
    unfold expect
    refine lintegral_congr fun z => ?_
    have e1 : Sum.elim (unmix z).1.2 (unmix z).2.2 = z.2 := by
      ext1 i; cases i <;> rfl
    rw [e1]
    unfold tens
    rw [eNorm_mul, mul_pow, mul_comm (‖V _‖ₑ ^ 2), mul_assoc]; rfl
  rw [h2]
  refine h1.trans ?_
  unfold expect
  refine lintegral_congr fun a => ?_
  have hEa : Measurable fun y => F (Sum.elim a.2 y) := hE.comp measurable_prodMk_left
  have hb : Measurable fun b : C'.Ω × (Fin N → Pt d q) =>
      F (Sum.elim a.2 b.2) * ‖C'.ψ b‖ₑ ^ 2 := (hEa.comp measurable_snd).mul hB
  show ∫⁻ b, F (Sum.elim a.2 b.2) * ‖C'.ψ b‖ₑ ^ 2 * ‖V a‖ₑ ^ 2 ∂(C'.μ.prod _)
    = (∫⁻ y, F (Sum.elim a.2 y) ∂C'.law) * ‖V a‖ₑ ^ 2
  rw [lintegral_mul_const _ hb, C'.lintegral_law hEa]; rfl

end GCOT.CanRepair

