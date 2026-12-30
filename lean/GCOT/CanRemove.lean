import GCOT.CanBase
import GCOT.ExcUpper

/-!
# Removing a particle from one copy of a fixed-size system

Collect all the branches of the removal in the same two sectors. The trace of the
smaller component follows from the zeroth and first moments of the particle number.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
set_option maxHeartbeats 1200000

namespace GCOT.CanEx
variable {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {C : Comp d q s N}

noncomputable def loss (C : Comp d q s N) (ħ : ℝ) (w : X d → ℝ≥0∞) (a : X d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, ENNReal.ofReal (a x ^ 2) * (GC.single N C).theta x) +
    ∫⁻ p, ENNReal.ofReal (a p.1 ^ 2) * w (p.1 - p.2) ∂C.pair

noncomputable def wt (a : X d → ℝ) (x : X d) := ENNReal.ofReal (a x ^ 2)

lemma meas_wt {a : X d → ℝ} (ha : BL a) : Measurable (wt a) :=
  (ha.continuous.measurable.pow_const 2).ennreal_ofReal

lemma kin_fin (h : C.IsCanonical ħ w) (hħ : ħ ≠ 0) : C.kinetic ≠ ∞ := by
  have he := (ENNReal.add_ne_top.mp h.finite).1
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hħ)).ne'] at he
  exact he rfl

lemma single_kin (C : Comp d q s N) : (GC.single N C).kinetic = C.kinetic := by
  unfold GC.kinetic
  rw [tsum_eq_single N fun m hm => by simp [GC.single_ne hm], GC.single_same]

lemma single_dens_fin (C : Comp d q s N) : (GC.single N C).dens univ ≠ ∞ := by
  rw [GC.dens_single, Comp.dens_univ]
  exact ENNReal.mul_ne_top (by finiteness) C.trace_ne_top

lemma kin_one_loc (hk : C.kinetic ≠ ∞) {a : X d → ℝ} (ha : BL a) :
    ∑ i, kinOne C.μ i (fun z => (a (z.2 i).1 : ℂ) * C.ψ z) =
      (∫⁻ x, wt a x * (GC.single N C).theta x) + weiz fun x => a x * (GC.single N C).sqrtD x := by
  obtain ⟨⟨L, hL⟩, M, hM⟩ := ha
  have h := (GC.single N C).sum_kinOne_loc (by rwa [single_kin]) (single_dens_fin C) hL hM
  rw [tsum_eq_single N, GC.single_same] at h
  · exact h
  · intro n hn
    rw [GC.single_ne hn]
    refine Finset.sum_eq_zero fun i _ => ?_
    have e : (fun z : (Comp.zero d q s n).Ω × (Fin n → Pt d q) =>
        (a (z.2 i).1 : ℂ) * (Comp.zero d q s n).ψ z) = fun _ => (0 : ℂ) * 0 := by
      ext1 z
      change _ * (0 : ℂ) = _
      simp
    rw [e, kinOne_const_mul]
    simp

lemma pair_loss (C : Comp d q s N) (hw : Measurable w) {a : X d → ℝ} (ha : BL a) :
    ∑ i, C.ex (fun z => wt a (z i).1 * selfP w i (pos z)) =
      ∫⁻ p, wt a p.1 * w (p.1 - p.2) ∂C.pair := by
  have hm : Measurable fun p : X d × X d => wt a p.1 * w (p.1 - p.2) :=
    ((meas_wt ha).comp measurable_fst).mul (hw.comp (measurable_fst.sub measurable_snd))
  rw [← C.lintegral_plaw_pair hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : Measurable fun x : Fin N → X d => wt a (x i) * selfP w i x :=
    ((meas_wt ha).comp (measurable_pi_apply i)).mul (measurable_selfP hw i)
  refine (C.lintegral_plaw h1).symm.trans ?_
  refine lintegral_congr fun x => ?_
  unfold selfP
  rw [Finset.mul_sum]

lemma add_energy (ħ : ℝ) (hw : Measurable w) (A B : Comp d q s N) :
    (A.add B).energy ħ w ≤ A.energy ħ w + B.energy ħ w := by
  unfold Comp.energy
  rw [Comp.cost_add hw, add_add_add_comm (_ * _) (A.cost w) (_ * _), ← mul_add]
  exact add_le_add_left (mul_le_mul_right (Comp.kinetic_add_le _ _) _) _

lemma removal (hN : 1 ≤ N) (h : C.IsCanonical ħ w) (hħ : ħ ≠ 0) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {a : X d → ℝ} {L : ℝ≥0} {M : ℝ} (hL : LipschitzWith L a)
    (hM : ∀ x, |a x| ≤ M) {t : ℝ} (ht : 0 ≤ t) (htM : t * (N * M ^ 2) ≤ 1 / 2) :
    ∃ (A : Comp d q s N) (D : Comp d q s (N-1)),
      A.trace + D.trace = 1 ∧ D.trace = ENNReal.ofReal t * ∫⁻ x, wt a x ∂C.dens ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ →
        (∫⁻ x, φ x ∂A.dens) + (∫⁻ x, φ x ∂D.dens) + ENNReal.ofReal t * ∫⁻ x, wt a x * φ x ∂C.dens =
          ∫⁻ x, φ x ∂C.dens) ∧
      A.energy ħ w + D.energy ħ w + ENNReal.ofReal t *
        (loss C ħ w a + ENNReal.ofReal (ħ ^ 2) * weiz (fun x => a x * (GC.single N C).sqrtD x))
      ≤ C.energy ħ w + ENNReal.ofReal t * (ENNReal.ofReal (ħ ^ 2) * ∫⁻ x, gradSq a x ∂C.dens) +
        ENNReal.ofReal t * (ENNReal.ofReal t *
          (ENNReal.ofReal (ħ ^ 2) * ((N * d : ℕ) * ENNReal.ofReal ((2 * N * M * L) ^ 2) * C.trace))) := by
  have ha : BL a := ⟨⟨L, hL⟩, M, hM⟩
  obtain ⟨P, htP, hdP, hcP, hkP⟩ := C.removal hL hM ((abs_nonneg _).trans (hM 0)) ht htM hw hwe
  have h0 : (remS N none).card = N := by simp [remS]
  have h1 (i : Fin N) : (remS N (some i)).card = N-1 := by
    simp [remS, Finset.card_erase_of_mem]
  let A : Comp d q s N := h0 ▸ P none
  let B : Fin N → Comp d q s (N-1) := fun i => h1 i ▸ P (some i)
  have hp : ∀ f : (n : ℕ) → Comp d q s n → ℝ≥0∞,
      ∑ o, f _ (P o) = f _ A + ∑ i, f _ (B i) := by
    intro f
    have hcast : ∀ {n k} (E : Comp d q s n) (he : n = k), f n E = f k (he ▸ E) := by
      intro n k E he; subst k; rfl
    rw [Fintype.sum_option]
    exact congrArg₂ _ (hcast _ h0) (Finset.sum_congr rfl fun i _ => hcast _ (h1 i))
  obtain ⟨D, htD, hdD, heD⟩ := Comp.exists_sum_same ħ hw Finset.univ B
  rw [hp (fun _ E => E.trace), ← htD, h.trace_eq] at htP
  have hd : ∀ φ : X d → ℝ≥0∞, Measurable φ →
      (∫⁻ x, φ x ∂A.dens) + (∫⁻ x, φ x ∂D.dens) + ENNReal.ofReal t * ∫⁻ x, wt a x * φ x ∂C.dens =
        ∫⁻ x, φ x ∂C.dens := by
    intro φ hφ
    have e := hdP φ hφ
    rw [hp (fun _ E => ∫⁻ x, φ x ∂E.dens)] at e
    rw [hdD, lintegral_finsetSum_measure]; exact e
  refine ⟨A, D, htP, ?_, hd, ?_⟩
  · have e := hd 1 measurable_one
    simp only [Pi.one_apply, lintegral_const, one_mul, mul_one, Comp.dens_univ, h.trace_eq] at e
    have en : (N : ℝ≥0∞) = ((N-1 : ℕ) : ℝ≥0∞) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hN).symm
    have e' : N * A.trace + ((N-1 : ℕ) : ℝ≥0∞) * D.trace + D.trace = N := by
      rw [add_assoc, ← add_one_mul, ← en, ← mul_add, htP, mul_one]
    exact (ENNReal.add_right_inj (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by finiteness) A.trace_ne_top, ENNReal.mul_ne_top (by finiteness) D.trace_ne_top⟩)).mp
        (e'.trans e.symm)
  · have hkr := kin_one_loc (kin_fin h hħ) ha
    rw [hkr] at hkP
    have hpr := pair_loss C hw ha
    unfold wt at hpr
    rw [hpr, ← mul_add] at hcP
    have hc := (ENNReal.mul_right_inj (by simp) (by simp)).mp hcP
    have he : A.energy ħ w + D.energy ħ w ≤ ∑ o, (P o).energy ħ w := by
      rw [hp (fun _ E => E.energy ħ w)]
      exact add_le_add le_rfl heD
    refine (add_le_add he le_rfl).trans ?_
    unfold Comp.energy loss
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold wt at hkP
    exact le_trans (le_of_eq (by ring)) ((add_le_add (mul_le_mul_right hkP (ENNReal.ofReal (ħ ^ 2)))
      hc.le).trans (le_of_eq (by ring)))

end GCOT.CanEx
