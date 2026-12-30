import GCOT.CanInsert

/-! # Decorrelation of the inserted particle and the kinetic energy identity -/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
set_option maxHeartbeats 1200000

namespace GCOT.CanEx
variable {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {C : Comp d q s N}

lemma root_sq (C : Comp d q s N) :
    ∫⁻ x, ‖(GC.single N C).sqrtD x‖ₑ ^ 2 ≠ ∞ := by
  have h := (GC.single N C).obV_sq (single_dens_fin C)
  unfold GC.sqrtD
  rw [(Flow.lintegral_marg_sq (GC.single N C).obM (GC.single N C).measurable_obV h).2]
  exact h

noncomputable def fresh [NeZero q] (C : Comp d q s N) : Comp d q s 1 :=
  oneComp s (GC.single N C).measurable_sqrtD (root_sq C) 0

lemma dens (C : Comp d q s N) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x * ‖(GC.single N C).sqrtD x‖ₑ ^ 2 = ∫⁻ x, φ x ∂C.dens := by
  have he := (GC.single N C).dens_eq (single_dens_fin C)
  rw [GC.dens_single] at he
  rw [he, lintegral_withDensity_eq_lintegral_mul _
      (by have := (GC.single N C).measurable_sqrtD; fun_prop) hφ]
  refine lintegral_congr fun x => ?_
  rw [Flow.enorm_real_sq, mul_comm]; rfl

variable [NeZero q]

lemma exp_fresh (C : Comp d q s N) {H : (I N → X d) → ℝ≥0∞} (hH : Measurable H) :
    expect ((fresh C).μ.prod C.μ) (tens (fresh C).ψ C.ψ) (fun z => H (pos z))
      = ∫⁻ x, ∫⁻ Y, H (atP x Y) ∂C.plaw ∂C.dens := by
  have hm : Measurable fun x => ∫⁻ Y, H (atP x Y) ∂C.plaw :=
    ((hH.comp measurable_atP).comp measurable_swap).lintegral_prod_right'
  rw [← dens C hm]
  exact expect_insert (GC.single N C).measurable_sqrtD (root_sq C) 0 C hH

lemma trace_fresh (C : Comp d q s N) (ht : C.trace = 1) : (fresh C).trace = N := by
  have h := dens C (φ := fun _ => 1) measurable_const
  simp only [one_mul, lintegral_const, Comp.dens_univ, ht, mul_one] at h
  exact (oneComp_trace _ _ _).trans h

variable {v : (I N → X d) → ℝ} {a : X d → ℝ} {k : ℝ≥0∞}

def Normal (C : Comp d q s N) (a : X d → ℝ) (v : (I N → X d) → ℝ) : Prop :=
  ∀ x, ∫⁻ Y, ENNReal.ofReal (v (atP x Y) ^ 2) ∂C.plaw = wt a x

def Grad (C : Comp d q s N) (k : ℝ≥0∞) (v : (I N → X d) → ℝ) : Prop :=
  ∫⁻ x, ∫⁻ Y, gradSqP v (atP x Y) ∂C.plaw ∂C.dens ≤ k

lemma exp_in (hv : BL v) (hn : Normal C a v) (φ : X d → ℝ≥0∞) (hφ : Measurable φ) :
    expect ((fresh C).μ.prod C.μ) (tens (fresh C).ψ C.ψ)
      (fun z => ENNReal.ofReal (v (pos z) ^ 2) * φ (z (.inl 0)).1) = ∫⁻ x, wt a x * φ x ∂C.dens := by
  have hH : Measurable fun x : I N → X d => ENNReal.ofReal (v x ^ 2) * φ (x (.inl 0)) :=
    ((hv.continuous.measurable.pow_const 2).ennreal_ofReal).mul (hφ.comp (measurable_pi_apply _))
  refine (exp_fresh C hH).trans (lintegral_congr fun x => ?_)
  have hm : Measurable fun Y => ENNReal.ofReal (v (atP x Y) ^ 2) :=
    ((hv.continuous.measurable.pow_const 2).ennreal_ofReal.comp measurable_atP).comp measurable_prodMk_right
  rw [← hn x, ← lintegral_mul_const _ hm]
  rfl

lemma charge_bound (hk : C.kinetic ≠ ∞) (ha : ∀ x, 0 ≤ a x) (hv : BL v) (hn : Normal C a v)
    (hg : Grad C k v) :
    charge ((fresh C).μ.prod C.μ) (tens (fresh C).ψ C.ψ) v + (∫⁻ x, gradSq a x ∂C.dens)
    ≤ weiz (fun x => a x * (GC.single N C).sqrtD x) + k := by
  obtain ⟨⟨L,hL⟩,M,hM⟩ := hv
  have he : ampA' C.plaw v = a := by
    ext x
    have h := (ampA'_sq C.plaw hL hM x).trans (hn x)
    unfold wt at h
    have h2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at h2
    exact (sq_eq_sq₀ (ampA'_nonneg _ hL hM x) (ha x)).mp h2
  have hreg := (GC.single N C).reg_sqrtD (by rwa [single_kin]) (single_dens_fin C)
  have hi := insert_identity (s := s) (GC.single N C).measurable_sqrtD (root_sq C) 0 C hreg
    (GC.single N C).sqrtD_nonneg hL hM
  have hac : Continuous a := he ▸ (ampA'_lip C.plaw hL hM).continuous
  rw [he, dens C (measurable_gradSq hac)] at hi
  unfold charge fresh
  rw [add_assoc, hi, add_left_comm]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) hg)
  have hf := measurable_tens (fresh C).meas C.meas
  unfold fresh at hf
  have hgm : ∀ i, Measurable fun z : I N → Pt d q => gradOne v i (pos z) := fun i =>
    (measurable_gradOne hL.continuous i).comp measurable_pos
  rw [← expect_sum _ hf fun k => hgm (Sum.inr k),
    ← expect_add _ hf (Finset.measurable_fun_sum _ fun k _ => hgm (Sum.inr k))]
  refine Eq.trans ?_ (exp_fresh C (measurable_gradSqP hL.continuous))
  congr 1
  ext1 z
  rw [← sum_gradOne, Fintype.sum_sum_type, Fin.sum_univ_one, add_comm]

omit [NeZero q] in
lemma weiz_fin (hk : C.kinetic ≠ ∞) (ha : BL a) : weiz (fun x => a x * (GC.single N C).sqrtD x) ≠ ∞ := by
  obtain ⟨⟨L,hL⟩,M,hM⟩ := ha
  have hreg := (GC.single N C).reg_sqrtD (by rwa [single_kin]) (single_dens_fin C)
  exact ENNReal.sum_ne_top.mpr fun c _ =>
    ((hreg c).smul_bl hL.continuous.measurable hM fun t x => bl_shift hL c t x).en

lemma insert_bound {u : Fin N → (I N → X d) → ℝ} {r t M : ℝ} {L : ℝ≥0}
    (h : C.IsCanonical ħ w) (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hu : EquivRate u) (hs : Clear s u) (hr : Far r u)
    (hL : ∀ i, LipschitzWith L (u i)) (hM : ∀ i x, |u i x| ≤ M) (hM0 : 0 ≤ M)
    (ha : ∀ x, 0 ≤ a x) (hn : ∀ j, Normal C a (u j)) (hg : ∀ j, Grad C k (u j))
    (ht : 0 ≤ t) (htM : t * (N * M ^ 2) ≤ 1 / 2) :
    ∃ (A : Comp d q s N) (E : Comp d q s 1), A.trace = N ∧
      E.trace = ENNReal.ofReal t * N * ∫⁻ x, wt a x ∂C.dens ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ →
        (∫⁻ x, φ x ∂A.dens) + (∫⁻ x, φ x ∂E.dens) = N * (∫⁻ x, φ x ∂C.dens) +
          ENNReal.ofReal t * N * ∫⁻ x, wt a x * φ x ∂C.dens) ∧
      A.energy ħ w + E.energy ħ w + ENNReal.ofReal t * N * (ENNReal.ofReal (ħ ^ 2) * ∫⁻ x, gradSq a x ∂C.dens)
        ≤ N * C.energy ħ w + (((N-1 : ℕ) : ℝ≥0∞) * supW w r) * E.trace +
          ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal t * N * (weiz (fun x => a x * (GC.single N C).sqrtD x) + k) +
          ENNReal.ofReal t * (ENNReal.ofReal t * err d N M L N)) := by
  obtain ⟨A, E, htA, hdA, he⟩ := insert (fresh C) C ħ hw hwe (kin_fin h hħ) hu hs hr hL hM hM0 ht htM
  rw [trace_fresh C h.trace_eq, h.trace_eq, mul_one] at htA he
  have hb (j) : BL (u j) := ⟨⟨L,hL j⟩,M,hM j⟩
  have hd : ∀ φ : X d → ℝ≥0∞, Measurable φ →
      (∫⁻ x, φ x ∂A.dens) + (∫⁻ x, φ x ∂E.dens) = N * (∫⁻ x, φ x ∂C.dens) +
        ENNReal.ofReal t * N * ∫⁻ x, wt a x * φ x ∂C.dens := by
    intro φ hφ
    rw [hdA φ hφ, trace_fresh C h.trace_eq]
    simp_rw [fun j => exp_in (hb j) (hn j) φ hφ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  refine ⟨A,E,htA,?_,hd,?_⟩
  · have h1 := hd 1 measurable_one
    simp only [Pi.one_apply, lintegral_const, one_mul, mul_one, Comp.dens_univ, h.trace_eq, htA,
      Nat.cast_one] at h1
    exact (ENNReal.add_right_inj (by finiteness)).mp h1
  · have h2 := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      charge_bound (kin_fin h hħ) ha (hb j) (hn j) (hg j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul] at h2
    refine (add_le_add he le_rfl).trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    have h3 := mul_le_mul_right (mul_le_mul_right h2 (ENNReal.ofReal t)) (ENNReal.ofReal (ħ ^ 2))
    exact le_trans (le_of_eq (by ring)) ((add_le_add h3 (le_refl (ENNReal.ofReal (ħ ^ 2) *
      (ENNReal.ofReal t * (ENNReal.ofReal t * err d N M L N))))).trans (le_of_eq (by ring)))

end GCOT.CanEx
