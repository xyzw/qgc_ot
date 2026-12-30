import GCOT.SlaterComp
import GCOT.NecTwo

/-!
# Mixtures of Slater determinants

For orthonormal orbitals `φ_a` and numbers `t_a ∈ [0,1]`, the state in which every orbital `φ_a` is occupied with the probability `t_a`, independently
of the others. This is the quasi-free state with the one-particle density matrix `∑ t_a |φ_a⟩⟨φ_a|`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GCOT

section proba

variable {k : ℕ} (t : Fin k → ℝ≥0)

/-- The probability that the set of the occupied orbitals is `S`. -/
noncomputable def occP (S : Finset (Fin k)) : ℝ≥0 := (∏ a ∈ S, t a) * ∏ a ∈ Finset.univ \ S, (1 - t a)

/-- The probability that the orbitals in `A` are occupied. -/
lemma sum_occP (ht : ∀ a, t a ≤ 1) (A : Finset (Fin k)) : ∑ S, (if A ⊆ S then occP t S else 0) = ∏ a ∈ A, t a := by
  classical
  have h := Finset.prod_add t (fun a => if a ∈ A then 0 else 1 - t a) Finset.univ
  have h1 : ∏ a, (t a + if a ∈ A then 0 else 1 - t a) = ∏ a ∈ A, t a := by
    rw [← Finset.prod_subset (Finset.subset_univ A)]
    · exact Finset.prod_congr rfl fun a ha => by rw [ite_eq_left ha, add_zero]
    · intro a _ ha
      rw [ite_eq_right ha, add_tsub_cancel_of_le (ht a)]
  rw [← h1, h, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold occP
  split_ifs with hA
  · congr 1
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [ite_eq_right fun h => (Finset.mem_sdiff.1 ha).2 (hA h)]
  · obtain ⟨a, ha, haS⟩ := Finset.not_subset.1 hA
    rw [Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨Finset.mem_univ a, haS⟩) (by rw [ite_eq_left ha]), mul_zero]

lemma sum_occP_one (ht : ∀ a, t a ≤ 1) : ∑ S, (occP t S : ℝ≥0∞) = 1 := by
  have h := sum_occP t ht ∅
  simp only [Finset.empty_subset, ite_true, Finset.prod_empty] at h
  exact_mod_cast h

/-- The average number of occupied orbitals. -/
lemma sum_occP_mul (ht : ∀ a, t a ≤ 1) (g : Fin k → ℝ≥0∞) : ∑ S, (occP t S : ℝ≥0∞) * ∑ a ∈ S, g a = ∑ a, t a * g a := by
  classical
  have h : ∀ S : Finset (Fin k), (occP t S : ℝ≥0∞) * ∑ a ∈ S, g a = ∑ a, (if ({a} : Finset (Fin k)) ⊆ S then occP t S else 0 : ℝ≥0) * g a := fun S => by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left (Finset.singleton_subset_iff.2 ha)]
    · intro a _ ha; rw [ite_eq_right fun h => ha (Finset.singleton_subset_iff.1 h)]; simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, sum_occP t ht, Finset.prod_singleton]

lemma sum_occP_pair (ht : ∀ a, t a ≤ 1) (g : Fin k → Fin k → ℝ≥0∞) :
    ∑ S, (occP t S : ℝ≥0∞) * ∑ a ∈ S, ∑ b ∈ S.erase a, g a b = ∑ a, ∑ b ∈ Finset.univ.erase a, t a * t b * g a b := by
  classical
  have h : ∀ S : Finset (Fin k), (occP t S : ℝ≥0∞) * ∑ a ∈ S, ∑ b ∈ S.erase a, g a b
      = ∑ a, ∑ b ∈ Finset.univ.erase a, (if ({a, b} : Finset (Fin k)) ⊆ S then occP t S else 0 : ℝ≥0) * g a b := fun S => by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.erase_subset_erase a (Finset.subset_univ S))]
      · refine Finset.sum_congr rfl fun b hb => ?_
        rw [ite_eq_left]
        intro c hc
        rcases Finset.mem_insert.1 hc with h | h
        · rw [h]; exact ha
        · rw [Finset.mem_singleton.1 h]; exact (Finset.mem_erase.1 hb).2
      · intro b hb hb2
        rw [ite_eq_right]; · simp
        intro h
        exact hb2 (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hb).1, h (by simp)⟩)
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [ite_eq_right]; · simp
      exact fun h => ha (h (by simp))
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, sum_occP t ht, Finset.prod_pair (Finset.mem_erase.1 hb).1.symm, ENNReal.coe_mul]

end proba

variable {d q k : ℕ}

/-- The total kinetic energy and cost of a component with a weight. -/
lemma GC.smul_single {s : Stat} {n : ℕ} (C : Comp d q s n) (c : ℝ≥0) (w : X d → ℝ≥0∞) :
    ((GC.single n C).smul fun _ => c).tot = c * C.trace ∧ ((GC.single n C).smul fun _ => c).dens = c • C.dens ∧
    ((GC.single n C).smul fun _ => c).kinetic = c * C.kinetic ∧ ((GC.single n C).smul fun _ => c).cost w = c * C.cost w := by
  refine ⟨by rw [GC.tot_smul_const, GC.tot_single], by rw [GC.dens_smul_const, GC.dens_single], ?_, ?_⟩
  · unfold GC.kinetic GC.smul
    simp_rw [Comp.kinetic_smul]
    rw [ENNReal.tsum_mul_left, tsum_eq_single n fun m hm => by rw [GC.single_ne hm, Comp.kinetic_zero], GC.single_same]
  · unfold GC.cost GC.smul
    simp_rw [Comp.cost_smul]
    rw [ENNReal.tsum_mul_left, tsum_eq_single n fun m hm => by rw [GC.single_ne hm, Comp.cost_zero], GC.single_same]

/-- Finite mixtures of components with different numbers of particles. -/
lemma GC.exists_mix {s : Stat} {ι : Type*} (T : Finset ι) (p : ι → ℝ≥0) (n : ι → ℕ) (C : ∀ i, Comp d q s (n i)) {w : X d → ℝ≥0∞} (hw : Measurable w) :
    ∃ Γ : GC d q s, Γ.tot = ∑ i ∈ T, p i * (C i).trace ∧ (∀ f : X d → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂Γ.dens = ∑ i ∈ T, p i * ∫⁻ x, f x ∂(C i).dens) ∧
      Γ.kinetic ≤ ∑ i ∈ T, p i * (C i).kinetic ∧ Γ.cost w = ∑ i ∈ T, p i * (C i).cost w := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨(GC.zero d q s).smul fun _ => 0, ?_, fun f _ => ?_, ?_, ?_⟩
    · rw [GC.tot_smul_const]; simp
    · rw [GC.dens_smul_const]; simp
    · unfold GC.kinetic GC.smul; simp_rw [Comp.kinetic_smul]; simp
    · unfold GC.cost GC.smul; simp_rw [Comp.cost_smul]; simp
  | insert i T hi ih =>
    obtain ⟨Γ, a1, a2, a3, a4⟩ := ih
    obtain ⟨b1, b2, b3, b4⟩ := GC.smul_single (C i) (p i) w
    refine ⟨((GC.single (n i) (C i)).smul fun _ => p i).add Γ, ?_, fun f hf => ?_, ?_, ?_⟩
    · rw [GC.tot_add, b1, a1, Finset.sum_insert hi]
    · rw [GC.dens_add, b2, lintegral_add_measure, a2 f hf, Finset.sum_insert hi]
      congr 1
      exact lintegral_smul_measure (p i : ℝ≥0∞) f
    · refine (GC.kinetic_add_le _ _).trans ?_
      rw [b3, Finset.sum_insert hi]; exact add_le_add le_rfl a3
    · rw [GC.cost_add hw, b4, a4, Finset.sum_insert hi]

lemma Orth.restrict {φ : Fin k → Pt d q → ℂ} (hφ : Orth φ) {m : ℕ} (e : Fin m ↪ Fin k) : Orth fun j => φ (e j) :=
  ⟨fun _ => hφ.meas _, fun _ => hφ.unit _, fun _ _ h => hφ.orth _ _ fun h' => h (e.injective h')⟩

lemma sum_orderEmb (S : Finset (Fin k)) (g : Fin k → ℝ≥0∞) : ∑ j, g (S.orderEmbOfFin rfl j) = ∑ a ∈ S, g a := by
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S rfl]
  rw [Finset.sum_image fun a _ b _ h => (S.orderEmbOfFin rfl).injective h]

lemma sum_orderEmb_pair (S : Finset (Fin k)) (g : Fin k → Fin k → ℝ≥0∞) :
    ∑ j, ∑ l ∈ Finset.univ.erase j, g (S.orderEmbOfFin rfl j) (S.orderEmbOfFin rfl l) = ∑ a ∈ S, ∑ b ∈ S.erase a, g a b := by
  classical
  rw [← sum_orderEmb S fun a => ∑ b ∈ S.erase a, g a b]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : S.erase (S.orderEmbOfFin rfl j) = (Finset.univ.erase j).image (S.orderEmbOfFin rfl) := by
    rw [Finset.image_erase (S.orderEmbOfFin rfl).injective, Finset.image_orderEmbOfFin_univ S rfl]
  rw [h, Finset.sum_image fun a _ b _ h => (S.orderEmbOfFin rfl).injective h]

/-- **The quasi-free states** with finitely many orbitals. -/
theorem exists_quasiFree {φ : Fin k → Pt d q → ℂ} (hφ : Orth φ) {t : Fin k → ℝ≥0} (ht : ∀ a, t a ≤ 1) {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hfin : ∀ p r, pairE w (φ p) (φ r) ≠ ∞) :
    ∃ Γ : GC d q .fermion, Γ.tot = 1 ∧
      (∀ f : X d → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂Γ.dens = ∑ a, t a * ∫⁻ p, f p.1 * ‖φ a p‖ₑ ^ 2 ∂(ptMeas d q)) ∧
      Γ.kinetic ≤ ∑ a, t a * ptE (φ a) ∧ Γ.cost w ≤ ∑ a, ∑ b ∈ Finset.univ.erase a, t a * t b * pairE w (φ a) (φ b) := by
  have hS := fun S : Finset (Fin k) => hφ.restrict (S.orderEmbOfFin rfl).toEmbedding
  obtain ⟨Γ, a1, a2, a3, a4⟩ := GC.exists_mix (d := d) (q := q) (s := .fermion) Finset.univ (occP t) (fun S : Finset (Fin k) => S.card) (fun S => slaterC (hS S)) hw
  refine ⟨Γ, ?_, fun f hf => ?_, a3.trans ?_, a4.le.trans ?_⟩
  · rw [a1, ← sum_occP_one t ht]
    exact Finset.sum_congr rfl fun S _ => by rw [slaterC_trace, mul_one]
  · rw [a2 f hf, ← sum_occP_mul t ht]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [slaterC_dens (hS S) hf]
    congr 1
    have hm : ∀ a, Measurable fun p : Pt d q => f p.1 * ‖φ a p‖ₑ ^ 2 := fun a => (hf.comp measurable_fst).mul ((hφ.meas a).eNorm.pow_const 2)
    rw [← sum_orderEmb S fun a => ∫⁻ p, f p.1 * ‖φ a p‖ₑ ^ 2 ∂(ptMeas d q), ← lintegral_finsetSum _ fun a _ => hm _]
    refine lintegral_congr fun p => ?_
    unfold den
    rw [Finset.mul_sum]; rfl
  · rw [← sum_occP_mul t ht]
    refine Finset.sum_le_sum fun S _ => mul_le_mul_right ((slaterC_kinetic (hS S)).trans (le_of_eq ?_)) _
    exact sum_orderEmb S fun a => ptE (φ a)
  · have e : ∑ a, ∑ b ∈ Finset.univ.erase a, (t a : ℝ≥0∞) * t b * pairE w (φ a) (φ b)
        = ∑ S, (occP t S : ℝ≥0∞) * ∑ a ∈ S, ∑ b ∈ S.erase a, pairE w (φ a) (φ b) := (sum_occP_pair t ht _).symm
    rw [e]
    refine Finset.sum_le_sum fun S _ => mul_le_mul_right ((slaterC_cost (hS S) hw hwe fun p r => hfin _ _).trans (le_of_eq ?_)) _
    exact sum_orderEmb_pair S fun a b => pairE w (φ a) (φ b)

lemma ptE_const_mul (c : ℂ) (φ : Pt d q → ℂ) : ptE (fun p => c * φ p) = ‖c‖ₑ ^ 2 * ptE φ := by
  unfold ptE
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Flow.energy_const_mul _ c φ

lemma pairE_const_mul {w : X d → ℝ≥0∞} (c c' : ℂ) (φ χ : Pt d q → ℂ) :
    pairE w (fun p => c * φ p) (fun p => c' * χ p) = ‖c‖ₑ ^ 2 * ‖c'‖ₑ ^ 2 * pairE w φ χ := by
  unfold pairE
  have h : ‖c‖ₑ ^ 2 * ‖c'‖ₑ ^ 2 ≠ ∞ := by finiteness
  rw [← lintegral_const_mul' _ _ h]
  refine lintegral_congr fun a => ?_
  rw [← lintegral_const_mul' _ _ h]
  refine lintegral_congr fun b => ?_
  rw [eNorm_mul, eNorm_mul]; ring

/-- The quasi-free states, for orthogonal functions whose norms are at most `1`. -/
theorem exists_quasiFree' {v : Fin k → Pt d q → ℂ} (hv : ∀ a, Measurable (v a)) (h1 : ∀ a, ∫⁻ p, ‖v a p‖ₑ ^ 2 ∂(ptMeas d q) ≤ 1)
    (h0 : ∀ a b, a ≠ b → ∫ p, conj (v a p) * v b p ∂(ptMeas d q) = 0) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hfin : ∀ a b, pairE w (v a) (v b) ≠ ∞) :
    ∃ Γ : GC d q .fermion, Γ.tot = 1 ∧ (∀ f : X d → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂Γ.dens = ∑ a, ∫⁻ p, f p.1 * ‖v a p‖ₑ ^ 2 ∂(ptMeas d q)) ∧
      Γ.kinetic ≤ ∑ a, ptE (v a) ∧ Γ.cost w ≤ ∑ a, ∑ b, pairE w (v a) (v b) := by
  classical
  set n : Fin k → ℝ≥0∞ := fun a => ∫⁻ p, ‖v a p‖ₑ ^ 2 ∂(ptMeas d q) with hn
  have hnt : ∀ a, n a ≠ ∞ := fun a => ne_top_of_le_ne_top ENNReal.one_ne_top (h1 a)
  set I : Finset (Fin k) := Finset.univ.filter fun a => n a ≠ 0 with hI
  set e := I.orderEmbOfFin rfl with he
  have hIm : ∀ a, a ∈ I ↔ n a ≠ 0 := fun a => by rw [hI]; simp
  have heI : ∀ j, n (e j) ≠ 0 := fun j => (hIm _).1 (I.orderEmbOfFin_mem rfl j)
  set t : Fin I.card → ℝ≥0 := fun j => (n (e j)).toNNReal with ht
  have htn : ∀ j, (t j : ℝ≥0∞) = n (e j) := fun j => ENNReal.coe_toNNReal (hnt _)
  set c : Fin I.card → ℂ := fun j => (((√(n (e j)).toReal)⁻¹ : ℝ) : ℂ) with hc
  have hcn : ∀ j, ‖c j‖ₑ ^ 2 * n (e j) = 1 := fun j => by
    have hp : 0 < (n (e j)).toReal := ENNReal.toReal_pos (heI j) (hnt _)
    rw [hc]
    simp only
    rw [enorm_ofReal', Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity), inv_pow, Real.sq_sqrt hp.le,
      ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_toReal (hnt _), ENNReal.inv_mul_cancel (heI j) (hnt _)]
  have hct : ∀ j, (t j : ℝ≥0∞) * ‖c j‖ₑ ^ 2 = 1 := fun j => by rw [htn, mul_comm]; exact hcn j
  have hO : Orth fun j p => c j * v (e j) p := by
    refine ⟨fun j => (hv _).const_mul _, fun j => ?_, fun i j hij => ?_⟩
    · simp_rw [eNorm_mul, mul_pow]
      rw [lintegral_const_mul _ ((hv _).eNorm.pow_const 2)]; exact hcn j
    · have : ∀ p, conj (c i * v (e i) p) * (c j * v (e j) p) = (conj (c i) * c j) * (conj (v (e i) p) * v (e j) p) := fun p => by rw [map_mul]; ring
      simp_rw [this]
      rw [integral_const_mul, h0 _ _ fun h => hij (e.injective h), mul_zero]
  have ht1 : ∀ j, t j ≤ 1 := fun j => by rw [← ENNReal.coe_le_coe, htn]; exact h1 _
  obtain ⟨Γ, a1, a2, a3, a4⟩ := exists_quasiFree hO ht1 hw hwe fun i j => by
    rw [pairE_const_mul]; exact ENNReal.mul_ne_top (by finiteness) (hfin _ _)
  have hsum : ∀ g : Fin k → ℝ≥0∞, ∑ j, g (e j) ≤ ∑ a, g a := fun g => by
    rw [sum_orderEmb I g]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ I)
  refine ⟨Γ, a1, fun f hf => ?_, a3.trans ?_, a4.trans ?_⟩
  · rw [a2 f hf]
    have e1 : ∀ j, (t j : ℝ≥0∞) * ∫⁻ p, f p.1 * ‖c j * v (e j) p‖ₑ ^ 2 ∂(ptMeas d q) = ∫⁻ p, f p.1 * ‖v (e j) p‖ₑ ^ 2 ∂(ptMeas d q) := fun j => by
      have hm : Measurable fun p : Pt d q => f p.1 * ‖v (e j) p‖ₑ ^ 2 := (hf.comp measurable_fst).mul ((hv _).eNorm.pow_const 2)
      have : ∀ p : Pt d q, f p.1 * ‖c j * v (e j) p‖ₑ ^ 2 = ‖c j‖ₑ ^ 2 * (f p.1 * ‖v (e j) p‖ₑ ^ 2) := fun p => by rw [eNorm_mul]; ring
      simp_rw [this]
      rw [lintegral_const_mul _ hm, ← mul_assoc, hct, one_mul]
    simp_rw [e1]
    rw [sum_orderEmb I fun a => ∫⁻ p, f p.1 * ‖v a p‖ₑ ^ 2 ∂(ptMeas d q)]
    refine Finset.sum_subset (Finset.subset_univ I) fun a _ ha => ?_
    have h2 : n a = 0 := by
      by_contra h; exact ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)
    rw [hn] at h2
    simp only at h2
    rw [lintegral_eq_zero_iff ((hv a).eNorm.pow_const 2)] at h2
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h2] with p hp
    have hp' : ‖v a p‖ₑ ^ 2 = 0 := hp
    rw [hp', mul_zero]
  · refine le_trans (Finset.sum_le_sum fun j _ => le_of_eq ?_) (hsum fun a => ptE (v a))
    rw [ptE_const_mul, ← mul_assoc, hct, one_mul]
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hsum fun a => ∑ b, pairE w (v a) (v b))
    refine (Finset.sum_le_sum_of_subset (Finset.erase_subset i _)).trans ?_
    refine le_trans (Finset.sum_le_sum fun j _ => le_of_eq ?_) (hsum fun b => pairE w (v (e i)) (v b))
    rw [pairE_const_mul]
    calc (t i : ℝ≥0∞) * t j * (‖c i‖ₑ ^ 2 * ‖c j‖ₑ ^ 2 * pairE w (v (e i)) (v (e j)))
        = (t i * ‖c i‖ₑ ^ 2) * (t j * ‖c j‖ₑ ^ 2) * pairE w (v (e i)) (v (e j)) := by ring
      _ = _ := by rw [hct, hct, one_mul, one_mul]

end GCOT
