import GCOT.SlaterDet

/-!
# The densities of a Slater determinant

The exchange formula: the pair density of the Slater determinant is `ρ(x) ρ(y) - |γ(x,y)|²`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GCOT

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν] {N : ℕ} {φ : Fin N → Y → ℂ}

lemma measurePreserving_insN {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (fun w : Y × (Fin m → Y) => i.insertNth (α := fun _ => Y) w.1 w.2) (ν.prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ν) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) i).symm (MeasurableEquiv.piFinSuccAbove (fun _ => Y) i)

lemma lintegral_insN {m : ℕ} (i : Fin (m + 1)) {f : (Fin (m + 1) → Y) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(Measure.pi fun _ => ν) = ∫⁻ a, ∫⁻ y : Fin m → Y, f (i.insertNth (α := fun _ => Y) a y) ∂(Measure.pi fun _ => ν) ∂ν := by
  have h := measurePreserving_insN ν i
  rw [← h.lintegral_comp hf]
  exact lintegral_prod _ (hf.comp h.measurable).aemeasurable

/-- The kernel of the one-particle density matrix. -/
noncomputable def gam (φ : Fin N → Y → ℂ) (a b : Y) : ℂ := ∑ p, φ p a * conj (φ p b)

/-- The density, including the spin. -/
noncomputable def den (φ : Fin N → Y → ℂ) (a : Y) : ℝ≥0∞ := ∑ p, ‖φ p a‖ₑ ^ 2

lemma sum_pairG (a b : Y) : ∑ p, ∑ r, pairG φ a b p r = (∑ p, ‖φ p a‖ ^ 2) * (∑ p, ‖φ p b‖ ^ 2) - ‖gam φ a b‖ ^ 2 := by
  unfold pairG
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_mul_sum]
  congr 1
  have h : ((‖gam φ a b‖ ^ 2 : ℝ) : ℂ) = ∑ p, ∑ r, conj (φ p a * φ r b) * (φ r a * φ p b) := by
    push_cast
    rw [← Complex.conj_mul']
    unfold gam
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    simp only [map_mul, Complex.conj_conj]; ring
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [h2, Complex.re_sum]
  exact Finset.sum_congr rfl fun p _ => (Complex.re_sum _ _).symm

lemma pairG_self (a b : Y) (p : Fin N) : pairG φ a b p p = 0 := by
  unfold pairG
  rw [Complex.conj_mul', norm_mul, ← Complex.ofReal_pow, Complex.ofReal_re]; ring

lemma enorm_sq_ofReal (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma den_eq (a : Y) : den φ a = ENNReal.ofReal (∑ p, ‖φ p a‖ ^ 2) := by
  unfold den
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun p _ => enorm_sq_ofReal _

lemma measurable_den (hφ : ∀ a, Measurable (φ a)) : Measurable (den φ) :=
  Finset.measurable_fun_sum _ fun p _ => (hφ p).eNorm.pow_const 2

lemma measurable_gam (hφ : ∀ a, Measurable (φ a)) : Measurable fun z : Y × Y => gam φ z.1 z.2 :=
  Finset.measurable_fun_sum _ fun p _ => ((hφ p).comp measurable_fst).mul (Complex.continuous_conj.measurable.comp ((hφ p).comp measurable_snd))

variable (hφ : ∀ a, Measurable (φ a)) (hφ2 : ∀ a, ∫⁻ p, ‖φ a p‖ₑ ^ 2 ∂ν = 1) (hφ0 : ∀ a b, a ≠ b → ∫ p, conj (φ a p) * φ b p ∂ν = 0)
include hφ hφ2 hφ0

/-- The norm of the Slater determinant. -/
theorem slater_norm : ∫⁻ z, ‖slater φ z‖ₑ ^ 2 ∂(Measure.pi fun _ => ν) = N.factorial := by
  have hL : ∀ a, MemLp (φ a) 2 ν := fun a => Flow.memLp_two (hφ a) (phi_ne_top ν hφ hφ2 hφ0 a)
  have h := integral_sum_prod_sq ν (χ := fun (σ : Equiv.Perm (Fin N)) j => φ (σ j)) (fun σ j => hL _) fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ)
  simp_rw [← slater_eq] at h
  have h2 : ∫ z, ‖slater φ z‖ ^ 2 ∂(Measure.pi fun _ => ν) = N.factorial := by
    refine Complex.ofReal_injective (h.2.trans ?_)
    have : ∀ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N), conj ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ j, ∫ p, conj (φ (σ j) p) * φ (τ j) p ∂ν = 1 := fun σ => by
      rw [Finset.sum_eq_single σ]
      · rw [prod_delta ν hφ hφ2 hφ0 (fun j => j) σ σ, ite_eq_left fun j => rfl, mul_one]
        have := sign_mul_conj σ 1 1
        simpa using this
      · intro τ _ hτ
        rw [prod_delta ν hφ hφ2 hφ0 (fun j => j) σ τ, ite_eq_right fun h => hτ (Equiv.ext fun x => (h x).symm), mul_zero]
      · simp
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; simp
  simp_rw [enorm_sq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun _ => sq_nonneg _), h2, ENNReal.ofReal_natCast]

/-- The one-body density of the Slater determinant. -/
theorem slater_one {F : Y → ℝ≥0∞} (hF : Measurable F) :
    ∑ i, ∫⁻ z, F (z i) * ‖slater φ z‖ₑ ^ 2 ∂(Measure.pi fun _ => ν) = N.factorial * ∫⁻ a, F a * den φ a ∂ν := by
  cases N with
  | zero => simp [den]
  | succ m =>
    have hS := measurable_slater hφ
    have h1 : ∀ i : Fin (m + 1), ∫⁻ z, F (z i) * ‖slater φ z‖ₑ ^ 2 ∂(Measure.pi fun _ => ν)
        = ∫⁻ a, F a * ENNReal.ofReal (∑ σ : Equiv.Perm (Fin (m + 1)), ‖φ (σ i) a‖ ^ 2) ∂ν := fun i => by
      have hm0 : Measurable fun z : Fin (m + 1) → Y => F (z i) * ‖slater φ z‖ₑ ^ 2 := (hF.comp (measurable_pi_apply i)).fun_mul (hS.eNorm.pow_const 2)
      rw [lintegral_insN ν i hm0]
      refine lintegral_congr fun a => ?_
      have h := slater_marg_one ν hφ hφ2 hφ0 i a
      have hm : Measurable fun y : Fin m → Y => ‖slater φ (i.insertNth (α := fun _ => Y) a y)‖ₑ ^ 2 :=
        (hS.comp ((measurePreserving_insN ν i).measurable.comp measurable_prodMk_left)).eNorm.pow_const 2
      simp only [Fin.insertNth_apply_same]
      rw [lintegral_const_mul _ hm, ← h.2]
      simp_rw [enorm_sq_ofReal]
      rw [ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun _ => sq_nonneg _)]
    simp_rw [h1]
    rw [← lintegral_finsetSum _ fun i _ => hF.fun_mul (Finset.measurable_fun_sum _ fun σ _ => ((hφ _).norm.pow_const 2)).ennreal_ofReal,
      ← lintegral_const_mul _ (hF.fun_mul (measurable_den hφ))]
    refine lintegral_congr fun a => ?_
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun σ _ => sq_nonneg _, Finset.sum_comm]
    have : ∀ σ : Equiv.Perm (Fin (m + 1)), ∑ i, ‖φ (σ i) a‖ ^ 2 = ∑ p, ‖φ p a‖ ^ 2 := fun σ => Equiv.sum_comp σ fun p => ‖φ p a‖ ^ 2
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← den_eq]
    ring

omit hφ hφ2 hφ0 in
/-- The exchange formula after the integration over the other variables. -/
lemma slater_two_pt {m : ℕ} {φ : Fin (m + 2) → Y → ℂ} (hφ : ∀ a, Measurable (φ a)) (hφ2 : ∀ a, ∫⁻ p, ‖φ a p‖ₑ ^ 2 ∂ν = 1)
    (hφ0 : ∀ a b, a ≠ b → ∫ p, conj (φ a p) * φ b p ∂ν = 0) (a b : Y) :
    ∑ i : Fin (m + 2), ∑ k : Fin (m + 1), ∫⁻ y : Fin m → Y,
        ‖slater φ (i.insertNth (α := fun _ => Y) a (k.insertNth (α := fun _ => Y) b y))‖ₑ ^ 2 ∂(Measure.pi fun _ => ν)
      + (m + 2).factorial * ‖gam φ a b‖ₑ ^ 2 = (m + 2).factorial * (den φ a * den φ b) := by
  have h := fun i k => slater_marg_two ν hφ hφ2 hφ0 i k a b
  have h1 : ∀ (i : Fin (m + 2)) (k : Fin (m + 1)), ∫⁻ y : Fin m → Y,
        ‖slater φ (i.insertNth (α := fun _ => Y) a (k.insertNth (α := fun _ => Y) b y))‖ₑ ^ 2 ∂(Measure.pi fun _ => ν)
      = ENNReal.ofReal (∑ σ : Equiv.Perm (Fin (m + 2)), pairG φ a b (σ i) (σ (i.succAbove k))) := fun i k => by
    rw [← (h i k).2, ofReal_integral_eq_lintegral_ofReal (h i k).1 (ae_of_all _ fun _ => sq_nonneg _)]
    simp_rw [enorm_sq_ofReal]
  have h0 : ∀ (i : Fin (m + 2)) (k : Fin (m + 1)), 0 ≤ ∑ σ : Equiv.Perm (Fin (m + 2)), pairG φ a b (σ i) (σ (i.succAbove k)) := fun i k => by
    rw [← (h i k).2]; exact integral_nonneg fun _ => sq_nonneg _
  simp_rw [h1]
  simp_rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => h0 _ k]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun k _ => h0 i k]
  have h2 : ∑ i : Fin (m + 2), ∑ k : Fin (m + 1), ∑ σ : Equiv.Perm (Fin (m + 2)), pairG φ a b (σ i) (σ (i.succAbove k))
      = (m + 2).factorial * ((∑ p, ‖φ p a‖ ^ 2) * (∑ p, ‖φ p b‖ ^ 2) - ‖gam φ a b‖ ^ 2) := by
    have e1 : ∀ i : Fin (m + 2), ∑ k : Fin (m + 1), ∑ σ : Equiv.Perm (Fin (m + 2)), pairG φ a b (σ i) (σ (i.succAbove k))
        = ∑ σ : Equiv.Perm (Fin (m + 2)), ∑ j, pairG φ a b (σ i) (σ j) := fun i => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fin.sum_univ_succAbove _ i, pairG_self, zero_add]
    simp_rw [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ σ : Equiv.Perm (Fin (m + 2)), ∑ i, ∑ j, pairG φ a b (σ i) (σ j) = ∑ p, ∑ r, pairG φ a b p r := fun σ => by
      rw [← Equiv.sum_comp σ fun p => ∑ r, pairG φ a b p r]
      exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun r => pairG φ a b (σ i) r
    simp_rw [e2, sum_pairG]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h3 : 0 ≤ (∑ p, ‖φ p a‖ ^ 2) * (∑ p, ‖φ p b‖ ^ 2) - ‖gam φ a b‖ ^ 2 := by
    have := Finset.sum_nonneg fun (i : Fin (m + 2)) (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun (k : Fin (m + 1)) (_ : k ∈ Finset.univ) => h0 i k
    rw [h2] at this
    exact nonneg_of_mul_nonneg_right this (by positivity)
  rw [h2, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, enorm_sq_ofReal, ← mul_add, ← ENNReal.ofReal_add h3 (sq_nonneg _),
    sub_add_cancel, ENNReal.ofReal_mul (Finset.sum_nonneg fun p _ => sq_nonneg _), ← den_eq, ← den_eq]

/-- **The pair density of the Slater determinant.** -/
theorem slater_two {F : Y × Y → ℝ≥0∞} (hF : Measurable F) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ z, F (z i, z j) * ‖slater φ z‖ₑ ^ 2 ∂(Measure.pi fun _ => ν)
      + N.factorial * ∫⁻ a, ∫⁻ b, F (a, b) * ‖gam φ a b‖ₑ ^ 2 ∂ν ∂ν = N.factorial * ∫⁻ a, ∫⁻ b, F (a, b) * (den φ a * den φ b) ∂ν ∂ν := by
  match N, φ, hφ, hφ2, hφ0 with
  | 0, φ, _, _, _ => simp [den, gam]
  | 1, φ, _, _, _ =>
    have e1 : ∑ i : Fin 1, ∑ j ∈ Finset.univ.erase i, ∫⁻ z, F (z i, z j) * ‖slater φ z‖ₑ ^ 2 ∂(Measure.pi fun _ => ν) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : Finset.univ.erase i = ∅ := by ext j; simp [Subsingleton.elim j i]
      rw [this, Finset.sum_empty]
    rw [e1, zero_add]
    congr 1
    refine lintegral_congr fun a => lintegral_congr fun b => ?_
    unfold den gam
    simp [eNorm_mul, mul_pow]
  | m + 2, φ, hφ, hφ2, hφ0 =>
    have hgm := measurable_gam hφ
    have hdm := measurable_den hφ
    obtain ⟨G, hG⟩ : ∃ G : (Fin (m + 2) → Y) → ℝ≥0∞, G = fun z => ‖slater φ z‖ₑ ^ 2 := ⟨_, rfl⟩
    have hGm : Measurable G := by rw [hG]; exact (measurable_slater hφ).eNorm.pow_const 2
    obtain ⟨R, hR0⟩ : ∃ R : Fin (m + 2) → Fin (m + 1) → Y → Y → ℝ≥0∞, R = fun i k a b => ∫⁻ y : Fin m → Y,
        G (i.insertNth (α := fun _ => Y) a (k.insertNth (α := fun _ => Y) b y)) ∂(Measure.pi fun _ => ν) := ⟨_, rfl⟩
    have hM : ∀ (i : Fin (m + 2)) (k : Fin (m + 1)), Measurable fun w : (Y × Y) × (Fin m → Y) =>
        G (i.insertNth (α := fun _ => Y) w.1.1 (k.insertNth (α := fun _ => Y) w.1.2 w.2)) := fun i k =>
      hGm.comp ((measurePreserving_insN ν i).measurable.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurePreserving_insN ν k).measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
    have hR : ∀ (i : Fin (m + 2)) (k : Fin (m + 1)), Measurable fun w : Y × Y => R i k w.1 w.2 := fun i k => by
      rw [hR0]; exact (hM i k).lintegral_prod_right'
    have h1 : ∀ (i : Fin (m + 2)) (k : Fin (m + 1)), ∫⁻ z, F (z i, z (i.succAbove k)) * G z ∂(Measure.pi fun _ => ν)
        = ∫⁻ a, ∫⁻ b, F (a, b) * R i k a b ∂ν ∂ν := fun i k => by
      have hm : Measurable fun z : Fin (m + 2) → Y => F (z i, z (i.succAbove k)) * G z :=
        (hF.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).fun_mul hGm
      rw [lintegral_insN ν i hm]
      refine lintegral_congr fun a => ?_
      have hm2 : Measurable fun z : Fin (m + 1) → Y => F (i.insertNth (α := fun _ => Y) a z i, i.insertNth (α := fun _ => Y) a z (i.succAbove k)) *
          G (i.insertNth (α := fun _ => Y) a z) := hm.comp ((measurePreserving_insN ν i).measurable.comp measurable_prodMk_left)
      rw [lintegral_insN ν k hm2]
      refine lintegral_congr fun b => ?_
      have hm3 : Measurable fun y : Fin m → Y => G (i.insertNth (α := fun _ => Y) a (k.insertNth (α := fun _ => Y) b y)) :=
        (hM i k).comp (measurable_prodMk_left (x := (a, b)))
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [lintegral_const_mul _ hm3, hR0]
    have h2 : ∀ (i : Fin (m + 2)) (G : Fin (m + 2) → ℝ≥0∞), ∑ j ∈ Finset.univ.erase i, G j = ∑ k, G (i.succAbove k) := fun i G => by
      rw [← Finset.compl_singleton, ← Fin.image_succAbove_univ i]
      exact Finset.sum_image fun a _ b _ h => Fin.succAbove_right_injective h
    have h3 : ∀ a b, ∑ i, ∑ k, R i k a b + (m + 2).factorial * ‖gam φ a b‖ₑ ^ 2 = (m + 2).factorial * (den φ a * den φ b) := fun a b => by
      rw [← slater_two_pt ν hφ hφ2 hφ0 a b, hR0, hG]
    have h4 : ∀ z, ‖slater φ z‖ₑ ^ 2 = G z := fun z => by rw [hG]
    simp_rw [h4, h2, h1]
    clear h1 h4 hM hR0 hG hGm
    have hgF : Measurable fun w : Y × Y => F w * ‖gam φ w.1 w.2‖ₑ ^ 2 := hF.fun_mul (hgm.eNorm.pow_const 2)
    have hdF : Measurable fun w : Y × Y => F w * (den φ w.1 * den φ w.2) := hF.fun_mul ((hdm.comp measurable_fst).fun_mul (hdm.comp measurable_snd))
    have p1 : ∀ H : Y × Y → ℝ≥0∞, Measurable H → ∫⁻ a, ∫⁻ b, H (a, b) ∂ν ∂ν = ∫⁻ w, H w ∂(ν.prod ν) := by
      intro H hH
      rw [lintegral_prod _ hH.aemeasurable]
    obtain ⟨L, hL⟩ : ∃ L : Fin (m + 2) → Fin (m + 1) → Y × Y → ℝ≥0∞, L = fun i k w => F w * R i k w.1 w.2 := ⟨_, rfl⟩
    have hRF : ∀ i k, Measurable (L i k) := fun i k => by rw [hL]; exact hF.fun_mul (hR i k)
    have p2 : ∀ i k, ∫⁻ a, ∫⁻ b, F (a, b) * R i k a b ∂ν ∂ν = ∫⁻ w, L i k w ∂(ν.prod ν) := fun i k => by
      rw [← p1 (L i k) (hRF i k), hL]
    have hLs : ∀ i, Measurable fun w => ∑ k, L i k w := fun i => Finset.measurable_fun_sum _ fun k _ => hRF i k
    have p3 : ∑ i, ∑ k, ∫⁻ w, L i k w ∂(ν.prod ν) = ∫⁻ w, ∑ i, ∑ k, L i k w ∂(ν.prod ν) := by
      rw [lintegral_finsetSum Finset.univ fun i _ => hLs i]
      exact Finset.sum_congr rfl fun i _ => (lintegral_finsetSum Finset.univ fun k _ => hRF i k).symm
    simp_rw [p2]
    rw [p3, p1 _ hgF, p1 _ hdF, ← lintegral_const_mul _ hgF, ← lintegral_const_mul _ hdF, ← lintegral_add_right _ (hgF.const_mul _)]
    refine lintegral_congr fun w => ?_
    have p4 : ∑ i, ∑ k, L i k w = F w * ∑ i, ∑ k, R i k w.1 w.2 := by rw [hL]; simp_rw [Finset.mul_sum]
    rw [p4, mul_left_comm, ← mul_add, h3]; ring

end GCOT
