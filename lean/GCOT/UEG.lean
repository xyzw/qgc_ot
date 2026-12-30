import GCOT.UEGKernel
import GCOT.DiagBound
import GCOT.Minimizers
import GCOT.Consequences

/-!
# Particle-number fluctuations for bounded densities

`thm:bounded_density_fluctuations` and `cor:ueg_charge`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {q : ℕ} {σ : Stat}

lemma expK_zero (t : ℝ) : expK t (0 : X 3) = 1 := by simp [expK]

lemma measurable_expK (t : ℝ) : Measurable (expK t : X 3 → ℝ≥0∞) := by unfold expK; fun_prop

/-! ### Positivity for two sectors -/

section sector

variable {n m : ℕ} {k : X 3 → ℝ≥0∞}

lemma Comp.lintegral_plaw_sum_sum (C : Comp 3 q σ n) (hk : Measurable k) (h0 : k 0 = 1) :
    ∫⁻ x, ∑ i, ∑ j, k (x i - x j) ∂C.plaw
      = n * C.trace + ∫⁻ p, k (p.1 - p.2) ∂C.pair := by
  have e : ∀ x : Fin n → X 3, ∑ i, ∑ j, k (x i - x j)
      = (n : ℝ≥0∞) + ∑ i, ∑ j ∈ Finset.univ.erase i, k (x i - x j) := by
    intro x
    have : ∀ i, ∑ j, k (x i - x j) = 1 + ∑ j ∈ Finset.univ.erase i, k (x i - x j) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, h0]
    simp_rw [this]
    rw [Finset.sum_add_distrib]
    simp
  have hm : ∀ i : Fin n, Measurable fun x : Fin n → X 3 =>
      ∑ j ∈ Finset.univ.erase i, k (x i - x j) := fun i => by fun_prop
  simp_rw [e]
  rw [lintegral_add_left measurable_const, lintegral_const, Comp.plaw_univ,
    lintegral_finsetSum _ fun i _ => hm i]
  congr 1
  exact C.lintegral_plaw_pair (φ := fun p => k (p.1 - p.2)) (by fun_prop)

lemma Comp.lintegral_dens_dens (C : Comp 3 q σ n) (D : Comp 3 q σ m) (hk : Measurable k) :
    ∫⁻ x, ∫⁻ y, k (x - y) ∂D.dens ∂C.dens
      = ∫⁻ x, ∫⁻ y, ∑ i, ∑ j, k (x i - y j) ∂D.plaw ∂C.plaw := by
  have hm : Measurable fun p : X 3 × X 3 => k (p.1 - p.2) := by fun_prop
  have hm1 : Measurable fun x : X 3 => ∫⁻ y, k (x - y) ∂D.dens := hm.lintegral_prod_right'
  rw [← C.lintegral_plaw_sum hm1]
  refine lintegral_congr fun x => ?_
  rw [lintegral_finsetSum _ fun i _ => by fun_prop]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (D.lintegral_plaw_sum (φ := fun y => k (x i - y)) (by fun_prop)).symm

/-- The positivity of `e^{-t|z|}` for the configurations of two sectors. -/
lemma Comp.two_mul_expK_le (C : Comp 3 q σ n) (D : Comp 3 q σ m) {t : ℝ} (ht : 0 < t) :
    2 * ∫⁻ x, ∫⁻ y, expK t (x - y) ∂D.dens ∂C.dens
      ≤ D.trace * (n * C.trace + ∫⁻ p, expK t (p.1 - p.2) ∂C.pair)
        + C.trace * (m * D.trace + ∫⁻ p, expK t (p.1 - p.2) ∂D.pair) := by
  have hk := measurable_expK t
  rw [C.lintegral_dens_dens D hk, ← C.lintegral_plaw_sum_sum hk (expK_zero t),
    ← D.lintegral_plaw_sum_sum hk (expK_zero t), ← lintegral_const_mul' _ _ (by simp)]
  have h1 : ∀ x : Fin n → X 3, 2 * ∫⁻ y, ∑ i, ∑ j, expK t (x i - y j) ∂D.plaw
      ≤ (∑ i, ∑ j, expK t (x i - x j)) * D.trace
        + ∫⁻ y, ∑ i, ∑ j, expK t (y i - y j) ∂D.plaw := by
    intro x
    rw [← lintegral_const_mul' _ _ (by simp), ← Comp.plaw_univ D, ← lintegral_const,
      ← lintegral_add_left measurable_const]
    exact lintegral_mono fun y => expK_config_pos ht x y
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  have hm : Measurable fun x : Fin n → X 3 => ∑ i, ∑ j, expK t (x i - x j) := by fun_prop
  rw [lintegral_add_right _ measurable_const, lintegral_const, Comp.plaw_univ,
    lintegral_mul_const _ hm]
  ring

end sector

namespace GC

variable (Γ : GC 3 q σ)

/-- The total pair density. -/
noncomputable def tpair : Measure (X 3 × X 3) := Measure.sum fun n => (Γ n).pair

instance Comp.isFiniteMeasure_pair {d n : ℕ} (C : Comp d q σ n) : IsFiniteMeasure C.pair :=
  ⟨by
    rw [C.pair_univ]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (ENNReal.natCast_lt_top _)) C.trace_ne_top.lt_top⟩

instance (n : ℕ) : SFinite (Γ.ndens n) := by unfold ndens; infer_instance
instance (n : ℕ) : SFinite (Γ.npair n) := by unfold npair; infer_instance

variable {Γ}

lemma trace_mul_ndens {n : ℕ} (hn : n ∈ Γ.supp) (F : X 3 → ℝ≥0∞) :
    (Γ n).trace * ∫⁻ x, F x ∂(Γ.ndens n) = ∫⁻ x, F x ∂(Γ n).dens := by
  unfold ndens
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hn (Γ n).trace_ne_top, one_mul]

lemma trace_mul_npair {n : ℕ} (hn : n ∈ Γ.supp) (F : X 3 × X 3 → ℝ≥0∞) :
    (Γ n).trace * ∫⁻ x, F x ∂(Γ.npair n) = ∫⁻ x, F x ∂(Γ n).pair := by
  unfold npair
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hn (Γ n).trace_ne_top, one_mul]

/-- The positivity of `e^{-t|z|}` for one sector and the whole state. -/
lemma two_mul_expK_le (h1 : Γ.tot = 1) {n : ℕ} (hn : n ∈ Γ.supp) {t : ℝ} (ht : 0 < t) :
    2 * ∫⁻ x, ∫⁻ y, expK t (x - y) ∂Γ.dens ∂(Γ.ndens n)
      ≤ (∫⁻ p, expK t (p.1 - p.2) ∂(Γ.npair n) + ∫⁻ p, expK t (p.1 - p.2) ∂Γ.tpair)
        + (n + Γ.dens univ) := by
  have hk := measurable_expK t
  have h0 : (Γ n).trace ≠ 0 := hn
  have ht' := (Γ n).trace_ne_top
  have hm : Measurable fun p : X 3 × X 3 => expK t (p.1 - p.2) := by fun_prop
  have hsum := tsum_le_tsum fun m => (Γ n).two_mul_expK_le (Γ m) ht
  have e1 : ∑' m, 2 * ∫⁻ x, ∫⁻ y, expK t (x - y) ∂(Γ m).dens ∂(Γ n).dens
      = 2 * ∫⁻ x, ∫⁻ y, expK t (x - y) ∂Γ.dens ∂(Γ n).dens := by
    rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun m => hm.lintegral_prod_right'.aemeasurable]
    congr 1
    refine lintegral_congr fun x => ?_
    unfold dens
    rw [lintegral_sum_measure]
  have e2 : ∑' m, (Γ m).trace = 1 := h1
  rw [e1, tsum_add, ENNReal.tsum_mul_right, e2, one_mul, ENNReal.tsum_mul_left, tsum_add,
    ← dens_univ] at hsum
  have e3 : ∑' m, ∫⁻ p, expK t (p.1 - p.2) ∂(Γ m).pair = ∫⁻ p, expK t (p.1 - p.2) ∂Γ.tpair := by
    unfold tpair; rw [lintegral_sum_measure]
  rw [e3, ← trace_mul_ndens hn, ← trace_mul_npair hn] at hsum
  rw [← ENNReal.mul_le_mul_iff_right h0 ht']
  refine le_trans (le_of_eq ?_) (hsum.trans (le_of_eq ?_)) <;> ring

/-- The bound on the mutual interaction by the density. -/
lemma expK_dens_le {ρb : ℝ} (hρ0 : 0 ≤ ρb) (hρ : Γ.dens ≤ ENNReal.ofReal ρb • volume) {n : ℕ}
    (hn : n ∈ Γ.supp) {t : ℝ} (ht : 0 < t) :
    2 * ∫⁻ x, ∫⁻ y, expK t (x - y) ∂Γ.dens ∂(Γ.ndens n)
      ≤ n * ENNReal.ofReal (16 * Real.pi * ρb / t ^ 3) := by
  have hpi := Real.pi_pos
  have h1 : ∀ x : X 3, ∫⁻ y, expK t (x - y) ∂Γ.dens ≤ ENNReal.ofReal (ρb * (8 * Real.pi / t ^ 3)) := by
    intro x
    refine (lintegral_mono' hρ le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_sub_left_eq_self (fun z => expK t z) x,
      lintegral_expK ht, ← ENNReal.ofReal_mul hρ0]
  calc _ ≤ 2 * ∫⁻ _, ENNReal.ofReal (ρb * (8 * Real.pi / t ^ 3)) ∂(Γ.ndens n) := by
        gcongr with x; exact h1 x
    _ = _ := by
        rw [lintegral_const, ndens_univ hn, ← mul_assoc, mul_comm]
        congr 1
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

/-- The two bounds together. -/
lemma expK_both (h1 : Γ.tot = 1) {ρb : ℝ} (hρ0 : 0 ≤ ρb)
    (hρ : Γ.dens ≤ ENNReal.ofReal ρb • volume) {n : ℕ} (hn : n ∈ Γ.supp) {t : ℝ} (ht : 0 < t) :
    2 * ∫⁻ x, ∫⁻ y, expK t (x - y) ∂Γ.dens ∂(Γ.ndens n)
      ≤ (∫⁻ p, expK t (p.1 - p.2) ∂(Γ.npair n) + ∫⁻ p, expK t (p.1 - p.2) ∂Γ.tpair)
        + (n + Γ.dens univ) * uegF (16 * Real.pi * ρb) t := by
  unfold uegF
  rcases min_choice 1 (ENNReal.ofReal (16 * Real.pi * ρb / t ^ 3)) with h | h
  · rw [h, mul_one]; exact two_mul_expK_le h1 hn ht
  · rw [h]
    refine (expK_dens_le hρ0 hρ hn ht).trans ?_
    refine le_trans ?_ le_add_self
    gcongr
    exact le_self_add

/-! ### Integration over the scales -/

lemma measurable_expK_pair (s : ℝ) : Measurable fun r : (ℝ × ℕ) × (X 3 × X 3) =>
    expK (uegT s r.1) (r.2.1 - r.2.2) := by
  have h1 : Measurable fun r : (ℝ × ℕ) × (X 3 × X 3) => uegT s r.1 :=
    (measurable_uegT s).comp measurable_fst
  have h2 : Measurable fun r : (ℝ × ℕ) × (X 3 × X 3) => ‖r.2.1 - r.2.2‖ := by fun_prop
  unfold expK
  exact (h1.mul h2).neg.exp.ennreal_ofReal

/-- Exchange of the integrals for a family of kernels. -/
lemma lintegral_uegH_pair (s : ℝ) (A : Measure (X 3 × X 3)) [SFinite A] :
    ∫⁻ α, ∫⁻ p, expK (uegT s α) (p.1 - p.2) ∂A ∂uegM = ∫⁻ p, uegH s (p.1 - p.2) ∂A := by
  exact lintegral_lintegral_swap (measurable_expK_pair s).aemeasurable

lemma lintegral_uegH_dens (s : ℝ) (A B : Measure (X 3)) [SFinite A] [SFinite B] :
    ∫⁻ α, ∫⁻ x, ∫⁻ y, expK (uegT s α) (x - y) ∂B ∂A ∂uegM
      = ∫⁻ x, ∫⁻ y, uegH s (x - y) ∂B ∂A := by
  have hm : ∀ α, Measurable fun p : X 3 × X 3 => expK (uegT s α) (p.1 - p.2) := fun α =>
    (measurable_expK _).comp (by fun_prop)
  have hm2 : Measurable fun p : X 3 × X 3 => uegH s (p.1 - p.2) :=
    (measurable_uegH s).comp (by fun_prop)
  have e : ∀ α, ∫⁻ x, ∫⁻ y, expK (uegT s α) (x - y) ∂B ∂A
      = ∫⁻ p, expK (uegT s α) (p.1 - p.2) ∂(A.prod B) := fun α =>
    (lintegral_prod _ (hm α).aemeasurable).symm
  simp_rw [e]
  rw [lintegral_uegH_pair, lintegral_prod _ hm2.aemeasurable]

instance : SFinite Γ.dens := by
  have : ∀ n, SFinite (Γ n).dens := fun n => inferInstance
  unfold dens; infer_instance

instance : SFinite Γ.tpair := by
  have : ∀ n, SFinite (Γ n).pair := fun n => inferInstance
  unfold tpair; infer_instance

/-- The bound on the cross term by the internal terms, for the kernel `H_s`. -/
lemma uegH_both (h1 : Γ.tot = 1) {R : ℝ} (hR : 0 < R)
    (hρ : Γ.dens ≤ ENNReal.ofReal (R ^ 3 / (16 * Real.pi)) • volume) {n : ℕ} (hn : n ∈ Γ.supp)
    {s : ℝ} (hs : 0 < s) :
    2 * ∫⁻ x, ∫⁻ y, uegH s (x - y) ∂Γ.dens ∂(Γ.ndens n)
      ≤ (∫⁻ p, uegH s (p.1 - p.2) ∂(Γ.npair n) + ∫⁻ p, uegH s (p.1 - p.2) ∂Γ.tpair)
        + (n + Γ.dens univ) * ENNReal.ofReal (3 / 2 * (s * R)) := by
  have hpi := Real.pi_pos
  have hae := ae_uegM (s := s) hs (p := fun t => 2 * ∫⁻ x, ∫⁻ y, expK t (x - y) ∂Γ.dens ∂(Γ.ndens n)
      ≤ (∫⁻ p, expK t (p.1 - p.2) ∂(Γ.npair n) + ∫⁻ p, expK t (p.1 - p.2) ∂Γ.tpair)
        + (n + Γ.dens univ) * uegF (R ^ 3) t) fun t ht => by
    have := expK_both h1 (by positivity) hρ hn ht
    rwa [show 16 * Real.pi * (R ^ 3 / (16 * Real.pi)) = R ^ 3 by field_simp] at this
  have key := lintegral_mono_ae hae
  have m1 : Measurable fun α : ℝ × ℕ => ∫⁻ p, expK (uegT s α) (p.1 - p.2) ∂(Γ.npair n) :=
    Measurable.lintegral_prod_right' (f := fun r : (ℝ × ℕ) × (X 3 × X 3) =>
      expK (uegT s r.1) (r.2.1 - r.2.2)) (measurable_expK_pair s)
  have m2 : Measurable fun α : ℝ × ℕ => ∫⁻ p, expK (uegT s α) (p.1 - p.2) ∂Γ.tpair :=
    Measurable.lintegral_prod_right' (f := fun r : (ℝ × ℕ) × (X 3 × X 3) =>
      expK (uegT s r.1) (r.2.1 - r.2.2)) (measurable_expK_pair s)
  have m3 : Measurable fun α : ℝ × ℕ => uegF (R ^ 3) (uegT s α) :=
    (measurable_uegF _).comp (measurable_uegT s)
  rw [lintegral_const_mul' _ _ (by simp), lintegral_uegH_dens, lintegral_add_left (m1.fun_add m2),
    lintegral_add_left m1, lintegral_uegH_pair, lintegral_uegH_pair, lintegral_const_mul _ m3]
    at key
  refine key.trans ?_
  gcongr
  refine (lintegral_uegM_le (measurable_uegF _) (antitoneOn_uegF (by positivity)) hs).trans ?_
  refine (mul_le_mul_right (lintegral_uegF hR) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hs.le]
  congr 1; ring

/-! ### The exchange inequality averaged over the second sector -/

lemma ndens_prod_ae_ne (n : ℕ) (D : Measure (X 3)) [SFinite D] (hD : D ≪ volume) :
    ∀ᵐ x ∂(Γ.ndens n), ∀ᵐ y ∂D, x - y ≠ 0 := by
  refine Eventually.of_forall fun x => hD.ae_le ?_
  have : ∀ᵐ y : X 3, y ≠ x := compl_mem_ae_iff.2 (measure_singleton x)
  filter_upwards [this] with y hy
  exact sub_ne_zero.2 hy.symm

lemma ExchangeBound.ueg_sector {ħ : ℝ} (hex : Γ.ExchangeBound ħ coul 1) {n K : ℕ}
    (hn : n ∈ Γ.supp) (hK : K ∈ Γ.supp) {s : ℝ} (hs : 0 < s) :
    2⁻¹ * ((2⁻¹ * (n * (n - 1 : ℕ)) + ∫⁻ p, uegH s (p.1 - p.2) ∂(Γ.npair n))
        + (2⁻¹ * (K * (K - 1 : ℕ)) + ∫⁻ p, uegH s (p.1 - p.2) ∂(Γ.npair K)))
      ≤ (2⁻¹ * (n * K) + ∫⁻ x, ∫⁻ y, uegH s (x - y) ∂(Γ.ndens K) ∂(Γ.ndens n))
        + ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal (1 / (2 * s)) * (n + K)) := by
  have key := hex.averaged_exact measurable_coul ENNReal.one_ne_top hn hK hs
  have e1 : ∀ {n : ℕ}, n ∈ Γ.supp → ∫⁻ p, coul (p.1 - p.2) * avgK s (p.1 - p.2) ∂(Γ.npair n)
      = 2⁻¹ * (n * (n - 1 : ℕ)) + ∫⁻ p, uegH s (p.1 - p.2) ∂(Γ.npair n) := by
    intro n hn
    rw [lintegral_congr_ae (g := fun p : X 3 × X 3 => 2⁻¹ + uegH s (p.1 - p.2)),
      lintegral_add_left measurable_const, lintegral_const, npair_univ hn]
    filter_upwards [Γ.npair_ae_ne n] with p hp using coul_mul_avgK hs hp
  have hac : Γ.ndens K ≪ volume := by
    unfold ndens
    exact Measure.AbsolutelyContinuous.smul_left (Γ K).dens_ac _
  have e2 : ∫⁻ x, ∫⁻ y, coul (x - y) * avgK s (x - y) ∂(Γ.ndens K) ∂(Γ.ndens n)
      = 2⁻¹ * (n * K) + ∫⁻ x, ∫⁻ y, uegH s (x - y) ∂(Γ.ndens K) ∂(Γ.ndens n) := by
    have e3 : ∀ᵐ x ∂(Γ.ndens n), ∫⁻ y, coul (x - y) * avgK s (x - y) ∂(Γ.ndens K)
        = 2⁻¹ * K + ∫⁻ y, uegH s (x - y) ∂(Γ.ndens K) := by
      filter_upwards [Γ.ndens_prod_ae_ne n (Γ.ndens K) hac] with x hx
      rw [lintegral_congr_ae (g := fun y : X 3 => 2⁻¹ + uegH s (x - y)),
        lintegral_add_left measurable_const, lintegral_const, ndens_univ hK]
      filter_upwards [hx] with y hy using coul_mul_avgK hs hy
    rw [lintegral_congr_ae e3, lintegral_add_left measurable_const, lintegral_const, ndens_univ hn]
    ring
  rw [one_mul, lintegral_add_measure, e1 hn, e1 hK, e2] at key
  exact key

/-- The inequality averaged over the second sector. -/
lemma ExchangeBound.ueg_averaged {ħ : ℝ} (hex : Γ.ExchangeBound ħ coul 1) (h1 : Γ.tot = 1) {n : ℕ}
    (hn : n ∈ Γ.supp) {s : ℝ} (hs : 0 < s) :
    2⁻¹ * ((2⁻¹ * (n * (n - 1 : ℕ)) + ∫⁻ p, uegH s (p.1 - p.2) ∂(Γ.npair n))
        + (2⁻¹ * ∑' K : ℕ, (K * (K - 1 : ℕ) : ℝ≥0∞) * (Γ K).trace
          + ∫⁻ p, uegH s (p.1 - p.2) ∂Γ.tpair))
      ≤ (2⁻¹ * (n * Γ.dens univ) + ∫⁻ x, ∫⁻ y, uegH s (x - y) ∂Γ.dens ∂(Γ.ndens n))
        + ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal (1 / (2 * s)) * (n + Γ.dens univ)) := by
  set In := ∫⁻ p, uegH s (p.1 - p.2) ∂(Γ.npair n)
  have hmH : Measurable fun p : X 3 × X 3 => uegH s (p.1 - p.2) :=
    (measurable_uegH s).comp (by fun_prop)
  have key : ∀ K : ℕ, 2⁻¹ * ((2⁻¹ * (n * (n - 1 : ℕ)) + In) * (Γ K).trace
        + (2⁻¹ * ((K * (K - 1 : ℕ) : ℝ≥0∞) * (Γ K).trace)
          + ∫⁻ p, uegH s (p.1 - p.2) ∂(Γ K).pair))
      ≤ (2⁻¹ * (n * (K * (Γ K).trace)) + ∫⁻ x, ∫⁻ y, uegH s (x - y) ∂(Γ K).dens ∂(Γ.ndens n))
        + ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal (1 / (2 * s))
          * (n * (Γ K).trace + K * (Γ K).trace)) := by
    intro K
    by_cases hK : K ∈ Γ.supp
    · have h := mul_le_mul_right (hex.ueg_sector hn hK hs) (Γ K).trace
      have e2 : (Γ K).trace * ∫⁻ x, ∫⁻ y, uegH s (x - y) ∂(Γ.ndens K) ∂(Γ.ndens n)
          = ∫⁻ x, ∫⁻ y, uegH s (x - y) ∂(Γ K).dens ∂(Γ.ndens n) := by
        rw [← lintegral_const_mul' _ _ (Γ K).trace_ne_top]
        exact lintegral_congr fun x => trace_mul_ndens hK _
      rw [← trace_mul_npair hK, ← e2]
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> ring
    · have h0 : (Γ K).trace = 0 := by simpa [mem_supp] using hK
      have h2 : (Γ K).pair = 0 := by
        rw [← Measure.measure_univ_eq_zero, (Γ K).pair_univ, h0, mul_zero]
      rw [h0, h2]
      simp
  have hsum := tsum_le_tsum key
  have e2 : ∑' m, (Γ m).trace = 1 := h1
  have e3 : ∑' K, ∫⁻ p, uegH s (p.1 - p.2) ∂(Γ K).pair = ∫⁻ p, uegH s (p.1 - p.2) ∂Γ.tpair := by
    unfold tpair; rw [lintegral_sum_measure]
  have e4 : ∑' K, ∫⁻ x, ∫⁻ y, uegH s (x - y) ∂(Γ K).dens ∂(Γ.ndens n)
      = ∫⁻ x, ∫⁻ y, uegH s (x - y) ∂Γ.dens ∂(Γ.ndens n) := by
    rw [← lintegral_tsum fun m => hmH.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun x => ?_
    unfold dens
    rw [lintegral_sum_measure]
  simp_rw [tsum_add, ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, e2, e3, e4,
    ← dens_univ, mul_one] at hsum
  exact hsum

/-! ### The result for one sector -/

lemma ueg_aux {A In Q IP B CH E1 E2 : ℝ≥0∞} (hA : A ≠ ∞) (hIn : In ≠ ∞) (hIP : IP ≠ ∞)
    (hB : B ≠ ∞) (hE1 : E1 ≠ ∞) (hE2 : E2 ≠ ∞)
    (ha : 2⁻¹ * ((2⁻¹ * A + In) + (2⁻¹ * Q + IP)) ≤ (2⁻¹ * B + CH) + E1)
    (hb : 2 * CH ≤ (In + IP) + E2) :
    Q ≠ ∞ ∧ A.toReal + Q.toReal ≤ 2 * B.toReal + 4 * E1.toReal + 2 * E2.toReal := by
  have hCH : CH ≠ ∞ := by
    rintro rfl
    rw [ENNReal.mul_top (by simp), top_le_iff] at hb
    exact (by finiteness : (In + IP) + E2 ≠ ∞) hb
  have hQ : Q ≠ ∞ := by
    rintro rfl
    rw [ENNReal.mul_top (by simp), top_add, add_top, ENNReal.mul_top (by simp), top_le_iff] at ha
    exact (by finiteness : (2⁻¹ * B + CH) + E1 ≠ ∞) ha
  refine ⟨hQ, ?_⟩
  have ha' := ENNReal.toReal_mono (by finiteness) ha
  have hb' := ENNReal.toReal_mono (by finiteness) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) hIn, ENNReal.toReal_add (by finiteness) hIP,
    ENNReal.toReal_add (by finiteness) hE1, ENNReal.toReal_add (by finiteness) hCH,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat] at ha'
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) hE2, ENNReal.toReal_add hIn hIP,
    ENNReal.toReal_ofNat] at hb'
  linarith

lemma lintegral_uegH_tpair_ne_top (hc : Γ.cost coul ≠ ∞) {s : ℝ} (hs : 0 < s) :
    ∫⁻ p, uegH s (p.1 - p.2) ∂Γ.tpair ≠ ∞ := by
  have h1 : ∫⁻ p, uegH s (p.1 - p.2) ∂Γ.tpair ≤ ENNReal.ofReal s * (2 * Γ.cost coul) := by
    unfold tpair GC.cost
    rw [lintegral_sum_measure, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => ?_
    rw [(Γ n).two_mul_cost_eq_pair measurable_coul coul_neg,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [(Γ n).pair_ae_ne] with p hp using uegH_le hs hp
  exact ne_top_of_le_ne_top (by finiteness) h1

lemma lintegral_uegH_npair_ne_top (hc : Γ.cost coul ≠ ∞) {s : ℝ} (hs : 0 < s) {n : ℕ}
    (hn : n ∈ Γ.supp) : ∫⁻ p, uegH s (p.1 - p.2) ∂(Γ.npair n) ≠ ∞ := by
  unfold npair
  rw [lintegral_smul_measure, smul_eq_mul]
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hn)
    (ne_top_of_le_ne_top (lintegral_uegH_tpair_ne_top hc hs) ?_)
  exact lintegral_mono' (Measure.le_sum (fun n => (Γ n).pair) n) le_rfl

/-- `eq:bounded_density_sector` before the optimization over `s`. -/
lemma ExchangeBound.ueg_pre {ħ : ℝ} (hex : Γ.ExchangeBound ħ coul 1) (h1 : Γ.tot = 1)
    (h2 : Γ.dens univ ≠ ∞) (hc : Γ.cost coul ≠ ∞) {R : ℝ} (hR : 0 < R)
    (hρ : Γ.dens ≤ ENNReal.ofReal (R ^ 3 / (16 * Real.pi)) • volume) {n : ℕ} (hn : n ∈ Γ.supp)
    {s : ℝ} (hs : 0 < s) :
    (∑' K : ℕ, (K * (K - 1 : ℕ) : ℝ≥0∞) * (Γ K).trace) ≠ ∞ ∧
    (n : ℝ) * (n - 1) + (∑' K : ℕ, (K * (K - 1 : ℕ) : ℝ≥0∞) * (Γ K).trace).toReal
      ≤ 2 * (n * (Γ.dens univ).toReal)
        + s * (3 * R * (n + (Γ.dens univ).toReal)) + 2 * ħ ^ 2 * (n + (Γ.dens univ).toReal) / s := by
  have hP0 : 0 ≤ (Γ.dens univ).toReal := ENNReal.toReal_nonneg
  have h := ueg_aux (by finiteness) (lintegral_uegH_npair_ne_top hc hs hn)
    (lintegral_uegH_tpair_ne_top hc hs) (by finiteness) (by finiteness) (by finiteness)
    (hex.ueg_averaged h1 hn hs) (uegH_both h1 hR hρ hn hs)
  refine ⟨h.1, ?_⟩
  have h3 := h.2
  rw [natCast_mul_pred, ENNReal.toReal_ofReal (mul_pred_nonneg n), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) h2, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h3
  refine h3.trans (le_of_eq ?_)
  field_simp
  ring

/-- The number `A` of `thm:bounded_density_fluctuations`. -/
noncomputable def uegA (ħ ρb : ℝ) : ℝ := 1 + 2 * √6 * ħ * (16 * Real.pi * ρb) ^ (1 / 6 : ℝ)

lemma uegA_one_le {ħ ρb : ℝ} (hħ : 0 ≤ ħ) (hρ : 0 ≤ ρb) : 1 ≤ uegA ħ ρb := by
  have := Real.pi_pos
  unfold uegA
  have : 0 ≤ 2 * √6 * ħ * (16 * Real.pi * ρb) ^ (1 / 6 : ℝ) := by positivity
  linarith

/-- **`thm:bounded_density_fluctuations`**, for any state which satisfies the exchange inequality:
the inequality `eq:bounded_density_sector`. -/
theorem ExchangeBound.bounded_density_sector {ħ : ℝ} (hħ : 0 ≤ ħ) (hex : Γ.ExchangeBound ħ coul 1)
    (h1 : Γ.tot = 1) (h2 : Γ.dens univ ≠ ∞) (hc : Γ.cost coul ≠ ∞) {ρb : ℝ} (hρb : 0 < ρb)
    (hρ : Γ.dens ≤ ENNReal.ofReal ρb • volume) :
    Summable (fun k : ℕ => (Γ k).trace.toReal * ((k : ℝ) - (Γ.dens univ).toReal) ^ 2) ∧
    ∀ n ∈ Γ.supp, ((n : ℝ) - (Γ.dens univ).toReal) ^ 2
        + ∑' k : ℕ, (Γ k).trace.toReal * ((k : ℝ) - (Γ.dens univ).toReal) ^ 2
      ≤ uegA ħ ρb * (n + (Γ.dens univ).toReal) := by
  have hpi := Real.pi_pos
  set Q := ∑' n : ℕ, (n * (n - 1 : ℕ) : ℝ≥0∞) * (Γ n).trace with hQ
  set P := (Γ.dens univ).toReal with hP
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  set R : ℝ := (16 * Real.pi * ρb) ^ (1 / 3 : ℝ) with hR
  have hR0 : 0 < R := by positivity
  have hR3 : R ^ 3 = 16 * Real.pi * ρb := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hρ' : Γ.dens ≤ ENNReal.ofReal (R ^ 3 / (16 * Real.pi)) • volume := by
    rw [hR3, show 16 * Real.pi * ρb / (16 * Real.pi) = ρb by field_simp]; exact hρ
  obtain ⟨n₀, hn₀⟩ : ∃ n, n ∈ Γ.supp := by
    by_contra h
    push Not at h
    have : Γ.tot = 0 := by
      unfold tot
      rw [tsum_eq_zero_iff]
      exact fun n => by simpa [mem_supp] using h n
    rw [h1] at this; exact one_ne_zero this
  have hQt : Q ≠ ∞ := (hex.ueg_pre h1 h2 hc hR0 hρ' hn₀ one_pos).1
  have hsQ : HasSum (fun n : ℕ => (n : ℝ) * (n - 1) * (Γ n).trace.toReal) Q.toReal := by
    have h6 := ENNReal.hasSum_toReal
      (f := fun n : ℕ => (n * (n - 1 : ℕ) : ℝ≥0∞) * (Γ n).trace) hQt
    rw [← ENNReal.tsum_toReal_eq fun n => ENNReal.mul_ne_top (by finiteness)
      (Γ n).trace_ne_top] at h6
    refine h6.congr_fun fun n => ?_
    rw [ENNReal.toReal_mul, natCast_mul_pred, ENNReal.toReal_ofReal (mul_pred_nonneg n)]
  have hsV : HasSum (fun n : ℕ => (Γ n).trace.toReal * ((n : ℝ) - P) ^ 2)
      (Q.toReal + (1 - 2 * P) * P + P ^ 2 * 1) := by
    refine ((hsQ.add ((hasSum_number h2).mul_left (1 - 2 * P))).add
      ((hasSum_trace h1).mul_left (P ^ 2))).congr_fun fun n => ?_
    ring
  refine ⟨hsV.summable, fun n hn => ?_⟩
  rw [hsV.tsum_eq]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (n : ℝ) * (n - 1) + Q.toReal - 2 * (n * P)
      ≤ 2 * √((3 * R * (n + P)) * (2 * ħ ^ 2 * (n + P))) :=
    le_two_sqrt_of_forall (by positivity) (by positivity) fun s hs => by
      have := (hex.ueg_pre h1 h2 hc hR0 hρ' hn hs).2
      linarith
  have hR6 : √R = (16 * Real.pi * ρb) ^ (1 / 6 : ℝ) := by
    rw [hR, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
  have h4 : √((3 * R * (n + P)) * (2 * ħ ^ 2 * (n + P)))
      = √6 * ħ * (16 * Real.pi * ρb) ^ (1 / 6 : ℝ) * (n + P) := by
    rw [← hR6, show (3 * R * (n + P)) * (2 * ħ ^ 2 * (n + P)) = 6 * R * (ħ * (n + P)) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num)]
    ring
  rw [h4] at h3
  unfold uegA
  nlinarith

end GC

end GCOT
