import GCOT.BosonExcess

/-!
# The excess and the number of particles (`eq:exc_sectors` in an earlier version of the paper)

The excess of `Γ` is the sum of the excesses of its components `Γ_n`, plus a term which measures the information on the
number of particles gained by observing one particle at `x`:
`ρ Θ_Γ = ρ ∑ Θ_n + ∑_{n<m} |√ρ_n ∇√ρ_m - √ρ_m ∇√ρ_n|²`. Here the components are not normalized.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### The Lagrange identity for series -/

/-- A symmetric series. -/
lemma tsum_symm_pairs {W : ℕ × ℕ → ℝ≥0∞} (h1 : ∀ n, W (n, n) = 0) (h2 : ∀ n m, W (n, m) = W (m, n)) :
    ∑' p, W p = 2 * ∑' p : ℕ × ℕ, if p.1 < p.2 then W p else 0 := by
  have e1 : ∀ p : ℕ × ℕ, W p = (if p.1 < p.2 then W p else 0) + (if p.2 < p.1 then W p else 0) := by
    rintro ⟨n, m⟩
    rcases lt_trichotomy n m with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [h1]
    · simp [h, h.not_gt]
  have e2 : ∑' p : ℕ × ℕ, (if p.2 < p.1 then W p else 0) = ∑' p : ℕ × ℕ, if p.1 < p.2 then W p else 0 := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    refine tsum_congr fun p => ?_
    obtain ⟨n, m⟩ := p
    show (if n < m then W (m, n) else 0) = if n < m then W (n, m) else 0
    rw [h2 m n]
  rw [tsum_congr e1, tsum_add, e2, two_mul]

set_option maxHeartbeats 1600000 in
/-- **The Lagrange identity.** -/
lemma lagrange {a b : ℕ → ℝ} {β : ℝ} (ha : Summable fun n => a n ^ 2) (hb : Summable fun n => b n ^ 2)
    (h : ∑' n, a n * b n = β * ∑' n, a n ^ 2) :
    (∑' n, ENNReal.ofReal (a n ^ 2)) * ∑' n, ENNReal.ofReal ((b n - β * a n) ^ 2)
      = ∑' p : ℕ × ℕ, if p.1 < p.2 then ENNReal.ofReal ((a p.1 * b p.2 - a p.2 * b p.1) ^ 2) else 0 := by
  set e : ℕ → ℝ := fun n => b n - β * a n with he
  have hab : Summable fun n => a n * b n := by
    refine Summable.of_norm_bounded (ha.add hb) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (a n), sq_abs (b n), sq_nonneg (|a n| - |b n|), abs_nonneg (a n), abs_nonneg (b n)]
  have hae : Summable fun n => a n * e n := by
    refine (hab.sub (ha.mul_left β)).congr fun n => ?_
    rw [he]; ring
  have hae0 : ∑' n, a n * e n = 0 := by
    have : ∀ n, a n * e n = a n * b n - β * a n ^ 2 := fun n => by rw [he]; ring
    rw [tsum_congr this, hab.tsum_sub (ha.mul_left β), tsum_mul_left, h, sub_self]
  have he2 : Summable fun n => e n ^ 2 := by
    refine ((hb.add (ha.mul_left (β ^ 2))).sub (hab.mul_left (2 * β))).congr fun n => ?_
    rw [he]; ring
  have n1 : ∀ n, 0 ≤ a n ^ 2 := fun n => sq_nonneg _
  have n2 : ∀ n, 0 ≤ e n ^ 2 := fun n => sq_nonneg _
  -- the products
  have s1 : Summable fun p : ℕ × ℕ => a p.1 ^ 2 * e p.2 ^ 2 := ha.mul_of_nonneg he2 n1 n2
  have s2 : Summable fun p : ℕ × ℕ => e p.1 ^ 2 * a p.2 ^ 2 := he2.mul_of_nonneg ha n2 n1
  have s3 : Summable fun p : ℕ × ℕ => (a p.1 * e p.1) * (a p.2 * e p.2) :=
    summable_mul_of_summable_norm hae.norm hae.norm
  have t1 : ∑' p : ℕ × ℕ, a p.1 ^ 2 * e p.2 ^ 2 = (∑' n, a n ^ 2) * ∑' n, e n ^ 2 :=
    (ha.tsum_mul_tsum he2 s1).symm
  have t2 : ∑' p : ℕ × ℕ, e p.1 ^ 2 * a p.2 ^ 2 = (∑' n, a n ^ 2) * ∑' n, e n ^ 2 := by
    rw [mul_comm]; exact (he2.tsum_mul_tsum ha s2).symm
  have t3 : ∑' p : ℕ × ℕ, (a p.1 * e p.1) * (a p.2 * e p.2) = 0 := by
    rw [← hae.tsum_mul_tsum hae s3, hae0, zero_mul]
  have hW : ∀ p : ℕ × ℕ, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2
      = a p.1 ^ 2 * e p.2 ^ 2 + e p.1 ^ 2 * a p.2 ^ 2 - 2 * ((a p.1 * e p.1) * (a p.2 * e p.2)) := fun p => by
    rw [he]; ring
  have sW : Summable fun p : ℕ × ℕ => (a p.1 * b p.2 - a p.2 * b p.1) ^ 2 := by
    simp_rw [hW]; exact (s1.add s2).sub (s3.mul_left 2)
  have tW : ∑' p : ℕ × ℕ, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2 = 2 * ((∑' n, a n ^ 2) * ∑' n, e n ^ 2) := by
    simp_rw [hW]
    rw [(s1.add s2).tsum_sub (s3.mul_left 2), s1.tsum_add s2, tsum_mul_left, t1, t2, t3]; ring
  have h5 := tsum_symm_pairs (W := fun p : ℕ × ℕ => ENNReal.ofReal ((a p.1 * b p.2 - a p.2 * b p.1) ^ 2))
    (fun n => by simp) (fun n m => by dsimp only; congr 1; ring)
  have h6 : (2 : ℝ≥0∞) * ((∑' n, ENNReal.ofReal (a n ^ 2)) * ∑' n, ENNReal.ofReal (e n ^ 2))
      = ∑' p : ℕ × ℕ, ENNReal.ofReal ((a p.1 * b p.2 - a p.2 * b p.1) ^ 2) := by
    have h0 : 0 ≤ ∑' n, a n ^ 2 := tsum_nonneg n1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => sq_nonneg _) sW, tW, ← ENNReal.ofReal_tsum_of_nonneg n1 ha,
      ← ENNReal.ofReal_tsum_of_nonneg n2 he2, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul h0, ENNReal.ofReal_ofNat]
  rw [← h6] at h5
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h5

/-! ### The decomposition of the excess -/

variable {d q : ℕ} {s : Stat} (Γ : GC d q s)

/-- The state having the single component `Γ_n`. -/
noncomputable def GC.sec (n : ℕ) : GC d q s := GC.single n (Γ n)

lemma GC.sec_kinetic (n : ℕ) : (Γ.sec n).kinetic = (Γ n).kinetic := by
  unfold GC.sec GC.kinetic
  rw [tsum_eq_single n fun m hm => by rw [GC.single_ne hm]; simp, GC.single_same]

lemma GC.sec_dens (n : ℕ) : (Γ.sec n).dens = (Γ n).dens := GC.dens_single n _

/-- The part of the integral of `φ τ` due to one component. -/
noncomputable def Comp.tauInt {n : ℕ} (φ : X d → ℝ≥0∞) (C : Comp d q s n) : ℝ≥0∞ :=
  ∑ i, ∑ c, ∫⁻ z, φ (z.2 i).1 * ‖((partFlow d q (Fin n) i (coord c)).prodRight C.μ).deriv C.ψ z‖ₑ ^ 2
    ∂(C.μ.prod (confMeas d q (Fin n)))

lemma Comp.tauInt_zero {n : ℕ} (φ : X d → ℝ≥0∞) : (Comp.zero d q s n).tauInt φ = 0 := by
  unfold Comp.tauInt
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun c _ => ?_
  have hr : ((partFlow d q (Fin n) i (coord c)).prodRight (Comp.zero d q s n).μ).Reg (Comp.zero d q s n).ψ := by
    refine ⟨(Comp.zero d q s n).meas, (Comp.zero d q s n).fin, ?_⟩
    have : (Comp.zero d q s n).kinetic = 0 := by simp
    unfold Comp.kinetic kin at this
    have h1 := (Finset.sum_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 this) i (Finset.mem_univ _))) c (Finset.mem_univ _)
    rw [show ((partFlow d q (Fin n) i (coord c)).prodRight (Comp.zero d q s n).μ).energy (Comp.zero d q s n).ψ = 0
      from h1]
    simp
  rw [← lintegral_zero (μ := (Comp.zero d q s n).μ.prod (confMeas d q (Fin n)))]
  refine lintegral_congr_ae ?_
  filter_upwards [hr.deriv_eq_zero] with z hz
  rw [hz rfl]; simp

section fin

variable (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞)
include hk hd

lemma GC.sec_kinetic_ne_top (n : ℕ) : (Γ.sec n).kinetic ≠ ∞ := by
  rw [Γ.sec_kinetic]
  exact ne_top_of_le_ne_top hk (le_tsum (fun n => (Γ n).kinetic) n)

lemma GC.sec_dens_ne_top (n : ℕ) : (Γ.sec n).dens univ ≠ ∞ := by
  rw [Γ.sec_dens]
  exact ne_top_of_le_ne_top hd (Measure.le_iff'.1 (Measure.le_sum (fun n => (Γ n).dens) n) _)

/-- The kinetic energy density is the sum of those of the components. -/
lemma GC.tau_sectors : Γ.tau =ᵐ[volume] fun x => ∑' n, (Γ.sec n).tau x := by
  refine ae_eq_of_lintegral_mul Γ.measurable_tau (Measurable.tsum fun n => (Γ.sec n).measurable_tau)
    (by rw [Γ.lintegral_tau hk hd]; exact hk) fun φ hφ => ?_
  have h1 := Γ.lintegral_tau_mul hk hd hφ
  have h2 : ∀ n, ∫⁻ x, φ x * (Γ.sec n).tau x = (Γ n).tauInt φ := by
    intro n
    rw [(Γ.sec n).lintegral_tau_mul (Γ.sec_kinetic_ne_top hk hd n) (Γ.sec_dens_ne_top hk hd n) hφ]
    show ∑' m, (GC.single n (Γ n) m).tauInt φ = _
    rw [tsum_eq_single n fun m hm => by rw [GC.single_ne hm, Comp.tauInt_zero], GC.single_same]
  refine h1.trans ?_
  simp_rw [← ENNReal.tsum_mul_left]
  have hm : ∀ n, AEMeasurable (fun x => φ x * (Γ.sec n).tau x) volume := fun n =>
    (hφ.mul (Γ.sec n).measurable_tau).aemeasurable
  rw [lintegral_tsum hm]
  exact tsum_congr fun n => (h2 n).symm

/-- The function `(n, x) ↦ √ρ_n(x)`. -/
noncomputable def GC.secV (Γ : GC d q s) (z : ℕ × X d) : ℝ := (Γ.sec z.1).sqrtD z.2

omit hk hd in
lemma GC.measurable_secV : Measurable Γ.secV :=
  measurable_from_prod_countable_right fun n => (Γ.sec n).measurable_sqrtD

lemma GC.secV_sq : ∀ᵐ x, ∑' n, ENNReal.ofReal ((Γ.sec n).sqrtD x ^ 2) = ENNReal.ofReal (Γ.sqrtD x ^ 2) := by
  have hm : ∀ n, Measurable fun x => ENNReal.ofReal ((Γ.sec n).sqrtD x ^ 2) := fun n => by
    have := (Γ.sec n).measurable_sqrtD; fun_prop
  have hm' : Measurable fun x => ENNReal.ofReal (Γ.sqrtD x ^ 2) := by have := Γ.measurable_sqrtD; fun_prop
  refine ((withDensity_eq_iff hm'.aemeasurable (Measurable.tsum hm).aemeasurable ?_).1 ?_).symm
  · simp_rw [← Flow.enorm_real_sq]; exact (Γ.sqrtDens hk hd).sq
  · have e : (fun x => ∑' n, ENNReal.ofReal ((Γ.sec n).sqrtD x ^ 2))
        = ∑' n, fun x => ENNReal.ofReal ((Γ.sec n).sqrtD x ^ 2) := by
      ext1 x
      exact (Pi.tsum_apply (f := fun n x => ENNReal.ofReal ((Γ.sec n).sqrtD x ^ 2))
        (Pi.summable.2 fun _ => CompleteLattice.summable)).symm
    rw [← Γ.dens_eq hd, e, withDensity_tsum hm]
    unfold GC.dens
    congr 1
    ext1 n
    rw [← (Γ.sec n).dens_eq (Γ.sec_dens_ne_top hk hd n), Γ.sec_dens]

lemma GC.reg_secV (c : Fin d) : ((trFlow d (coord c)).prodRight (Measure.count : Measure ℕ)).Reg Γ.secV := by
  refine ⟨Γ.measurable_secV, ?_, ?_⟩
  · have hm : Measurable fun z => ‖Γ.secV z‖ₑ ^ 2 := Γ.measurable_secV.eNorm.pow_const 2
    rw [lintegral_prod _ hm.aemeasurable, lintegral_count]
    have : ∀ n, ∫⁻ x, ‖Γ.secV (n, x)‖ₑ ^ 2 = (Γ n).dens univ := by
      intro n
      rw [← Γ.sec_dens, (Γ.sec n).dens_eq (Γ.sec_dens_ne_top hk hd n), withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
      exact lintegral_congr fun x => Flow.enorm_real_sq _
    rw [tsum_congr this, ← Measure.sum_apply _ MeasurableSet.univ]
    exact hd
  · rw [← Flow.lintegral_energy_slice _ Γ.measurable_secV, lintegral_count]
    refine ne_top_of_le_ne_top hk (tsum_le_tsum fun n => ?_)
    rw [← Γ.sec_kinetic]
    refine le_trans ?_ ((Γ.sec n).weiz_le (Γ.sec_kinetic_ne_top hk hd n) (Γ.sec_dens_ne_top hk hd n))
    unfold weiz
    exact Finset.single_le_sum (f := fun c => (trFlow d (coord c)).energy (Γ.sec n).sqrtD) (fun _ _ => zero_le)
      (Finset.mem_univ c)

/-- The sum of the squares of the derivatives. -/
lemma GC.secV_deriv (c : Fin d) : ∀ᵐ x,
    (Summable fun n => (Γ.sec n).sqrtD x * (trFlow d (coord c)).deriv (Γ.sec n).sqrtD x) ∧
    Γ.sqrtD x * (trFlow d (coord c)).deriv Γ.sqrtD x
      = ∑' n, (Γ.sec n).sqrtD x * (trFlow d (coord c)).deriv (Γ.sec n).sqrtD x ∧
    ∑' n, ‖(trFlow d (coord c)).deriv (Γ.sec n).sqrtD x‖ₑ ^ 2
      = ∑' n, ‖(trFlow d (coord c)).deriv (Γ.sec n).sqrtD x - Γ.logD c x * (Γ.sec n).sqrtD x‖ₑ ^ 2
        + ‖(trFlow d (coord c)).deriv Γ.sqrtD x‖ₑ ^ 2 := by
  have hr := Γ.reg_secV hk hd c
  have h1 := hr.marg_deriv (Measure.count : Measure ℕ)
  have h2 := Measure.ae_count_iff.1 (hr.slice (Measure.count : Measure ℕ))
  have h2' := ae_all_iff.2 fun n => (h2 n).2
  have h3 : Flow.marg (Measure.count : Measure ℕ) Γ.secV =ᵐ[volume] Γ.sqrtD := by
    filter_upwards [Γ.secV_sq hk hd] with x hx
    unfold Flow.marg
    rw [lintegral_count]
    have : ∑' n, ‖Γ.secV (n, x)‖ₑ ^ 2 = ENNReal.ofReal (Γ.sqrtD x ^ 2) := by
      rw [← hx]; exact tsum_congr fun n => Flow.enorm_real_sq _
    rw [this, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (Γ.sqrtD_nonneg x)]
  have h4 := (hr.marg (Measure.count : Measure ℕ)).deriv_congr Γ.measurable_sqrtD h3
  filter_upwards [h1, h2', h3, h4] with x a1 a2 a3 a4
  obtain ⟨b1, b2, b3⟩ := a1
  rw [a3, a4] at b2 b3
  simp_rw [a2] at b1 b2 b3
  rw [integrable_count_iff] at b1
  rw [lintegral_count, lintegral_count] at b3
  have e : ∀ n, ⟪Γ.secV (n, x), (trFlow d (coord c)).deriv (fun z => Γ.secV (n, z)) x⟫_ℝ
      = (Γ.sec n).sqrtD x * (trFlow d (coord c)).deriv (Γ.sec n).sqrtD x := fun n => by
    rw [RCLike.inner_apply, mul_comm]; rfl
  simp_rw [e] at b1 b2
  refine ⟨b1.of_norm, ?_, b3⟩
  rw [b2, integral_countable (by rw [integrable_count_iff]; exact b1)]
  simp

/-- **The decomposition of the excess** (`eq:exc_sectors`), where the second term is written as the Fisher information
of the number of particles. -/
theorem GC.theta_sectors : ∀ᵐ x, Γ.theta x = ∑' n, (Γ.sec n).theta x
    + ∑ c, ∑' n, ‖(trFlow d (coord c)).deriv (Γ.sec n).sqrtD x - Γ.logD c x * (Γ.sec n).sqrtD x‖ₑ ^ 2 := by
  have h1 := Γ.tau_sectors hk hd
  have h2 := ae_all_iff.2 fun n => (Γ.sec n).tau_eq (Γ.sec_kinetic_ne_top hk hd n) (Γ.sec_dens_ne_top hk hd n)
  have h3 := ae_all_iff.2 fun c => Γ.secV_deriv hk hd c
  have h4 : ∀ᵐ x, ∑ c, ‖(trFlow d (coord c)).deriv Γ.sqrtD x‖ₑ ^ 2 ≠ ∞ :=
    ae_of_all _ fun x => ENNReal.sum_ne_top.2 fun c _ => ENNReal.pow_ne_top eNorm_ne_top
  filter_upwards [h1, h2, h3, h4, Γ.tau_eq hk hd] with x a1 a2 a3 a4 a5
  refine (ENNReal.add_left_inj a4).1 ?_
  rw [← a5, a1, tsum_congr a2, tsum_add, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib, Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  exact Finset.sum_congr rfl fun c _ => (a3 c).2.2

/-- **The decomposition of the excess** (`eq:exc_sectors`):
`ρ Θ_Γ = ρ ∑_n Θ_n + ∑_{n<m} |√ρ_n ∇√ρ_m - √ρ_m ∇√ρ_n|²`, with the unnormalized components. At the points where `ρ_n`
and `ρ_m` are positive, the last terms are `ρ_n ρ_m |∇ log(ρ_n / ρ_m)|² / 4`. -/
theorem GC.theta_sectors_pairs : ∀ᵐ x, ENNReal.ofReal (Γ.sqrtD x ^ 2) * Γ.theta x
    = ENNReal.ofReal (Γ.sqrtD x ^ 2) * ∑' n, (Γ.sec n).theta x
      + ∑ c, ∑' p : ℕ × ℕ, if p.1 < p.2 then
          ENNReal.ofReal (((Γ.sec p.1).sqrtD x * (trFlow d (coord c)).deriv (Γ.sec p.2).sqrtD x
            - (Γ.sec p.2).sqrtD x * (trFlow d (coord c)).deriv (Γ.sec p.1).sqrtD x) ^ 2) else 0 := by
  have h3 := ae_all_iff.2 fun c => Γ.secV_deriv hk hd c
  have h5 : ∀ᵐ x, Γ.tau x < ∞ := ae_lt_top Γ.measurable_tau (by rw [Γ.lintegral_tau hk hd]; exact hk)
  have h2 := ae_all_iff.2 fun n => (Γ.sec n).tau_eq (Γ.sec_kinetic_ne_top hk hd n) (Γ.sec_dens_ne_top hk hd n)
  filter_upwards [Γ.theta_sectors hk hd, h3, Γ.secV_sq hk hd, h5, h2, Γ.tau_sectors hk hd] with x a1 a2 a3 a4 a5 a6
  rw [a1, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  -- summability
  have sa : Summable fun n => (Γ.sec n).sqrtD x ^ 2 := by
    have : ∑' n, ENNReal.ofReal ((Γ.sec n).sqrtD x ^ 2) ≠ ∞ := by rw [a3]; exact ENNReal.ofReal_ne_top
    refine (ENNReal.summable_toReal this).congr fun n => ENNReal.toReal_ofReal (sq_nonneg _)
  have ta : ∑' n, (Γ.sec n).sqrtD x ^ 2 = Γ.sqrtD x ^ 2 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) sa] at a3
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun n => sq_nonneg _) (sq_nonneg _)).1 a3
  have sb : Summable fun n => (trFlow d (coord c)).deriv (Γ.sec n).sqrtD x ^ 2 := by
    have : ∑' n, ENNReal.ofReal ((trFlow d (coord c)).deriv (Γ.sec n).sqrtD x ^ 2) ≠ ∞ := by
      rw [a6] at a4
      refine ne_top_of_le_ne_top a4.ne (tsum_le_tsum fun n => ?_)
      dsimp only
      rw [a5 n, ← Flow.enorm_real_sq]
      exact (Finset.single_le_sum (f := fun c => ‖(trFlow d (coord c)).deriv (Γ.sec n).sqrtD x‖ₑ ^ 2)
        (fun _ _ => zero_le) (Finset.mem_univ c)).trans le_add_self
    refine (ENNReal.summable_toReal this).congr fun n => ENNReal.toReal_ofReal (sq_nonneg _)
  by_cases h0 : Γ.sqrtD x = 0
  · -- all the components vanish
    have hz : ∀ n, (Γ.sec n).sqrtD x = 0 := by
      rw [h0] at ta
      intro n
      have := (hasSum_zero_iff_of_nonneg fun n => sq_nonneg ((Γ.sec n).sqrtD x)).1 (by
        have := sa.hasSum; rw [ta] at this; simpa using this)
      simpa using congrFun this n
    simp [h0, hz]
  · have hl := lagrange (β := Γ.logD c x) sa sb (by
      rw [← (a2 c).2.1, ta]
      unfold GC.logD
      field_simp)
    rw [a3] at hl
    rw [← hl]
    congr 1
    exact tsum_congr fun n => Flow.enorm_real_sq _

end fin

end GCOT
