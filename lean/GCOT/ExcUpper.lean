import GCOT.ExcDiagonal
import GCOT.Sectors

/-!
# The upper bound on the excess: the sectors and the whole state (`thm:exc_diagonal`)

The bound proved in finitely many sectors gives the bound for one sector, and letting the set of sectors increase it gives the
bound for the state itself. The corollaries `eq:exc_per_particle` and `eq:exc_speed` follow.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

lemma Comp.smul_one' {n : ℕ} (C : Comp d q s n) : C.smul 1 = C := by
  cases C
  unfold Comp.smul
  congr 1
  ext1 z
  simp

/-! ### The excess in finitely many sectors -/

section res

variable (Γ : GC d q s) (S : Finset ℕ)

lemma GC.res_mem {n : ℕ} (hn : n ∈ S) : Γ.res S n = Γ n := by
  show (Γ n).smul (if n ∈ S then 1 else 0) = Γ n
  rw [ite_eq_left hn, Comp.smul_one']

lemma GC.sec_res_mem {n : ℕ} (hn : n ∈ S) : (Γ.res S).sec n = Γ.sec n := by
  unfold GC.sec; rw [Γ.res_mem S hn]

variable (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞)
include hk hd

/-- A state with density zero. -/
lemma GC.sqrtD_zero_of_dens (h0 : Γ.dens = 0) :
    (∀ᵐ x, Γ.sqrtD x = 0) ∧ (∀ c, ∀ᵐ x, (trFlow d (coord c)).deriv Γ.sqrtD x = 0) ∧ ∀ᵐ x, Γ.theta x = 0 := by
  have h1 : ∀ᵐ x, Γ.sqrtD x = 0 := by
    have h2 := Γ.dens_eq hd
    rw [h0, eq_comm, withDensity_eq_zero_iff (by have := Γ.measurable_sqrtD; fun_prop)] at h2
    filter_upwards [h2] with x hx
    have h3 : Γ.sqrtD x ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hx
    nlinarith [sq_nonneg (Γ.sqrtD x)]
  refine ⟨h1, fun c => ?_, ?_⟩
  · filter_upwards [h1, (Γ.reg_sqrtD hk hd c).deriv_eq_zero] with x a1 a2 using a2 a1
  · filter_upwards [h1, Γ.theta_zero hk hd] with x a1 a2 using a2 a1

lemma GC.sec_res_notMem {n : ℕ} (hn : n ∉ S) : (∀ᵐ x, ((Γ.res S).sec n).sqrtD x = 0) ∧
    (∀ c, ∀ᵐ x, (trFlow d (coord c)).deriv ((Γ.res S).sec n).sqrtD x = 0) ∧ ∀ᵐ x, ((Γ.res S).sec n).theta x = 0 := by
  have h1 := Γ.res_kinetic_ne_top S hk
  have h2 := Γ.res_dens_ne_top S hd
  refine GC.sqrtD_zero_of_dens _ ((Γ.res S).sec_kinetic_ne_top h1 h2 n) ((Γ.res S).sec_dens_ne_top h1 h2 n) ?_
  rw [(Γ.res S).sec_dens]
  have : (Γ.res S n).dens = (if n ∈ S then 1 else 0 : ℝ≥0) • (Γ n).dens := Comp.dens_smul _ _
  rw [this, ite_eq_right hn, zero_smul]

/-- The square of the Lagrange term of the sectors `n < m`. -/
noncomputable def GC.lagT (Γ : GC d q s) (c : Fin d) (p : ℕ × ℕ) (x : X d) : ℝ≥0∞ :=
  ENNReal.ofReal (((Γ.sec p.1).sqrtD x * (trFlow d (coord c)).deriv (Γ.sec p.2).sqrtD x
    - (Γ.sec p.2).sqrtD x * (trFlow d (coord c)).deriv (Γ.sec p.1).sqrtD x) ^ 2)

/-- The sector decomposition for a part of the state. -/
lemma GC.theta_res : ∀ᵐ x, ENNReal.ofReal ((Γ.res S).sqrtD x ^ 2) * (Γ.res S).theta x
    = ENNReal.ofReal ((Γ.res S).sqrtD x ^ 2) * ∑ n ∈ S, (Γ.sec n).theta x
      + ∑ c, ∑' p : ℕ × ℕ, if p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S then Γ.lagT c p x else 0 := by
  have h1 := (Γ.res S).theta_sectors_pairs (Γ.res_kinetic_ne_top S hk) (Γ.res_dens_ne_top S hd)
  have h2 : ∀ᵐ x, ∀ n, n ∉ S → ((Γ.res S).sec n).sqrtD x = 0 ∧
      (∀ c, (trFlow d (coord c)).deriv ((Γ.res S).sec n).sqrtD x = 0) ∧ ((Γ.res S).sec n).theta x = 0 := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : n ∈ S
    · exact ae_of_all _ fun x h => absurd hn h
    · obtain ⟨a1, a2, a3⟩ := Γ.sec_res_notMem S hk hd hn
      filter_upwards [a1, ae_all_iff.2 a2, a3] with x b1 b2 b3 _ using ⟨b1, b2, b3⟩
  filter_upwards [h1, h2] with x a1 a2
  rw [a1]
  congr 1
  · congr 1
    rw [tsum_eq_sum (s := S) fun n hn => (a2 n hn).2.2]
    exact Finset.sum_congr rfl fun n hn => by rw [Γ.sec_res_mem S hn]
  · refine Finset.sum_congr rfl fun c _ => tsum_congr fun p => ?_
    by_cases hp : p.1 < p.2
    · by_cases hp1 : p.1 ∈ S
      · by_cases hp2 : p.2 ∈ S
        · rw [ite_eq_left hp, ite_eq_left ⟨hp, hp1, hp2⟩, Γ.sec_res_mem S hp1, Γ.sec_res_mem S hp2]; rfl
        · rw [ite_eq_left hp, ite_eq_right (fun h => hp2 h.2.2), (a2 _ hp2).1, (a2 _ hp2).2.1 c]; simp
      · rw [ite_eq_left hp, ite_eq_right (fun h => hp1 h.2.1), (a2 _ hp1).1, (a2 _ hp1).2.1 c]; simp
    · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.1)]

/-- The excess of the part of the state in one sector. -/
lemma GC.theta_res_single (N : ℕ) : ∀ᵐ x, (Γ.res {N}).theta x = (Γ.sec N).theta x := by
  have h1 := Γ.res_kinetic_ne_top {N} hk
  have h2 := Γ.res_dens_ne_top {N} hd
  have hdd : (Γ.res {N}).dens = (Γ.sec N).dens := by
    refine Comp.measure_ext_lintegral fun φ _ => ?_
    rw [Γ.lintegral_res_dens, Γ.sec_dens]; simp
  have hsq : ∀ᵐ x, ENNReal.ofReal ((Γ.res {N}).sqrtD x ^ 2) = ENNReal.ofReal ((Γ.sec N).sqrtD x ^ 2) := by
    have e1 := (Γ.res {N}).dens_eq h2
    have e2 := (Γ.sec N).dens_eq (Γ.sec_dens_ne_top hk hd N)
    rw [hdd, e2] at e1
    refine ((withDensity_eq_iff (by have := (Γ.sec N).measurable_sqrtD; fun_prop)
      (by have := (Γ.res {N}).measurable_sqrtD; fun_prop) ?_).1 e1).symm
    simp_rw [← Flow.enorm_real_sq]
    exact ((Γ.sec N).sqrtDens (Γ.sec_kinetic_ne_top hk hd N) (Γ.sec_dens_ne_top hk hd N)).sq
  filter_upwards [Γ.theta_res {N} hk hd, hsq, (Γ.res {N}).theta_zero h1 h2,
    (Γ.sec N).theta_zero (Γ.sec_kinetic_ne_top hk hd N) (Γ.sec_dens_ne_top hk hd N)] with x a1 a2 a3 a4
  by_cases h0 : (Γ.res {N}).sqrtD x = 0
  · have h0' : (Γ.sec N).sqrtD x = 0 := by
      rw [h0] at a2
      have h3 : (Γ.sec N).sqrtD x ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 (by rw [← a2]; simp)
      nlinarith [sq_nonneg ((Γ.sec N).sqrtD x)]
    rw [a3 h0, a4 h0']
  · have e : ∑ c, ∑' p : ℕ × ℕ, (if p.1 < p.2 ∧ p.1 ∈ ({N} : Finset ℕ) ∧ p.2 ∈ ({N} : Finset ℕ) then Γ.lagT c p x else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ => (tsum_eq_zero_iff).2 fun p => ite_eq_right fun h => ?_
      have := Finset.mem_singleton.1 h.2.1
      have := Finset.mem_singleton.1 h.2.2
      omega
    rw [e, add_zero, Finset.sum_singleton] at a1
    refine (ENNReal.mul_right_inj ?_ ENNReal.ofReal_ne_top).1 a1
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity

/-- **Lower semicontinuity** when the set of sectors increases. -/
lemma GC.theta_le_liminf : ∀ᵐ x, Γ.theta x ≤ liminf (fun m => (Γ.res (Finset.range m)).theta x) atTop := by
  have h1 : ∀ᵐ x, ∀ m, ENNReal.ofReal ((Γ.res (Finset.range m)).sqrtD x ^ 2) * (Γ.res (Finset.range m)).theta x
      = ENNReal.ofReal ((Γ.res (Finset.range m)).sqrtD x ^ 2) * ∑ n ∈ Finset.range m, (Γ.sec n).theta x
      + ∑ c, ∑' p : ℕ × ℕ, if p.1 < p.2 ∧ p.1 ∈ Finset.range m ∧ p.2 ∈ Finset.range m then Γ.lagT c p x else 0 :=
    ae_all_iff.2 fun m => Γ.theta_res (Finset.range m) hk hd
  have h2 : ∀ᵐ x, ∀ m, ∑' n, ENNReal.ofReal (((Γ.res (Finset.range m)).sec n).sqrtD x ^ 2)
      = ENNReal.ofReal ((Γ.res (Finset.range m)).sqrtD x ^ 2) :=
    ae_all_iff.2 fun m => (Γ.res (Finset.range m)).secV_sq (Γ.res_kinetic_ne_top _ hk) (Γ.res_dens_ne_top _ hd)
  have h3 : ∀ᵐ x, ∀ m n, n ∉ Finset.range m → ((Γ.res (Finset.range m)).sec n).sqrtD x = 0 := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun n => ?_
    by_cases hn : n ∈ Finset.range m
    · exact ae_of_all _ fun x h => absurd hn h
    · filter_upwards [(Γ.sec_res_notMem _ hk hd hn).1] with x b1 _ using b1
  filter_upwards [h1, h2, h3, Γ.secV_sq hk hd, Γ.theta_sectors_pairs hk hd, Γ.theta_zero hk hd] with x a1 a2 a3 a4 a5 a6
  by_cases h0 : Γ.sqrtD x = 0
  · rw [a6 h0]; exact zero_le
  set R : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal ((Γ.res (Finset.range m)).sqrtD x ^ 2) with hR
  set R' := ENNReal.ofReal (Γ.sqrtD x ^ 2) with hR'
  have hR0 : R' ≠ 0 := by rw [hR', Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hRt : R' ≠ ∞ := ENNReal.ofReal_ne_top
  -- the densities
  have hRm : ∀ m, R m = ∑ n ∈ Finset.range m, ENNReal.ofReal ((Γ.sec n).sqrtD x ^ 2) := by
    intro m
    rw [hR]
    simp only
    rw [← a2 m, tsum_eq_sum (s := Finset.range m) fun n hn => by rw [a3 m n hn]; simp]
    exact Finset.sum_congr rfl fun n hn => by rw [Γ.sec_res_mem _ hn]
  have hRle : ∀ m, R m ≤ R' := fun m => by rw [hRm, ← a4]; exact sum_le_tsum _
  have hRlim : Tendsto R atTop (𝓝 R') := by
    have e : R = fun m => ∑ n ∈ Finset.range m, ENNReal.ofReal ((Γ.sec n).sqrtD x ^ 2) := funext hRm
    rw [e, ← a4]
    exact ENNReal.tendsto_nat_tsum _
  -- the sum over the sectors
  have hT1 : Tendsto (fun m => ∑ n ∈ Finset.range m, (Γ.sec n).theta x) atTop (𝓝 (∑' n, (Γ.sec n).theta x)) :=
    ENNReal.tendsto_nat_tsum _
  have hT2 : ∀ c, Tendsto (fun m => ∑' p : ℕ × ℕ, if p.1 < p.2 ∧ p.1 ∈ Finset.range m ∧ p.2 ∈ Finset.range m then
      Γ.lagT c p x else 0) atTop (𝓝 (∑' p : ℕ × ℕ, if p.1 < p.2 then Γ.lagT c p x else 0)) := by
    intro c
    have hmono : ∀ p : ℕ × ℕ, Monotone fun m : ℕ =>
        if p.1 < p.2 ∧ p.1 ∈ Finset.range m ∧ p.2 ∈ Finset.range m then Γ.lagT c p x else 0 := by
      intro p m m' hm
      simp only
      by_cases h : p.1 < p.2 ∧ p.1 ∈ Finset.range m ∧ p.2 ∈ Finset.range m
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, Finset.range_mono hm h.2.1, Finset.range_mono hm h.2.2⟩]
      · rw [ite_eq_right h]; exact zero_le
    have e : ∑' p : ℕ × ℕ, (if p.1 < p.2 then Γ.lagT c p x else 0)
        = ⨆ m, ∑' p : ℕ × ℕ, if p.1 < p.2 ∧ p.1 ∈ Finset.range m ∧ p.2 ∈ Finset.range m then Γ.lagT c p x else 0 := by
      rw [← tsum_iSup_of_monotone hmono]
      refine tsum_congr fun p => le_antisymm ?_ (iSup_le fun m => ?_)
      · by_cases hp : p.1 < p.2
        · refine le_iSup_of_le (max p.1 p.2 + 1) ?_
          rw [ite_eq_left hp, ite_eq_left ⟨hp, by simp, by simp⟩]
        · rw [ite_eq_right hp]; exact zero_le
      · by_cases h : p.1 < p.2 ∧ p.1 ∈ Finset.range m ∧ p.2 ∈ Finset.range m
        · rw [ite_eq_left h, ite_eq_left h.1]
        · rw [ite_eq_right h]; exact zero_le
    rw [e]
    exact tendsto_atTop_iSup fun m m' hm => tsum_le_tsum fun p => hmono p hm
  have hlim : R' * Γ.theta x ≤ liminf (fun m => R m * (Γ.res (Finset.range m)).theta x) atTop := by
    have e1 : ∀ m, R m * (Γ.res (Finset.range m)).theta x = R m * ∑ n ∈ Finset.range m, (Γ.sec n).theta x
        + ∑ c, ∑' p : ℕ × ℕ, if p.1 < p.2 ∧ p.1 ∈ Finset.range m ∧ p.2 ∈ Finset.range m then Γ.lagT c p x else 0 := a1
    simp_rw [e1]
    have e2 : R' * Γ.theta x = R' * ∑' n, (Γ.sec n).theta x + ∑ c, ∑' p : ℕ × ℕ, if p.1 < p.2 then Γ.lagT c p x else 0 := a5
    rw [e2]
    have t1 : Tendsto (fun m => R m * ∑ n ∈ Finset.range m, (Γ.sec n).theta x) atTop (𝓝 (R' * ∑' n, (Γ.sec n).theta x)) := by
      by_cases hz : ∑' n, (Γ.sec n).theta x = 0
      · have : ∀ m, ∑ n ∈ Finset.range m, (Γ.sec n).theta x = 0 := fun m =>
          le_antisymm ((sum_le_tsum _).trans hz.le) zero_le
        simp [this, hz]
      · exact ENNReal.Tendsto.mul hRlim (Or.inl hR0) hT1 (Or.inl hz)
    exact ((t1.add (tendsto_finsetSum _ fun c _ => hT2 c)).liminf_eq).ge
  have h4 : R' * Γ.theta x ≤ R' * liminf (fun m => (Γ.res (Finset.range m)).theta x) atTop := by
    refine hlim.trans ?_
    rw [← ENNReal.liminf_const_mul_of_ne_top hRt]
    exact liminf_le_liminf (Eventually.of_forall fun m => mul_le_mul_left (hRle m) _)
  exact (ENNReal.mul_le_mul_iff_right hR0 hRt).1 h4

end res

/-! ### The upper bound on the excess -/

/-- The excess `Θ_N` of the normalized component `Γ̂_N = Γ_N / Tr(Γ_N)`. -/
noncomputable def GC.thetaN (Γ : GC d q s) (N : ℕ) (x : X d) : ℝ≥0∞ := (Γ N).trace⁻¹ * (Γ.sec N).theta x

/-- The pair density `ρ⁽²⁾` of a state. -/
noncomputable def GC.pairS (Γ : GC d q s) : Measure (X d × X d) := Measure.sum fun n => (Γ n).pair

lemma enorm_zero_clm : ‖(0 : X d →L[ℝ] ℝ)‖ₑ ^ 2 = 0 := by
  rw [Flow.enorm_sq_eq_ofReal, norm_zero]; simp

section upper

variable [NeZero q] {ħ : ℝ} {w : X d → ℝ≥0∞} {Γ : GC d q s} {r κ : ℝ}

lemma gradSq_dens {f : X d → ℝ} (hf : BL f) {ν : Measure (X d)} (hν : ν ≪ volume) (A : ℝ≥0∞) (B : ℝ≥0∞) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) * B + A * gradSq f x ∂ν = ∫⁻ x, ENNReal.ofReal (f x ^ 2) * B + A * ‖fderiv ℝ f x‖ₑ ^ 2 ∂ν := by
  refine lintegral_congr_ae ?_
  filter_upwards [hν.ae_le (gradSq_ae_eq hf.1.choose_spec)] with x hx
  rw [hx]

/-- The bound in finitely many sectors, at a constant scale. -/
theorem exc_diagonal_res (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (h : Γ.IsMinimizer ħ w) (hr : 0 < r)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) {χ : X d → ℝ} (hχ : BL χ)
    (S : Finset ℕ) :
    ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, ENNReal.ofReal (χ x ^ 2) * (Γ.res S).theta x)
        + ∑ n ∈ S, ∫⁻ p, ENNReal.ofReal (χ p.1 ^ 2) * w (p.1 - p.2) ∂(Γ n).pair
      ≤ ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.Bdiag ħ w r κ (s.bC d) + ENNReal.ofReal (ħ ^ 2) * ‖fderiv ℝ χ x‖ₑ ^ 2
          ∂(Γ.res S).dens := by
  have hS : Γ.Scale (fun _ => r) r κ 0 := ⟨h.tot_eq, hr, fun _ => le_rfl, LipschitzWith.const r, hκ0, hκ, hρ⟩
  have key := hS.exc_diagonal hχ h.dens_fin hw (excBound_const hħ hw hwe h hr) S
  simp_rw [GC.diagB_const hr hκ] at key
  rw [gradSq_dens hχ (Γ.res_dens_ac S h.dens_fin)] at key
  exact key

/-- **Upper bound on the excess** (`thm:exc_diagonal`), for a component of the optimizer. -/
theorem exc_diagonal_sector (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (h : Γ.IsMinimizer ħ w) (hr : 0 < r)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) {χ : X d → ℝ} (hχ : BL χ)
    {N : ℕ} (hN : N ∈ Γ.supp) :
    ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.thetaN N x)
        + ∫⁻ p, ENNReal.ofReal (χ p.1 ^ 2) * w (p.1 - p.2) ∂(Γ.npair N)
      ≤ ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.Bdiag ħ w r κ (s.bC d) + ENNReal.ofReal (ħ ^ 2) * ‖fderiv ℝ χ x‖ₑ ^ 2
          ∂(Γ.ndens N) := by
  have hk := h.kinetic_ne_top hħ
  have key := exc_diagonal_res hħ hw hwe h hr hκ0 hκ hρ hχ {N}
  have e1 : ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * (Γ.res {N}).theta x = ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * (Γ.sec N).theta x :=
    lintegral_congr_ae (by filter_upwards [Γ.theta_res_single hk h.dens_fin N] with x hx; rw [hx])
  rw [e1, Finset.sum_singleton, Γ.lintegral_res_dens, Finset.sum_singleton] at key
  have hT : (Γ N).trace⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hN
  have e2 : ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.thetaN N x = (Γ N).trace⁻¹ * ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * (Γ.sec N).theta x := by
    rw [← lintegral_const_mul' _ _ hT]
    refine lintegral_congr fun x => ?_
    unfold GC.thetaN; ring
  unfold GC.npair GC.ndens
  rw [lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, e2]
  calc _ = (Γ N).trace⁻¹ * _ := by rw [mul_left_comm, ← mul_add]
    _ ≤ _ := mul_le_mul_right key _

/-- **Upper bound on the excess** (`thm:exc_diagonal`), for the optimizer. -/
theorem exc_diagonal (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (h : Γ.IsMinimizer ħ w) (hr : 0 < r)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) {χ : X d → ℝ} (hχ : BL χ) :
    ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.theta x)
        + ∫⁻ p, ENNReal.ofReal (χ p.1 ^ 2) * w (p.1 - p.2) ∂Γ.pairS
      ≤ ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.Bdiag ħ w r κ (s.bC d) + ENNReal.ofReal (ħ ^ 2) * ‖fderiv ℝ χ x‖ₑ ^ 2 ∂Γ.dens := by
  have hk := h.kinetic_ne_top hħ
  set Y := ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.Bdiag ħ w r κ (s.bC d) + ENNReal.ofReal (ħ ^ 2) * ‖fderiv ℝ χ x‖ₑ ^ 2 ∂Γ.dens
    with hY
  rcases eq_or_ne Y ∞ with hYt | hYt
  · rw [hYt]; exact le_top
  set E := ENNReal.ofReal (ħ ^ 2) with hE
  set a : ℕ → ℝ≥0∞ := fun m => E * ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * (Γ.res (Finset.range m)).theta x with ha
  set P : ℕ → ℝ≥0∞ := fun m => ∑ n ∈ Finset.range m, ∫⁻ p, ENNReal.ofReal (χ p.1 ^ 2) * w (p.1 - p.2) ∂(Γ n).pair with hP
  have key : ∀ m, a m + P m ≤ Y := fun m =>
    (exc_diagonal_res hħ hw hwe h hr hκ0 hκ hρ hχ (Finset.range m)).trans (lintegral_mono' (Γ.res_dens_le _) le_rfl)
  have hχm : Measurable fun x => ENNReal.ofReal (χ x ^ 2) := (hχ.continuous.measurable.pow_const 2).ennreal_ofReal
  have hPmono : Monotone P := fun m m' hm => Finset.sum_le_sum_of_subset (Finset.range_mono hm)
  have hPfin : ∀ m, P m ≠ ∞ := fun m => ne_top_of_le_ne_top hYt (le_add_self.trans (key m))
  have hfatou : E * (∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.theta x) ≤ liminf a atTop := by
    have h1 : ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.theta x
        ≤ ∫⁻ x, liminf (fun m => ENNReal.ofReal (χ x ^ 2) * (Γ.res (Finset.range m)).theta x) atTop := by
      refine lintegral_mono_ae ?_
      filter_upwards [Γ.theta_le_liminf hk h.dens_fin] with x hx
      rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
      exact mul_le_mul_right hx _
    have h2 := lintegral_liminf_le (μ := (volume : Measure (X d))) (u := atTop)
      (f := fun m x => ENNReal.ofReal (χ x ^ 2) * (Γ.res (Finset.range m)).theta x)
      fun m => hχm.mul (Γ.res (Finset.range m)).measurable_theta
    rw [ha, ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (h1.trans h2) _
  have hPs : ∫⁻ p, ENNReal.ofReal (χ p.1 ^ 2) * w (p.1 - p.2) ∂Γ.pairS = ⨆ m, P m := by
    unfold GC.pairS
    rw [lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat]
  rw [hPs, ENNReal.add_iSup]
  refine iSup_le fun m₀ => ?_
  have h3 : liminf a atTop ≤ Y - P m₀ := by
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨m, hm1, hm2⟩ := (hb.and (eventually_ge_atTop m₀)).exists
    refine hm1.trans (ENNReal.le_sub_of_add_le_right (hPfin m₀) ?_)
    exact (add_le_add le_rfl (hPmono hm2)).trans (key m)
  calc _ ≤ (Y - P m₀) + P m₀ := add_le_add (hfatou.trans h3) le_rfl
    _ = Y := tsub_add_cancel_of_le (le_add_self.trans (key m₀))

/-- **The excess per particle is uniformly bounded** (`eq:exc_per_particle`). -/
theorem exc_per_particle (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (h : Γ.IsMinimizer ħ w) (hr : 0 < r)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) {N : ℕ} (hN : N ∈ Γ.supp)
    (hN1 : 1 ≤ N) :
    (N : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, Γ.thetaN N x) + ∫⁻ p, w (p.1 - p.2) ∂(Γ.npair N))
      ≤ (Γ.dens Set.univ * supW w r + ENNReal.ofReal (2 * κ * ħ ^ 2 / r ^ 2)) / ENNReal.ofReal (1 - κ)
        + s.bC d * ENNReal.ofReal (ħ ^ 2 / r ^ 2) := by
  have key := exc_diagonal_sector hħ hw hwe h hr hκ0 hκ hρ (BL.const 1) hN
  have e : ∀ x : X d, ‖fderiv ℝ (fun _ : X d => (1 : ℝ)) x‖ₑ ^ 2 = 0 := fun x => by
    have : fderiv ℝ (fun _ : X d => (1 : ℝ)) x = 0 := by simp
    rw [this, enorm_zero_clm]
  simp only [one_pow, ENNReal.ofReal_one, one_mul, e, mul_zero, add_zero, lintegral_const] at key
  refine norm_aux (by exact_mod_cast (by omega : N ≠ 0)) (ENNReal.natCast_ne_top N) (key.trans (le_of_eq ?_))
  have : Γ.ndens N univ = N := by
    unfold GC.ndens
    rw [smul_apply, Comp.dens_univ, smul_eq_mul, mul_left_comm, ENNReal.inv_mul_cancel hN (Γ N).trace_ne_top, mul_one]
  rw [this]; rfl

/-- A cutoff: `1` on `B_R(z)`, `0` outside of `B_{2R}(z)`. -/
noncomputable def cutR (z : X d) (R : ℝ) (x : X d) : ℝ := max 0 (min 1 (2 - R⁻¹ * dist x z))

lemma cutR_lip (z : X d) {R : ℝ} (hR : 0 < R) : LipschitzWith (R⁻¹).toNNReal (cutR z R) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (inv_pos.2 hR).le, Real.dist_eq]
  have h1 : |cutR z R x - cutR z R y| ≤ |(2 - R⁻¹ * dist x z) - (2 - R⁻¹ * dist y z)| := by
    unfold cutR
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine h1.trans ?_
  have e : (2 - R⁻¹ * dist x z) - (2 - R⁻¹ * dist y z) = R⁻¹ * (dist y z - dist x z) := by ring
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hR)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hR).le
  rw [abs_sub_comm]
  exact abs_dist_sub_le x y z

lemma cutR_nonneg (z : X d) (R : ℝ) (x : X d) : 0 ≤ cutR z R x := le_max_left _ _

lemma cutR_le_one (z : X d) (R : ℝ) (x : X d) : cutR z R x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma cutR_one {z : X d} {R : ℝ} (hR : 0 < R) {x : X d} (hx : x ∈ Metric.ball z R) : cutR z R x = 1 := by
  have h1 : R⁻¹ * dist x z ≤ 1 := by
    rw [inv_mul_le_iff₀ hR, mul_one]; exact (Metric.mem_ball.1 hx).le
  unfold cutR
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma cutR_zero {z : X d} {R : ℝ} (hR : 0 < R) {x : X d} (hx : x ∉ Metric.ball z (2 * R)) : cutR z R x = 0 := by
  have h1 : 2 ≤ R⁻¹ * dist x z := by
    rw [le_inv_mul_iff₀ hR, mul_comm]; exact not_lt.1 hx
  unfold cutR
  rw [max_eq_left (min_le_iff.2 (Or.inr (by linarith)))]

/-- **The excess is locally bounded on average** (`eq:exc_speed`). -/
theorem exc_speed (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (h : Γ.IsMinimizer ħ w) (hr : 0 < r)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) (z : X d) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in Metric.ball z R, Γ.theta x
      ≤ (Γ.Bdiag ħ w r κ (s.bC d) / ENNReal.ofReal (ħ ^ 2) + ENNReal.ofReal (1 / R ^ 2)) * Γ.dens (Metric.ball z (2 * R)) := by
  set E := ENNReal.ofReal (ħ ^ 2) with hE
  have hE0 : E ≠ 0 := by rw [hE, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hEt : E ≠ ∞ := ENNReal.ofReal_ne_top
  set B := Γ.Bdiag ħ w r κ (s.bC d) with hB
  have hbl : BL (cutR z R) := ⟨⟨_, cutR_lip z hR⟩, 1, fun x => by rw [abs_of_nonneg (cutR_nonneg z R x)]; exact cutR_le_one z R x⟩
  have key := le_self_add.trans (exc_diagonal hħ hw hwe h hr hκ0 hκ hρ hbl)
  have h1 : ∫⁻ x in Metric.ball z R, Γ.theta x ≤ ∫⁻ x, ENNReal.ofReal (cutR z R x ^ 2) * Γ.theta x := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Metric.ball z R
    · rw [indicator_of_mem hx, cutR_one hR hx]; simp
    · rw [indicator_of_notMem hx]; exact zero_le
  have h2 : ∫⁻ x, ENNReal.ofReal (cutR z R x ^ 2) * B + E * ‖fderiv ℝ (cutR z R) x‖ₑ ^ 2 ∂Γ.dens
      ≤ (B + E * ENNReal.ofReal (1 / R ^ 2)) * Γ.dens (Metric.ball z (2 * R)) := by
    rw [← setLIntegral_const, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Metric.ball z (2 * R)
    · rw [indicator_of_mem hx]
      refine add_le_add ?_ (mul_le_mul_right ?_ _)
      · calc _ ≤ 1 * B := by
              refine mul_le_mul_left ?_ _
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (cutR_nonneg z R x) (cutR_le_one z R x))
          _ = B := one_mul _
      · rw [Flow.enorm_sq_eq_ofReal]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 := norm_fderiv_le_of_lipschitz ℝ (cutR_lip z hR) (x₀ := x)
        rw [Real.coe_toNNReal _ (inv_pos.2 hR).le] at h3
        refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (le_of_eq ?_)
        rw [inv_pow, one_div]
    · have hz := cutR_zero hR hx
      have h3 : fderiv ℝ (cutR z R) x = 0 := by
        refine IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
        rw [hz]; exact cutR_nonneg z R y
      rw [indicator_of_notMem hx, hz, h3, enorm_zero_clm]; simp
  have h4 := (mul_le_mul_right h1 E).trans (key.trans h2)
  refine (ENNReal.mul_le_mul_iff_right hE0 hEt).1 (h4.trans (le_of_eq ?_))
  rw [← mul_assoc, mul_add, ENNReal.mul_div_cancel hE0 hEt]

end upper

end GCOT
