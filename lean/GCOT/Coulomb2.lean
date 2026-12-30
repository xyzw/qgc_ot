import GCOT.Coulomb

/-!
# The Coulomb cost: variance and bounds in terms of the density

`thm:support_Coulomb_quantum` (iii) and `eq:support_rho`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {σ : Stat}

lemma measurable_coul_pair : Measurable fun p : X d × X d => coul (p.1 - p.2) :=
  measurable_coul.comp (measurable_fst.sub measurable_snd)

lemma coulD_smul (a b : ℝ≥0∞) (hb : b ≠ ∞) (ρ ρ' : Measure (X d)) :
    coulD (a • ρ) (b • ρ') = a * b * coulD ρ ρ' := by
  unfold coulD
  simp_rw [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ hb, mul_assoc]

lemma coulD_sum (μ ν : ℕ → Measure (X d)) [∀ n, SFinite (ν n)] :
    coulD (Measure.sum μ) (Measure.sum ν) = ∑' n, ∑' m, coulD (μ n) (ν m) := by
  unfold coulD
  simp_rw [lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_tsum fun m => measurable_coul_pair.lintegral_prod_right'.aemeasurable]

lemma coulSup_mono {ρ ρ' : Measure (X d)} (h : ρ ≤ ρ') : coulSup ρ ≤ coulSup ρ' :=
  iSup_mono fun _ => lintegral_mono' h le_rfl

lemma coulSup_smul (a : ℝ≥0∞) (ρ : Measure (X d)) : coulSup (a • ρ) = a * coulSup ρ := by
  unfold coulSup
  simp_rw [lintegral_smul_measure, smul_eq_mul, ENNReal.mul_iSup]

namespace GC

variable {Γ : GC d q σ}

lemma comp_dens_le (Γ : GC d q σ) (n : ℕ) : (Γ n).dens ≤ Γ.dens :=
  Measure.le_sum (fun n => (Γ n).dens) n

lemma ndens_le (Γ : GC d q σ) (n : ℕ) : Γ.ndens n ≤ (Γ n).trace⁻¹ • Γ.dens := by
  refine Measure.le_iff.2 fun s hs => ?_
  unfold ndens
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_right (Γ.comp_dens_le n s) _

/-- The second moment of the number of particles, before optimizing over `s`. -/
lemma ExchangeBound.coulomb_sum [NeZero d] {ħ : ℝ} (hex : Γ.ExchangeBound ħ coul 1)
    (h1 : Γ.tot = 1) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (cd d) * ∑' n : ℕ, (n * (n - 1 : ℕ) : ℝ≥0∞) * (Γ n).trace
      ≤ ENNReal.ofReal (cd d) * (Γ.dens univ * Γ.dens univ)
        + ENNReal.ofReal s * coulD Γ.dens Γ.dens
        + ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal (1 / s) * Γ.dens univ) := by
  set c := ENNReal.ofReal (cd d)
  set l : ℕ → ℝ≥0∞ := fun n => (Γ n).trace with hl
  have hl1 : ∑' n, l n = 1 := h1
  have key : ∀ N K : ℕ, 2⁻¹ * (c * ((N * (N - 1 : ℕ)) * l N * l K + l N * ((K * (K - 1 : ℕ)) * l K)))
      ≤ c * ((N * l N) * (K * l K)) + ENNReal.ofReal s * coulD (Γ N).dens (Γ K).dens
        + ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal (1 / (2 * s))
          * ((N * l N) * l K + l N * (K * l K))) := by
    intro N K
    by_cases hN : N ∈ Γ.supp
    swap
    · have : l N = 0 := by simpa [GC.mem_supp] using hN
      simp [this]
    by_cases hK : K ∈ Γ.supp
    swap
    · have : l K = 0 := by simpa [GC.mem_supp] using hK
      simp [this]
    have h := mul_le_mul_right (hex.coulomb_pairs hN hK hs) (l N * l K)
    have hD : l N * l K * coulD (Γ.ndens N) (Γ.ndens K) = coulD (Γ N).dens (Γ K).dens := by
      unfold ndens
      rw [coulD_smul _ _ (ENNReal.inv_ne_top.2 hK), ← mul_assoc,
        mul_mul_mul_comm, ENNReal.mul_inv_cancel hN (Γ N).trace_ne_top,
        ENNReal.mul_inv_cancel hK (Γ K).trace_ne_top, one_mul, one_mul]
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · ring
    · rw [← hD]; ring
  have hsum := tsum_le_tsum fun N => tsum_le_tsum fun K => key N K
  simp_rw [tsum_add, ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
    hl1] at hsum
  have hP : ∑' n : ℕ, (n : ℝ≥0∞) * l n = Γ.dens univ := Γ.dens_univ.symm
  have hDD : ∑' N, ∑' K, coulD (Γ N).dens (Γ K).dens = coulD Γ.dens Γ.dens := by
    have hf : ∀ n, SFinite (Γ n).dens := fun n => inferInstance
    exact (coulD_sum (fun n => (Γ n).dens) (fun n => (Γ n).dens)).symm
  rw [hP, hDD] at hsum
  simp only [mul_one, one_mul] at hsum
  set Q := ∑' n : ℕ, (n * (n - 1 : ℕ) : ℝ≥0∞) * l n
  have e1 : 2⁻¹ * (c * (Q + Q)) = c * Q := by
    rw [← two_mul, mul_left_comm c, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp),
      one_mul]
  have e2 : ENNReal.ofReal (1 / (2 * s)) * (Γ.dens univ + Γ.dens univ)
      = ENNReal.ofReal (1 / s) * Γ.dens univ := by
    have : ENNReal.ofReal (1 / s) = ENNReal.ofReal (1 / (2 * s)) * 2 := by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    rw [this, ← two_mul, mul_assoc]
  rw [e1, e2] at hsum
  exact hsum

/-- **`thm:support_Coulomb_quantum` (iii)**: the variance of the number of particles, for any state
which satisfies the exchange inequality. -/
theorem ExchangeBound.coulomb_iii [NeZero d] {ħ : ℝ} (hħ : 0 ≤ ħ)
    (hex : Γ.ExchangeBound ħ coul 1) (h1 : Γ.tot = 1) (h2 : Γ.dens univ ≠ ∞)
    (hD : coulD Γ.dens Γ.dens ≠ ∞) :
    Summable (fun n : ℕ => (Γ n).trace.toReal * ((n : ℝ) - (Γ.dens univ).toReal) ^ 2) ∧
    ∑' n : ℕ, (Γ n).trace.toReal * ((n : ℝ) - (Γ.dens univ).toReal) ^ 2
      ≤ (Γ.dens univ).toReal + 2 * ħ / cd d
        * √((Γ.dens univ).toReal * (coulD Γ.dens Γ.dens).toReal) := by
  have hc := cd_pos (d := d)
  set Q := ∑' n : ℕ, (n * (n - 1 : ℕ) : ℝ≥0∞) * (Γ n).trace with hQ
  set P := (Γ.dens univ).toReal with hP
  set D := (coulD Γ.dens Γ.dens).toReal with hDr
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hs : ∀ s : ℝ, 0 < s → Q ≠ ∞ ∧ cd d * Q.toReal ≤ cd d * P ^ 2 + s * D + ħ ^ 2 * P / s := by
    intro s hs
    have h := hex.coulomb_sum h1 hs
    rw [← hQ, ← ENNReal.ofReal_toReal h2, ← ENNReal.ofReal_toReal hD, ← hP, ← hDr,
      ← ENNReal.ofReal_mul hP0, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hs.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    have hQt : Q ≠ ∞ := by
      intro hQt
      rw [hQt, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', top_le_iff] at h
      exact ENNReal.ofReal_ne_top h
    refine ⟨hQt, ?_⟩
    rw [← ENNReal.ofReal_toReal hQt, ← ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    calc _ ≤ _ := h
      _ = _ := by field_simp
  have hQt := (hs 1 one_pos).1
  have h3 : cd d * (Q.toReal - P ^ 2) ≤ 2 * √(D * (ħ ^ 2 * P)) :=
    le_two_sqrt_of_forall hD0 (by positivity) fun s h => by
      have := (hs s h).2; linarith
  have h4 : √(D * (ħ ^ 2 * P)) = ħ * √(P * D) := by
    rw [show D * (ħ ^ 2 * P) = ħ ^ 2 * (P * D) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hħ]
  rw [h4] at h3
  have h5 : Q.toReal - P ^ 2 ≤ 2 * ħ / cd d * √(P * D) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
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
  refine ⟨hsV.summable, ?_⟩
  rw [hsV.tsum_eq]
  nlinarith

/-- There is a `K ≤ 2ρ(ℝ^d)` with `Tr(Γ_K) ≥ 1 / (4ρ(ℝ^d) + 2)`. -/
lemma exists_large_trace (h1 : Γ.tot = 1) (h2 : Γ.dens univ ≠ ∞) :
    ∃ K : ℕ, (K : ℝ) ≤ 2 * (Γ.dens univ).toReal ∧
      1 / (4 * (Γ.dens univ).toReal + 2) ≤ (Γ K).trace.toReal := by
  set P := (Γ.dens univ).toReal with hP
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hs1 := hasSum_trace h1
  have hs2 := hasSum_number h2
  rw [← hP] at hs2
  rcases hP0.eq_or_lt with h0 | h0
  · refine ⟨0, by simp [← h0], ?_⟩
    rw [← h0] at hs2 ⊢
    have h3 := (hasSum_zero_iff_of_nonneg fun n : ℕ =>
      mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg).1 hs2
    have h4 : ∀ n ≠ 0, (Γ n).trace.toReal = 0 := by
      intro n hn
      have := congrFun h3 n
      simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero, hn, false_or] at this
      exact this
    have h5 := (hasSum_single 0 h4).unique hs1
    rw [h5]; norm_num
  · set m := ⌊2 * P⌋₊ + 1 with hm
    have hm1 : ∀ n, n < m → (n : ℝ) ≤ 2 * P := by
      intro n hn
      exact (Nat.cast_le.2 (by omega : n ≤ ⌊2 * P⌋₊)).trans (Nat.floor_le (by positivity))
    have hm2 : ∀ n, m ≤ n → 2 * P ≤ (n : ℝ) := by
      intro n hn
      have := Nat.lt_floor_add_one (2 * P)
      have h3 : ((⌊2 * P⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h3; linarith
    have h3 : HasSum (fun n : ℕ => (2 * P - n) * (Γ n).trace.toReal) P := by
      have := (hs1.mul_left (2 * P)).sub hs2
      rw [show 2 * P * 1 - P = P by ring] at this
      refine this.congr_fun fun n => ?_
      ring
    have h4 : P ≤ ∑ n ∈ Finset.range m, 2 * P * (Γ n).trace.toReal := by
      have h5 := sum_le_hasSum (Finset.range m) (fun n hn => ?_) h3.neg
      · rw [Finset.sum_neg_distrib, neg_le_neg_iff] at h5
        refine h5.trans (Finset.sum_le_sum fun n _ => ?_)
        have : (0 : ℝ) ≤ n * (Γ n).trace.toReal := by positivity
        linarith
      · have := hm2 n (by simpa using hn)
        have h6 : (0 : ℝ) ≤ (n - 2 * P) * (Γ n).trace.toReal :=
          mul_nonneg (by linarith) ENNReal.toReal_nonneg
        linarith
    rw [← Finset.mul_sum] at h4
    have h5 : 1 / 2 ≤ ∑ n ∈ Finset.range m, (Γ n).trace.toReal := by nlinarith
    by_contra hc
    push Not at hc
    have h6 : ∑ n ∈ Finset.range m, (Γ n).trace.toReal
        < ∑ _n ∈ Finset.range m, 1 / (4 * P + 2) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, by simp [hm]⟩ fun n hn =>
        hc n (hm1 n (by simpa using hn))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h6
    have h7 : (m : ℝ) ≤ 2 * P + 1 := by
      have := Nat.floor_le (by positivity : 0 ≤ 2 * P)
      rw [hm]; push_cast; linarith
    have h8 : (m : ℝ) * (1 / (4 * P + 2)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    linarith

/-- **`eq:support_rho`**: a bound on the support which depends only on the density, for any state
which satisfies the exchange inequality. -/
theorem ExchangeBound.coulomb_rho [NeZero d] {ħ : ℝ} (hħ : 0 ≤ ħ)
    (hex : Γ.ExchangeBound ħ coul 1) (h1 : Γ.tot = 1) (h2 : Γ.dens univ ≠ ∞)
    (hS : coulSup Γ.dens ≠ ∞) {a : ℝ}
    (ha : a = 1 + 4 * ħ / cd d * √((2 * (Γ.dens univ).toReal + 1) * (coulSup Γ.dens).toReal))
    {n : ℕ} (hn : n ∈ Γ.supp) :
    (n : ℝ) ≤ 2 * (Γ.dens univ).toReal + a / 2
      + 1 / 2 * √(a ^ 2 + 16 * a * (Γ.dens univ).toReal) := by
  have hc := cd_pos (d := d)
  obtain ⟨K, hK1, hK2⟩ := exists_large_trace h1 h2
  set P := (Γ.dens univ).toReal with hP
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hK : K ∈ Γ.supp := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hK2
    have : 0 < 1 / (4 * P + 2) := by positivity
    linarith
  set S := ENNReal.ofReal (4 * P + 2) * coulSup Γ.dens with hSd
  have hS1 : coulSup (Γ.ndens K) ≤ S := by
    refine (coulSup_mono (Γ.ndens_le K)).trans ?_
    rw [coulSup_smul, hSd]
    gcongr
    rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos (by positivity), ← one_div]
    exact ENNReal.ofReal_le_of_le_toReal hK2
  have hS2 : S ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS
  have h3 := (abs_le.1 (hex.coulomb_ii hħ hK hS1 hS2 hn)).2
  have haK : aK (d := d) ħ S = a := by
    unfold aK
    rw [ha, hSd, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rw [show (4 * P + 2) * (coulSup Γ.dens).toReal
      = 2 * ((2 * P + 1) * (coulSup Γ.dens).toReal) by ring, Real.sqrt_mul (by norm_num)]
    have : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    congr 1
    calc _ = 2 * (√2 * √2) * ħ / cd d * √((2 * P + 1) * (coulSup Γ.dens).toReal) := by ring
      _ = _ := by rw [this]; ring
  rw [haK] at h3
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have h4 : √(a ^ 2 + 8 * a * K) ≤ √(a ^ 2 + 16 * a * P) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg ha0 (sub_nonneg.2 hK1)]
  linarith

end GC

/-! ### Finiteness for minimizers -/

lemma GC.sqrtH1_dens {Γ : GC d q σ} {ħ : ℝ} (hħ : 0 < ħ) {w : X d → ℝ≥0∞}
    (h2 : Γ.dens univ ≠ ∞) (h3 : Γ.energy ħ w ≠ ∞) : SqrtH1 Γ.dens := by
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hoffmann_ostenhof Γ h2
  refine ⟨u, hu1, hu2, hu3, hu4.trans_lt ?_⟩
  have h4 : ENNReal.ofReal (ħ ^ 2) * Γ.kinetic < ∞ := lt_of_le_of_lt le_self_add h3.lt_top
  by_contra h5
  rw [not_lt, top_le_iff] at h5
  rw [h5, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at h4
  exact lt_irrefl _ h4

lemma GC.IsMinimizer.coulSup_ne_top {Γ : GC d q σ} {ħ : ℝ} (hħ : 0 < ħ) (hd : 2 ≤ d)
    {w : X d → ℝ≥0∞} (h : Γ.IsMinimizer ħ w) : coulSup Γ.dens ≠ ∞ := by
  have : IsFiniteMeasure Γ.dens := ⟨h.dens_fin.lt_top⟩
  exact (coulSup_lt_top hd (GC.sqrtH1_dens hħ h.dens_fin h.energy_fin)).ne

lemma GC.coulSup_ndens_ne_top {Γ : GC d q σ} (h : coulSup Γ.dens ≠ ∞) {K : ℕ} (hK : K ∈ Γ.supp) :
    coulSup (Γ.ndens K) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (coulSup_mono (Γ.ndens_le K))
  rw [coulSup_smul]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hK) h

lemma GC.coulD_ndens_ne_top {Γ : GC d q σ} (h : coulSup Γ.dens ≠ ∞) {N K : ℕ} (hN : N ∈ Γ.supp)
    (hK : K ∈ Γ.supp) : coulD (Γ.ndens N) (Γ.ndens K) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (coulD_le _ _)
  rw [GC.ndens_univ hN]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (GC.coulSup_ndens_ne_top h hK)

lemma GC.coulD_dens_ne_top {Γ : GC d q σ} (h : coulSup Γ.dens ≠ ∞) (h2 : Γ.dens univ ≠ ∞) :
    coulD Γ.dens Γ.dens ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top h2 h) (coulD_le _ _)

end GCOT
