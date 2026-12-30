import GCOT.Exchange

/-!
# Random exchanges: the vacuum and bounded costs

All the results are deduced from the exchange inequality `GC.ExchangeBound` with a constant `a`.
* `random_exchange_boson`: `cor:uniform` of the paper, for bosons;
* `vacuum_boson`: `cor:vacuum`, for bosons;
* `support_bounded_boson`: the bound `eq:support_bounded_cost` on the support in
  `thm:support_bounded_quantum`, for bosons.

The characterization of the finiteness of `F^ħ(ρ)` is in `GCOT.Finite`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### The random exchange -/

lemma mTh_const {d : ℕ} (x y : X d) : mTh (fun _ : X d => Real.pi / 4) x y = 2⁻¹ := by
  have h : (Real.sqrt 2 / 2) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold mTh
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four, h,
    show (2 : ℝ)⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- **Random exchange** (`cor:uniform`): the interaction energies of two components of a minimizer
are controlled by their mutual interaction,
`½ ∬ w(x-y) (ρ⁽²⁾_N + ρ⁽²⁾_K)(x,y) dx dy ≤ a ∬ w(x-y) ρ_N(x) ρ_K(y) dx dy`. -/
theorem GC.ExchangeBound.random {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {a : ℝ≥0∞}
    {Γ : GC d q s} (h : Γ.ExchangeBound ħ w a) {N K : ℕ} (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) :
    2⁻¹ * ∫⁻ p, w (p.1 - p.2) ∂(Γ.npair N + Γ.npair K)
      ≤ a * ∫⁻ x, ∫⁻ y, w (x - y) ∂(Γ.ndens K) ∂(Γ.ndens N) := by
  have key := h N hN K hK _ 0
    (LipschitzWith.const (Real.pi / 4) : LipschitzWith 0 fun _ : X d => Real.pi / 4)
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
  simp_rw [mTh_const] at key
  have hf : ∀ x : X d, ‖fderiv ℝ (fun _ : X d => Real.pi / 4) x‖ₑ ^ 2 = 0 := by
    intro x; rw [fderiv_const_apply, ← ofReal_norm, norm_zero]; simp
  rw [lintegral_congr hf, lintegral_zero, mul_zero, add_zero] at key
  simp_rw [lintegral_mul_const' _ _ h2] at key
  have key2 := mul_le_mul_left key 2
  have h3 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  simpa only [mul_assoc, h3, mul_one] using key2

/-- **Random exchange** (`cor:uniform`) for bosons. -/
theorem random_exchange_boson {d q : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .boson} (h : Γ.IsMinimizer ħ w) {N K : ℕ}
    (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) :
    2⁻¹ * ∫⁻ p, w (p.1 - p.2) ∂(Γ.npair N + Γ.npair K)
      ≤ ∫⁻ x, ∫⁻ y, w (x - y) ∂(Γ.ndens K) ∂(Γ.ndens N) := by
  simpa using (exchangeBound_boson hw hwe h).random hN hK

/-! ### Two particles -/

section two

variable {d q : ℕ}

lemma quasiMeasurePreserving_two_aux {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    {i j : ι} (hi : p i) (hj : ¬ p j) :
    QuasiMeasurePreserving (fun z : ι → Pt d q => ((z i).1, (z j).1))
      (confMeas d q ι) ((volume : Measure (X d)).prod volume) := by
  have h0 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ptMeas d q) p
  have hf : QuasiMeasurePreserving (Prod.fst : Pt d q → X d) (ptMeas d q) volume :=
    Measure.quasiMeasurePreserving_fst
  have ha := hf.comp (Measure.quasiMeasurePreserving_eval
    (fun _ : {k // p k} => ptMeas d q) ⟨i, hi⟩)
  have hb := hf.comp (Measure.quasiMeasurePreserving_eval
    (fun _ : {k // ¬ p k} => ptMeas d q) ⟨j, hj⟩)
  exact (ha.prodMap hb).comp h0.quasiMeasurePreserving

/-- The positions of two different particles are absolutely continuous. -/
lemma quasiMeasurePreserving_two {ι : Type} [Fintype ι] [DecidableEq ι] {P : Type}
    [MeasurableSpace P] (μ : Measure P) [SFinite μ] {i j : ι} (hij : j ≠ i) :
    QuasiMeasurePreserving (fun z : P × (ι → Pt d q) => ((z.2 i).1, (z.2 j).1))
      (μ.prod (confMeas d q ι)) ((volume : Measure (X d)).prod volume) := by
  exact (quasiMeasurePreserving_two_aux (fun k => k = i) rfl hij).comp
    Measure.quasiMeasurePreserving_snd

/-- The pair density of a component is absolutely continuous. -/
lemma Comp.pair_ac {n : ℕ} {s : Stat} (D : Comp d q s n) :
    D.pair ≪ (volume : Measure (X d)).prod volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have hm : Measurable (A.indicator (1 : X d × X d → ℝ≥0∞)) := measurable_one.indicator hA
  rw [← lintegral_indicator_one hA, D.lintegral_pair hm]
  unfold Comp.ex expect
  have hae : ∀ᵐ x ∂((volume : Measure (X d)).prod volume), x ∉ A := measure_eq_zero_iff_ae_notMem.1 h0
  have h1 : ∀ᵐ z ∂(D.μ.prod (confMeas d q (Fin n))), ∀ i j, j ≠ i →
      ((z.2 i).1, (z.2 j).1) ∉ A := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : j = i
    · exact Eventually.of_forall fun z h => absurd hij h
    · filter_upwards [(quasiMeasurePreserving_two D.μ hij).ae hae] with z hz _ using hz
  rw [← lintegral_zero (μ := D.μ.prod (confMeas d q (Fin n)))]
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with z hz
  have : ∑ i, ∑ j ∈ Finset.univ.erase i, A.indicator (1 : X d × X d → ℝ≥0∞)
      ((z.2 i).1, (z.2 j).1) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
      Set.indicator_of_notMem (hz i j (Finset.ne_of_mem_erase hj)) _
  simp only [this, zero_mul]

/-- If `w > 0` almost everywhere, then a component with `n ≥ 2` particles has a positive
interaction energy. -/
lemma Comp.le_one_of_lintegral_pair_eq_zero {n : ℕ} {s : Stat} (D : Comp d q s n)
    {w : X d → ℝ≥0∞} (hw : Measurable w) (hwp : ∀ᵐ x, 0 < w x) (hD : D.trace ≠ 0)
    (h : ∫⁻ p, w (p.1 - p.2) ∂D.pair = 0) : n ≤ 1 := by
  have hwm : Measurable fun p : X d × X d => w (p.1 - p.2) := hw.comp (by fun_prop)
  have h1 : ∀ᵐ p ∂((volume : Measure (X d)).prod volume), w (p.1 - p.2) ≠ 0 := by
    filter_upwards [(quasiMeasurePreserving_sub (volume : Measure (X d)) volume).ae hwp]
      with p hp using hp.ne'
  have h2 : ∀ᵐ p ∂D.pair, w (p.1 - p.2) = 0 := (lintegral_eq_zero_iff hwm).1 h
  have h3 : ∀ᵐ p ∂D.pair, False := by
    filter_upwards [h2, D.pair_ac.ae_le h1] with p a b using b a
  have h4 : D.pair Set.univ = 0 := by simpa [ae_iff] using h3
  rw [D.pair_univ] at h4
  have h5 : n * (n - 1) = 0 := by
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact_mod_cast h5
    · exact absurd h5 hD
  rcases Nat.mul_eq_zero.1 h5 with h6 | h6 <;> omega

end two

/-! ### The number of particles -/

namespace GC

variable {d q : ℕ} {s : Stat} {Γ : GC d q s}

lemma mem_supp {n : ℕ} : n ∈ Γ.supp ↔ (Γ n).trace ≠ 0 := Iff.rfl

lemma ndens_univ {n : ℕ} (hn : n ∈ Γ.supp) : Γ.ndens n Set.univ = n := by
  unfold ndens
  rw [smul_apply, Comp.dens_univ, smul_eq_mul, mul_comm (n : ℝ≥0∞), ← mul_assoc,
    ENNReal.inv_mul_cancel hn (Γ n).trace_ne_top, one_mul]

lemma npair_univ {n : ℕ} (hn : n ∈ Γ.supp) : Γ.npair n Set.univ = n * (n - 1 : ℕ) := by
  unfold npair
  rw [smul_apply, Comp.pair_univ, smul_eq_mul, mul_comm (_ * _ : ℝ≥0∞), ← mul_assoc,
    ENNReal.inv_mul_cancel hn (Γ n).trace_ne_top, one_mul]

lemma hasSum_trace (h : Γ.tot = 1) : HasSum (fun n => (Γ n).trace.toReal) 1 := by
  have h1 : ∑' n, (Γ n).trace = 1 := h
  have h2 := ENNReal.hasSum_toReal (f := fun n => (Γ n).trace) (by rw [h1]; simp)
  rwa [← ENNReal.tsum_toReal_eq fun n => (Γ n).trace_ne_top, h1, ENNReal.toReal_one] at h2

lemma hasSum_number (h : Γ.dens Set.univ ≠ ∞) :
    HasSum (fun n : ℕ => (n : ℝ) * (Γ n).trace.toReal) (Γ.dens Set.univ).toReal := by
  have h1 := Γ.dens_univ
  have h2 := ENNReal.hasSum_toReal (f := fun n : ℕ => (n : ℝ≥0∞) * (Γ n).trace) (by rwa [← h1])
  rw [← ENNReal.tsum_toReal_eq fun n => ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
    (Γ n).trace_ne_top, ← h1] at h2
  simpa using h2

/-- If all the elements of the support are on the same side of the average number of particles,
then they are all equal to it. -/
lemma eq_of_supp_one_side (h1 : Γ.tot = 1) (h2 : Γ.dens Set.univ ≠ ∞) (ε : ℝ) (hε : ε ≠ 0)
    (h : ∀ n ∈ Γ.supp, 0 ≤ ε * ((n : ℝ) - (Γ.dens Set.univ).toReal)) {n : ℕ} (hn : n ∈ Γ.supp) :
    (n : ℝ) = (Γ.dens Set.univ).toReal := by
  set l := (Γ.dens Set.univ).toReal
  have hs : HasSum (fun n : ℕ => ε * ((n : ℝ) - l) * (Γ n).trace.toReal) 0 := by
    have := ((hasSum_number h2).sub ((hasSum_trace h1).mul_left l)).mul_left ε
    rw [mul_one, sub_self, mul_zero] at this
    refine this.congr_fun fun n => ?_
    ring
  have h0 : ∀ n : ℕ, 0 ≤ ε * ((n : ℝ) - l) * (Γ n).trace.toReal := by
    intro k
    by_cases hk : k ∈ Γ.supp
    · exact mul_nonneg (h k hk) ENNReal.toReal_nonneg
    · have : (Γ k).trace = 0 := by simpa [mem_supp] using hk
      simp [this]
  have h3 := congrFun ((hasSum_zero_iff_of_nonneg h0).1 hs) n
  have h4 : (Γ n).trace.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hn, (Γ n).trace_ne_top⟩
  simp only [Pi.zero_apply, mul_eq_zero, h4, hε, or_false, false_or] at h3
  linarith

/-- The support of a state is controlled as soon as its elements satisfy
`N (N-1) + K (K-1) ≤ r N K` (last part of the proof of `thm:support_bounded_quantum`). -/
lemma supp_bound_of_pairs (h1 : Γ.tot = 1) (h2 : Γ.dens Set.univ ≠ ∞) {r : ℝ} (hr : 2 ≤ r)
    (h0 : 0 ∉ Γ.supp)
    (h : ∀ N ∈ Γ.supp, ∀ K ∈ Γ.supp,
      (N : ℝ) * (N - 1) + (K : ℝ) * (K - 1) ≤ r * (N * K)) {n : ℕ} (hn : n ∈ Γ.supp) :
    (⌊(Γ.dens Set.univ).toReal⌋ : ℝ) / r ≤ n
      ∧ (n : ℝ) ≤ 1 + r * ((⌈(Γ.dens Set.univ).toReal⌉ : ℝ) - 1) := by
  set l := (Γ.dens Set.univ).toReal with hl
  have hpos : ∀ k ∈ Γ.supp, (1 : ℝ) ≤ k := by
    intro k hk
    have : k ≠ 0 := fun h => h0 (h ▸ hk)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hr0 : 0 < r := by linarith
  have key : ∀ N ∈ Γ.supp, ∀ K ∈ Γ.supp, (N : ℝ) ≤ 1 + r * K := by
    intro N hN K hK
    by_contra hcon
    push Not at hcon
    have a := h N hN K hK
    have b := hpos N hN
    have c := hpos K hK
    nlinarith [mul_pos (lt_of_lt_of_le one_pos b) (sub_pos.2 hcon),
      mul_nonneg (zero_le_one.trans c) (sub_nonneg.2 c)]
  have hn1 := hpos n hn
  constructor
  · rw [div_le_iff₀ hr0]
    by_cases hex : ∃ N ∈ Γ.supp, l < N
    · obtain ⟨N, hN, hlN⟩ := hex
      have h3 : ⌊l⌋ + 1 ≤ (N : ℤ) := by
        have : ⌊l⌋ < (N : ℤ) := Int.floor_lt.2 (by exact_mod_cast hlN)
        omega
      have h4 : (⌊l⌋ : ℝ) + 1 ≤ N := by exact_mod_cast h3
      have := key N hN n hn
      linarith
    · push Not at hex
      have h3 := eq_of_supp_one_side h1 h2 (-1) (by norm_num)
        (fun k hk => by have := hex k hk; linarith) hn
      have h4 : (⌊l⌋ : ℝ) ≤ n := (Int.floor_le l).trans h3.ge
      nlinarith
  · by_cases hex : ∃ K ∈ Γ.supp, (K : ℝ) < l
    · obtain ⟨K, hK, hlK⟩ := hex
      have h3 : (K : ℤ) + 1 ≤ ⌈l⌉ := by
        have : (K : ℤ) < ⌈l⌉ := Int.lt_ceil.2 (by exact_mod_cast hlK)
        omega
      have h4 : (K : ℝ) + 1 ≤ ⌈l⌉ := by exact_mod_cast h3
      have := key n hn K hK
      nlinarith
    · push Not at hex
      have h3 := eq_of_supp_one_side h1 h2 1 (by norm_num)
        (fun k hk => by have := hex k hk; linarith) hn
      have h4 : (n : ℝ) ≤ ⌈l⌉ := h3.le.trans (Int.le_ceil l)
      nlinarith

end GC

/-! ### The vacuum -/

/-- **The case of zero or one particle** (`cor:vacuum`), first part: if the vacuum
has a positive probability, then there is never more than one particle, and `ρ(ℝ^d) < 1`. -/
theorem GC.ExchangeBound.vacuum {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {a : ℝ≥0∞}
    (hw : Measurable w) (hwp : ∀ᵐ x, 0 < w x) {Γ : GC d q s} (hex : Γ.ExchangeBound ħ w a)
    (htot : Γ.tot = 1) (h0 : 0 ∈ Γ.supp) : Γ.supp ⊆ {0, 1} ∧ Γ.dens Set.univ < 1 := by
  have hle : ∀ n ∈ Γ.supp, n ≤ 1 := by
    intro n hn
    refine (Γ n).le_one_of_lintegral_pair_eq_zero hw hwp hn ?_
    have key := hex.random hn h0
    have hz : Γ.ndens 0 = 0 := by
      rw [← Measure.measure_univ_eq_zero, GC.ndens_univ h0]; simp
    rw [hz] at key
    simp only [lintegral_zero_measure, lintegral_zero, mul_zero, nonpos_iff_eq_zero, mul_eq_zero,
      ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, lintegral_add_measure,
      add_eq_zero] at key
    have k1 := key.1
    unfold GC.npair at k1
    rw [lintegral_smul_measure, smul_eq_mul, mul_eq_zero] at k1
    exact k1.resolve_left (ENNReal.inv_ne_zero.2 (Γ n).trace_ne_top)
  refine ⟨fun n hn => ?_, ?_⟩
  · have := hle n hn
    interval_cases n <;> simp
  · have hzero : ∀ n, n ≠ 0 → n ≠ 1 → (Γ n).trace = 0 := by
      intro n h1 h2
      by_contra h3
      have := hle n h3
      omega
    have e1 : Γ.dens Set.univ = (Γ 1).trace := by
      rw [Γ.dens_univ, tsum_eq_single 1]
      · simp
      · intro n hn
        by_cases h1 : n = 0
        · simp [h1]
        · rw [hzero n h1 hn, mul_zero]
    have e2 : (Γ 0).trace + (Γ 1).trace = 1 := by
      rw [← htot]
      unfold GC.tot
      rw [tsum_eq_sum (s := {0, 1}), Finset.sum_pair (by norm_num)]
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact hzero n hn.1 hn.2
    rw [e1, ← e2, add_comm]
    exact ENNReal.lt_add_right (Γ 1).trace_ne_top h0

/-- **The case of zero or one particle** (`cor:vacuum`), second part: if
`ρ(ℝ^d) ≥ 1` then `Γ₀ = 0`. -/
theorem GC.ExchangeBound.vacuum' {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {a : ℝ≥0∞}
    (hw : Measurable w) (hwp : ∀ᵐ x, 0 < w x) {Γ : GC d q s} (hex : Γ.ExchangeBound ħ w a)
    (htot : Γ.tot = 1) (hρ : 1 ≤ Γ.dens Set.univ) : (Γ 0).trace = 0 := by
  by_contra h0
  exact absurd (hex.vacuum hw hwp htot h0).2 (not_lt.2 hρ)

/-- `cor:vacuum` for bosons, first part. -/
theorem vacuum_boson {d q : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hwp : ∀ᵐ x, 0 < w x) {Γ : GC d q .boson} (h : Γ.IsMinimizer ħ w)
    (h0 : 0 ∈ Γ.supp) : Γ.supp ⊆ {0, 1} ∧ Γ.dens Set.univ < 1 :=
  (exchangeBound_boson hw hwe h).vacuum hw hwp h.tot_eq h0

/-- `cor:vacuum` for bosons, second part. -/
theorem vacuum_boson' {d q : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hwp : ∀ᵐ x, 0 < w x) {Γ : GC d q .boson} (h : Γ.IsMinimizer ħ w)
    (hρ : 1 ≤ Γ.dens Set.univ) : (Γ 0).trace = 0 :=
  (exchangeBound_boson hw hwe h).vacuum' hw hwp h.tot_eq hρ

/-! ### Bounded costs -/

/-- The inequality `N (N-1) + K (K-1) ≤ (2aM/m) N K` in the proof of
`thm:support_bounded_quantum`. -/
lemma GC.ExchangeBound.pairs_bounded {d q : ℕ} {s : Stat} {ħ m M a : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    {w : X d → ℝ≥0∞} (hwm : ∀ x, ENNReal.ofReal m ≤ w x)
    (hwM : ∀ x, w x ≤ ENNReal.ofReal M) {Γ : GC d q s}
    (hex : Γ.ExchangeBound ħ w (ENNReal.ofReal a)) {N K : ℕ}
    (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) :
    (N : ℝ) * (N - 1) + (K : ℝ) * (K - 1) ≤ 2 * a * M / m * (N * K) := by
  have key := hex.random hN hK
  have hmM : ENNReal.ofReal m ≤ ENNReal.ofReal M := (hwm 0).trans (hwM 0)
  have hM : 0 < M := by
    by_contra hcon
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 hcon), nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hmM
    exact absurd hmM (not_le.2 hm)
  have h1 : 2⁻¹ * (ENNReal.ofReal m * ((N * (N - 1 : ℕ) : ℝ≥0∞) + K * (K - 1 : ℕ)))
      ≤ ENNReal.ofReal a * (ENNReal.ofReal M * K * N) := by
    calc _ = 2⁻¹ * ∫⁻ _, ENNReal.ofReal m ∂(Γ.npair N + Γ.npair K) := by
          rw [lintegral_const, add_apply, GC.npair_univ hN, GC.npair_univ hK]
      _ ≤ 2⁻¹ * ∫⁻ p, w (p.1 - p.2) ∂(Γ.npair N + Γ.npair K) := by
          gcongr; exact hwm _
      _ ≤ _ := key
      _ ≤ ENNReal.ofReal a * ∫⁻ _, ∫⁻ _, ENNReal.ofReal M ∂(Γ.ndens K) ∂(Γ.ndens N) := by
          gcongr; exact hwM _
      _ = _ := by
          rw [lintegral_const, lintegral_const, GC.ndens_univ hN, GC.ndens_univ hK]
  have hc : ∀ n : ℕ, ((n * (n - 1 : ℕ) : ℝ≥0∞)) = ENNReal.ofReal ((n : ℝ) * (n - 1)) := by
    intro n
    rcases n with _ | n
    · simp
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      congr 1
      simp
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * (n - 1) := by
    intro n
    rcases n with _ | n
    · simp
    · push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [hc, hc, ← ENNReal.ofReal_add (hnn _) (hnn _), h2, ← ENNReal.ofReal_mul hm.le,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ha,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

/-- **Support for bounded repulsive costs** (`thm:support_bounded_quantum`, estimate
`eq:support_bounded_cost`), with `r = 2aM/m`. -/
theorem GC.ExchangeBound.support_bounded {d q : ℕ} {s : Stat} {ħ m M a : ℝ} (ha : 1 ≤ a)
    (hm : 0 < m) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwm : ∀ x, ENNReal.ofReal m ≤ w x)
    (hwM : ∀ x, w x ≤ ENNReal.ofReal M) {Γ : GC d q s}
    (hex : Γ.ExchangeBound ħ w (ENNReal.ofReal a)) (htot : Γ.tot = 1)
    (hfin : Γ.dens Set.univ ≠ ∞) (hρ : 1 < Γ.dens Set.univ) {n : ℕ} (hn : n ∈ Γ.supp) :
    (⌊(Γ.dens Set.univ).toReal⌋ : ℝ) / (2 * a * M / m) ≤ n
      ∧ (n : ℝ) ≤ 1 + 2 * a * M / m * ((⌈(Γ.dens Set.univ).toReal⌉ : ℝ) - 1) := by
  have hmM : ENNReal.ofReal m ≤ ENNReal.ofReal M := (hwm 0).trans (hwM 0)
  have hM : m ≤ M := by
    by_contra hcon
    exact absurd hmM (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hm).2 (not_le.1 hcon)))
  have hr : 2 ≤ 2 * a * M / m := by rw [le_div_iff₀ hm]; nlinarith
  have hwp : ∀ᵐ x, 0 < w x :=
    Eventually.of_forall fun x => (ENNReal.ofReal_pos.2 hm).trans_le (hwm x)
  refine GC.supp_bound_of_pairs htot hfin hr
    (fun h0 => h0 (hex.vacuum' hw hwp htot hρ.le)) (fun N hN K hK => ?_) hn
  exact hex.pairs_bounded (zero_le_one.trans ha) hm hwm hwM hN hK

/-- For bounded repulsive costs and `ρ(ℝ^d) > 1`, the minimizers have a compact support. -/
theorem GC.ExchangeBound.finite_support_bounded {d q : ℕ} {s : Stat} {ħ m M a : ℝ} (ha : 1 ≤ a)
    (hm : 0 < m) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwm : ∀ x, ENNReal.ofReal m ≤ w x)
    (hwM : ∀ x, w x ≤ ENNReal.ofReal M) {Γ : GC d q s}
    (hex : Γ.ExchangeBound ħ w (ENNReal.ofReal a)) (htot : Γ.tot = 1)
    (hfin : Γ.dens Set.univ ≠ ∞) (hρ : 1 < Γ.dens Set.univ) : Γ.supp.Finite := by
  refine (Set.finite_Iic
    ⌈1 + 2 * a * M / m * ((⌈(Γ.dens Set.univ).toReal⌉ : ℝ) - 1)⌉₊).subset fun n hn => ?_
  have h1 := (hex.support_bounded ha hm hw hwm hwM htot hfin hρ hn).2
  exact_mod_cast h1.trans (Nat.le_ceil _)

/-- `thm:support_bounded_quantum`, estimate `eq:support_bounded_cost`, for bosons with
`r = 2M/m`. -/
theorem support_bounded_boson {d q : ℕ} {ħ m M : ℝ} (hm : 0 < m) {w : X d → ℝ≥0∞}
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hwm : ∀ x, ENNReal.ofReal m ≤ w x)
    (hwM : ∀ x, w x ≤ ENNReal.ofReal M) {Γ : GC d q .boson} (h : Γ.IsMinimizer ħ w)
    (hρ : 1 < Γ.dens Set.univ) {n : ℕ} (hn : n ∈ Γ.supp) :
    (⌊(Γ.dens Set.univ).toReal⌋ : ℝ) / (2 * M / m) ≤ n
      ∧ (n : ℝ) ≤ 1 + 2 * M / m * ((⌈(Γ.dens Set.univ).toReal⌉ : ℝ) - 1) := by
  have hex : Γ.ExchangeBound ħ w (ENNReal.ofReal 1) := by
    rw [ENNReal.ofReal_one]; exact exchangeBound_boson hw hwe h
  simpa using hex.support_bounded le_rfl hm hw hwm hwM h.tot_eq h.dens_fin hρ hn

/-- For bounded repulsive costs and `ρ(ℝ^d) > 1`, the bosonic minimizers have a compact support. -/
theorem finite_support_bounded_boson {d q : ℕ} {ħ m M : ℝ} (hm : 0 < m) {w : X d → ℝ≥0∞}
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hwm : ∀ x, ENNReal.ofReal m ≤ w x)
    (hwM : ∀ x, w x ≤ ENNReal.ofReal M) {Γ : GC d q .boson} (h : Γ.IsMinimizer ħ w)
    (hρ : 1 < Γ.dens Set.univ) : Γ.supp.Finite := by
  have hex : Γ.ExchangeBound ħ w (ENNReal.ofReal 1) := by
    rw [ENNReal.ofReal_one]; exact exchangeBound_boson hw hwe h
  exact hex.finite_support_bounded le_rfl hm hw hwm hwM h.tot_eq h.dens_fin hρ

end GCOT
