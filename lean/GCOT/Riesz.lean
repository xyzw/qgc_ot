import GCOT.Marked

/-!
# Cutoff and moments of the particle number

The results which follow directly from the diagonal estimate: `thm:riesz_number_moments` and
`prop:unb_positive`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat} {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞} {B : ℝ≥0∞}

lemma GC.DiagBound.self_le (h : Γ.DiagBound ħ w B) (hw : Measurable w) (N : ℕ) :
    ∫⁻ x, ∑ i, selfP w i x ∂(Γ N).plaw ≤ N * (Γ N).trace * B := by
  rw [lintegral_finsetSum _ fun i _ => measurable_selfP hw i]
  have h2 := (Γ N).lintegral_plaw_pair (φ := fun p => w (p.1 - p.2)) (by fun_prop)
  unfold selfP
  rw [h2]
  exact h.pair_le hw N

/-- A lower bound on the interaction which holds almost surely. -/
lemma GC.DiagBound.le_of_ae (h : Γ.DiagBound ħ w B) (hw : Measurable w) {N : ℕ}
    (hN : N ∈ Γ.supp) {c : ℝ≥0∞} (hc : ∀ᵐ x ∂(Γ N).plaw, c ≤ ∑ i, selfP w i x) : c ≤ N * B := by
  have h1 : c * (Γ N).trace ≤ N * B * (Γ N).trace := by
    calc _ = ∫⁻ _x, c ∂(Γ N).plaw := by rw [lintegral_const, Comp.plaw_univ]
      _ ≤ _ := lintegral_mono_ae hc
      _ ≤ _ := h.self_le hw N
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_left hN (Γ N).trace_ne_top).1 h1

/-- The particles are in the support of the density. -/
lemma GC.ae_mem (Γ : GC d q s) {S : Set (X d)} (hS : MeasurableSet S) (h0 : Γ.dens Sᶜ = 0) (n : ℕ) :
    ∀ᵐ x ∂(Γ n).plaw, ∀ i, x i ∈ S := by
  have h1 : (Γ n).dens Sᶜ = 0 := by
    refine le_antisymm (le_trans ?_ h0.le) bot_le
    exact Measure.le_sum (fun n => (Γ n).dens) n Sᶜ
  have hm : Measurable (Sᶜ.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hS.compl
  rw [← lintegral_indicator_one hS.compl, ← (Γ n).lintegral_plaw_sum hm,
    lintegral_eq_zero_iff (by fun_prop)] at h1
  filter_upwards [h1] with x hx i
  by_contra hcon
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => bot_le).1 hx i (Finset.mem_univ i)
  rw [Set.indicator_of_mem (show x i ∈ Sᶜ from hcon)] at h2
  simp at h2

/-- **Cutoff for a density of bounded support**: if `ρ` is supported in a set of diameter at most
`D`, then `(n-1) m(D) ≤ B` for all `n ≥ 1` in the support. -/
theorem GC.DiagBound.cutoff (h : Γ.DiagBound ħ w B) (hw : Measurable w) {S : Set (X d)}
    (hS : MeasurableSet S) (h0 : Γ.dens Sᶜ = 0) {D : ℝ} (hD : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) {n : ℕ}
    (hn : n ∈ Γ.supp) (hn1 : 1 ≤ n) : ((n - 1 : ℕ) : ℝ≥0∞) * infW w D ≤ B := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : (n : ℝ≥0∞) * (((n - 1 : ℕ) : ℝ≥0∞) * infW w D) ≤ n * B := by
    refine h.le_of_ae hw hn ?_
    filter_upwards [Γ.ae_mem hS h0 n] with x hx
    calc _ = ∑ _i : Fin n, ∑ _j ∈ Finset.univ.erase _i, infW w D := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          infW_le w (hD _ (hx i) _ (hx j))
  exact (ENNReal.mul_le_mul_iff_right hn0 (ENNReal.natCast_ne_top n)).1 h1

/-- **Costs which are positive close to the origin** (`prop:unb_positive`). If `ρ` is supported in a
union of `J` sets of diameter at most `a`, then `n m(a) ≤ J (m(a) + B)`. -/
theorem GC.DiagBound.cells (h : Γ.DiagBound ħ w B) (hw : Measurable w) {J : ℕ}
    {A : Fin J → Set (X d)} (hA : ∀ j, MeasurableSet (A j)) (h0 : Γ.dens (⋃ j, A j)ᶜ = 0) {a : ℝ}
    (ha : ∀ j, ∀ x ∈ A j, ∀ y ∈ A j, ‖x - y‖ ≤ a) {n : ℕ} (hn : n ∈ Γ.supp) :
    (n : ℝ≥0∞) * infW w a ≤ J * (infW w a + B) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn1.ne'
  -- choice of a cell for every particle
  have key : ∀ᵐ x ∂(Γ n).plaw, ((n * n - J * n : ℕ) : ℝ≥0∞) * infW w a ≤ J * ∑ i, selfP w i x := by
    filter_upwards [Γ.ae_mem (MeasurableSet.iUnion hA) h0 n] with x hx
    choose c hc using fun i => Set.mem_iUnion.1 (hx i)
    set T : Fin J → Finset (Fin n) := fun j => Finset.univ.filter fun i => c i = j with hT
    have e1 : ∑ j, (T j).card = n := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := Finset.univ) (f := c) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this.symm
    have e2 : n * n ≤ J * ∑ j, (T j).card * (T j).card := by
      have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin J)))
        (f := fun j => (T j).card)
      rw [e1, Finset.card_univ, Fintype.card_fin] at h3
      simpa [pow_two] using h3
    have e3 : ∑ i, (T (c i)).card = ∑ j, (T j).card * (T j).card := by
      rw [← Finset.sum_fiberwise (s := Finset.univ) (g := c)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]]
      rw [Finset.sum_const, smul_eq_mul]
    have e4 : n * n - J * n ≤ J * ∑ i, ((T (c i)).card - 1) := by
      have h5 : ∑ i, ((T (c i)).card - 1) + n = ∑ i, (T (c i)).card := by
        have : ∀ i, ((T (c i)).card - 1) + 1 = (T (c i)).card := fun i =>
          Nat.sub_add_cancel (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩)
        calc _ = ∑ i, ((T (c i)).card - 1) + ∑ _i : Fin n, 1 := by simp
          _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => this i
      rw [e3] at h5
      rw [← h5, mul_add] at e2
      omega
    calc ((n * n - J * n : ℕ) : ℝ≥0∞) * infW w a
        ≤ ((J * ∑ i, ((T (c i)).card - 1) : ℕ) : ℝ≥0∞) * infW w a := by gcongr
      _ = J * ∑ i, (((T (c i)).card - 1 : ℕ) : ℝ≥0∞) * infW w a := by
          rw [Nat.cast_mul, Nat.cast_sum, mul_assoc, Finset.sum_mul]
      _ ≤ J * ∑ i, selfP w i x := by
          gcongr with i _
          unfold selfP
          have hmem : i ∈ T (c i) := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
          calc _ = ∑ _j ∈ (T (c i)).erase i, infW w a := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hmem]
            _ ≤ ∑ j ∈ (T (c i)).erase i, w (x i - x j) := by
                refine Finset.sum_le_sum fun j hj => infW_le w ?_
                have h6 : c j = c i := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2
                exact ha (c i) _ (hc i) _ (h6 ▸ hc j)
            _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ (Finset.subset_univ _))
  have h2 : ((n * n - J * n : ℕ) : ℝ≥0∞) * infW w a * (Γ n).trace
      ≤ J * (n * B) * (Γ n).trace := by
    calc _ = ∫⁻ _x, ((n * n - J * n : ℕ) : ℝ≥0∞) * infW w a ∂(Γ n).plaw := by
          rw [lintegral_const, Comp.plaw_univ]
      _ ≤ _ := lintegral_mono_ae key
      _ = J * ∫⁻ x, ∑ i, selfP w i x ∂(Γ n).plaw :=
          lintegral_const_mul' _ _ (ENNReal.natCast_ne_top J)
      _ ≤ J * (n * (Γ n).trace * B) := by gcongr; exact h.self_le hw n
      _ = _ := by ring
  have h3 := (ENNReal.mul_le_mul_iff_left hn (Γ n).trace_ne_top).1 h2
  have h4 : (n : ℝ≥0∞) * (n * infW w a) ≤ n * (J * (infW w a + B)) := by
    calc (n : ℝ≥0∞) * (n * infW w a) = ((n * n : ℕ) : ℝ≥0∞) * infW w a := by push_cast; ring
      _ ≤ ((n * n - J * n + J * n : ℕ) : ℝ≥0∞) * infW w a := by gcongr; omega
      _ = ((n * n - J * n : ℕ) : ℝ≥0∞) * infW w a + J * n * infW w a := by
          rw [Nat.cast_add, Nat.cast_mul J n, add_mul]
      _ ≤ J * (n * B) + J * n * infW w a := by gcongr
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right hn0 (ENNReal.natCast_ne_top n)).1 h4

/-- The paper's form of `prop:unb_positive`: `n ≤ J (1 + B/m(a))`. -/
theorem GC.DiagBound.cells' (h : Γ.DiagBound ħ w B) (hw : Measurable w) {J : ℕ}
    {A : Fin J → Set (X d)} (hA : ∀ j, MeasurableSet (A j)) (h0 : Γ.dens (⋃ j, A j)ᶜ = 0) {a : ℝ}
    (ha : ∀ j, ∀ x ∈ A j, ∀ y ∈ A j, ‖x - y‖ ≤ a) (hm0 : infW w a ≠ 0) (hmt : infW w a ≠ ∞) {n : ℕ}
    (hn : n ∈ Γ.supp) : (n : ℝ≥0∞) ≤ J * (1 + B / infW w a) := by
  have h1 := h.cells hw hA h0 ha hn
  refine (ENNReal.mul_le_mul_iff_left hm0 hmt).1 (h1.trans (le_of_eq ?_))
  rw [mul_assoc, add_mul, one_mul, ENNReal.div_mul_cancel hm0 hmt]

/-! ### Riesz costs -/

/-- The Riesz cost `|x|^{-s}`, with the value `+∞` at the origin for `s > 0`. -/
noncomputable def riesz (d : ℕ) (e : ℝ) (x : X d) : ℝ≥0∞ := ‖x‖ₑ ^ (-e)

lemma measurable_riesz (e : ℝ) : Measurable (riesz d e) := by unfold riesz; fun_prop

lemma riesz_neg (e : ℝ) (x : X d) : riesz d e (-x) = riesz d e x := by
  unfold riesz; rw [eNorm_neg]

lemma rpow_neg_anti {e : ℝ} (he : 0 < e) {a b : ℝ≥0∞} (h : a ≤ b) : b ^ (-e) ≤ a ^ (-e) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h he.le)

lemma supW_riesz_le {e : ℝ} (he : 0 < e) (r : ℝ) :
    supW (riesz d e) r ≤ ENNReal.ofReal r ^ (-e) := by
  refine iSup₂_le fun x hx => ?_
  unfold riesz
  refine rpow_neg_anti he ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx

lemma le_infW_riesz {e : ℝ} (he : 0 < e) (r : ℝ) :
    ENNReal.ofReal r ^ (-e) ≤ infW (riesz d e) r := by
  refine le_iInf₂ fun x hx => ?_
  unfold riesz
  refine rpow_neg_anti he ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx

lemma supW_riesz_ne_top {e r : ℝ} (he : 0 < e) (hr : 0 < r) : supW (riesz d e) r ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (supW_riesz_le he r)
  have : ENNReal.ofReal r ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hr
  exact ENNReal.rpow_ne_top_of_ne_zero this ENNReal.ofReal_ne_top

/-- **Cutoff for Riesz costs** (`thm:riesz_number_moments` (i)): if `ρ` is supported in a set of
diameter at most `D`, then `n - 1 ≤ B D^s`. -/
theorem GC.DiagBound.riesz_cutoff {e : ℝ} (he : 0 < e) (h : Γ.DiagBound ħ (riesz d e) B)
    {S : Set (X d)} (hS : MeasurableSet S) (h0 : Γ.dens Sᶜ = 0) {D : ℝ} (hD0 : 0 < D)
    (hD : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) {n : ℕ} (hn : n ∈ Γ.supp) (hn1 : 1 ≤ n) :
    ((n - 1 : ℕ) : ℝ≥0∞) ≤ B * ENNReal.ofReal (D ^ e) := by
  have h1 := h.cutoff (measurable_riesz e) hS h0 hD hn hn1
  have h2 : ENNReal.ofReal D ^ (-e) * ENNReal.ofReal (D ^ e) = 1 := by
    rw [← ENNReal.ofReal_rpow_of_pos hD0, ← ENNReal.rpow_add _ _
      (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hD0) ENNReal.ofReal_ne_top]
    simp
  calc ((n - 1 : ℕ) : ℝ≥0∞) = ((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal D ^ (-e)
        * ENNReal.ofReal (D ^ e) := by rw [mul_assoc, h2, mul_one]
    _ ≤ _ := by
        gcongr
        exact (mul_le_mul_right (le_infW_riesz he D) _).trans h1

/-! ### Marginals of the pair density -/

lemma Comp.lintegral_pair_fst {n : ℕ} (C : Comp d q s n) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p, φ p.1 ∂C.pair = ((n - 1 : ℕ) : ℝ≥0∞) * ∫⁻ x, φ x ∂C.dens := by
  rw [← C.lintegral_plaw_pair (φ := fun p => φ p.1) (by fun_prop), ← C.lintegral_plaw_oneSum hφ,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_congr fun x => ?_
  simp

lemma Comp.lintegral_pair_snd {n : ℕ} (C : Comp d q s n) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p, φ p.2 ∂C.pair = ((n - 1 : ℕ) : ℝ≥0∞) * ∫⁻ x, φ x ∂C.dens := by
  rw [← C.lintegral_plaw_pair (φ := fun p => φ p.2) (by fun_prop), ← C.lintegral_plaw_oneSum hφ,
    Finset.mul_sum]
  have m1 : ∀ i j : Fin n, Measurable fun x : Fin n → X d => φ (x j) := fun i j => by fun_prop
  simp_rw [fun i => lintegral_finsetSum (μ := C.plaw) (Finset.univ.erase i) fun j _ => m1 i j]
  have e : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, φ (x j) ∂C.plaw
      = ∑ j, if j ≠ i then ∫⁻ x, φ (x j) ∂C.plaw else 0 := fun i => by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have : (Finset.univ.filter fun i : Fin n => j ≠ i) = Finset.univ.erase j := by
    ext i; simp [eq_comm]
  rw [this]; simp

/-- The moment bound in one sector. -/
lemma GC.DiagBound.riesz_moment_aux {e : ℝ} (he : 0 < e) (h : Γ.DiagBound ħ (riesz d e) B)
    (hB : B ≠ ∞) {p : ℝ} (hp : 0 < p) (a : X d) (n : ℕ) (hn : 2 ≤ n) :
    (Γ n).trace * (n * ((n - 1 : ℕ) : ℝ≥0∞) ^ (p / e))
      ≤ 2 ^ (max 1 p) * B ^ (p / e) * ∫⁻ x, ‖x - a‖ₑ ^ p ∂(Γ n).dens := by
  rcases eq_or_ne (Γ n).trace 0 with h0 | h0
  · rw [h0, zero_mul]; exact bot_le
  set τ := (Γ n).trace with hτ
  have hτt : τ ≠ ∞ := (Γ n).trace_ne_top
  set D := ∫⁻ x, ‖x - a‖ₑ ^ p ∂(Γ n).dens with hD
  set m : ℝ≥0∞ := ((n - 1 : ℕ) : ℝ≥0∞) with hm
  have hm0 : m ≠ 0 := by rw [hm]; exact_mod_cast (by omega : n - 1 ≠ 0)
  have hmt : m ≠ ∞ := ENNReal.natCast_ne_top _
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnτ0 : (n : ℝ≥0∞) * τ ≠ 0 := mul_ne_zero hn0 h0
  have hnτt : (n : ℝ≥0∞) * τ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hτt
  have hpe : 0 < p / e := div_pos hp he
  -- the two integrals
  have h1 : ∫⁻ z, riesz d e (z.1 - z.2) ∂(Γ n).pair ≤ n * τ * B := h.pair_le (measurable_riesz e) n
  have h2 : ∫⁻ z, ‖z.1 - z.2‖ₑ ^ p ∂(Γ n).pair ≤ 2 ^ (max 1 p) * (m * D) := by
    have hmeas : Measurable fun x : X d => ‖x - a‖ₑ ^ p := by fun_prop
    calc _ ≤ ∫⁻ z : X d × X d, 2 ^ (max 1 p - 1) * (‖z.1 - a‖ₑ ^ p + ‖z.2 - a‖ₑ ^ p) ∂(Γ n).pair := by
          refine lintegral_mono fun z => ?_
          have t1 : ‖z.1 - z.2‖ₑ ≤ ‖z.1 - a‖ₑ + ‖z.2 - a‖ₑ := by
            rw [show z.1 - z.2 = (z.1 - a) - (z.2 - a) by abel]
            exact eNorm_sub_le
          refine (ENNReal.rpow_le_rpow t1 hp.le).trans ?_
          rcases le_total 1 p with hp1 | hp1
          · rw [max_eq_right hp1]; exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1
          · rw [max_eq_left hp1, sub_self, ENNReal.rpow_zero, one_mul]
            exact ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1
      _ = 2 ^ (max 1 p - 1) * (m * D + m * D) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
            (Γ n).lintegral_pair_fst hmeas, (Γ n).lintegral_pair_snd hmeas]
      _ = 2 ^ (max 1 p - 1) * 2 ^ (1 : ℝ) * (m * D) := by rw [ENNReal.rpow_one]; ring
      _ = _ := by
          rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]; congr 2; ring
  -- Hölder's inequality
  have hrm : Measurable fun z : X d × X d => riesz d e (z.1 - z.2) :=
    (measurable_riesz e).comp (measurable_fst.sub measurable_snd)
  have hpe1 : 0 < p + e := by linarith
  have h3 : n * τ * m ≤ (n * τ * B) ^ (p / (p + e)) * (2 ^ (max 1 p) * (m * D)) ^ (e / (p + e)) := by
    have hpe' : p / (p + e) + e / (p + e) = 1 := by field_simp
    calc n * τ * m = (Γ n).pair Set.univ := by rw [(Γ n).pair_univ, hm]; ring
      _ = ∫⁻ _z, 1 ∂(Γ n).pair := by simp
      _ = ∫⁻ z, riesz d e (z.1 - z.2) ^ (p / (p + e)) * (‖z.1 - z.2‖ₑ ^ p) ^ (e / (p + e))
            ∂(Γ n).pair := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_lt_top hrm (ne_top_of_le_ne_top (ENNReal.mul_ne_top hnτt hB) h1)]
            with z hz
          have hz0 : ‖z.1 - z.2‖ₑ ≠ 0 := by
            intro h0
            unfold riesz at hz
            rw [h0, ENNReal.zero_rpow_of_neg (by linarith)] at hz
            exact absurd hz (lt_irrefl _)
          unfold riesz
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hz0 eNorm_ne_top]
          have : -e * (p / (p + e)) + p * (e / (p + e)) = 0 := by ring
          rw [this, ENNReal.rpow_zero]
      _ ≤ _ := ENNReal.lintegral_mul_norm_pow_le hrm.aemeasurable (by fun_prop)
          (by positivity) (by positivity) hpe'
      _ ≤ _ := by gcongr
  have h4 := ENNReal.rpow_le_rpow h3 (by positivity : 0 ≤ (p + e) / e)
  have hq : 0 ≤ (p + e) / e := by positivity
  have e1 : ((n : ℝ≥0∞) * τ * m) ^ ((p + e) / e)
      = (n * τ) ^ (p / e) * m ^ (p / e) * (n * τ * m) := by
    rw [show (p + e) / e = p / e + 1 by field_simp,
      ENNReal.rpow_add_of_nonneg _ _ hpe.le zero_le_one, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hpe.le]
  have e2 : ((n * τ * B) ^ (p / (p + e)) * (2 ^ (max 1 p) * (m * D)) ^ (e / (p + e)))
      ^ ((p + e) / e) = (n * τ) ^ (p / e) * B ^ (p / e) * (2 ^ (max 1 p) * (m * D)) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show p / (p + e) * ((p + e) / e) = p / e by field_simp,
      show e / (p + e) * ((p + e) / e) = 1 by field_simp, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hpe.le]
  rw [e1, e2] at h4
  have hc0 : ((n : ℝ≥0∞) * τ) ^ (p / e) * m ≠ 0 := by
    refine mul_ne_zero ?_ hm0
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    push Not
    exact ⟨fun h => absurd h hnτ0, fun h => absurd h hnτt⟩
  have hct : ((n : ℝ≥0∞) * τ) ^ (p / e) * m ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hpe.le hnτt) hmt
  refine (ENNReal.mul_le_mul_iff_right hc0 hct).1 ?_
  calc _ = (n * τ) ^ (p / e) * m ^ (p / e) * (n * τ * m) := by ring
    _ ≤ _ := h4
    _ = _ := by ring

/-- **Moments of the particle number for Riesz costs** (`thm:riesz_number_moments` (ii)):
`∑_{n ≥ 2} Tr(Γₙ) n (n-1)^{p/s} ≤ 2^{max(1,p)} B^{p/s} ∫ |x-a|^p ρ(x) dx`. -/
theorem GC.DiagBound.riesz_moments {e : ℝ} (he : 0 < e) (h : Γ.DiagBound ħ (riesz d e) B)
    (hB : B ≠ ∞) {p : ℝ} (hp : 0 < p) (a : X d) :
    ∑' n : ℕ, (if 2 ≤ n then (Γ n).trace * (n * ((n - 1 : ℕ) : ℝ≥0∞) ^ (p / e)) else 0)
      ≤ 2 ^ (max 1 p) * B ^ (p / e) * ∫⁻ x, ‖x - a‖ₑ ^ p ∂Γ.dens := by
  rw [Γ.lintegral_dens, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  beta_reduce
  split_ifs with hn
  · exact h.riesz_moment_aux he hB hp a n hn
  · exact bot_le

/-! ### The truncated problem -/

/-- The truncated functional `F^ħ_{≤K}(ρ)`, where at most `K` particles are allowed. -/
noncomputable def universalFle (d q : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞) (K : ℕ)
    (ρ : Measure (X d)) : ℝ≥0∞ :=
  ⨅ (Γ : GC d q s) (_ : Γ.tot = 1) (_ : Γ.dens = ρ) (_ : ∀ n ∈ Γ.supp, n ≤ K), Γ.energy ħ w

lemma universalF_le_universalFle (ħ : ℝ) (w : X d → ℝ≥0∞) (K : ℕ) (ρ : Measure (X d)) :
    GC.universalF d q s ħ w ρ ≤ universalFle d q s ħ w K ρ :=
  le_iInf fun Γ => le_iInf fun h1 => le_iInf fun h2 => le_iInf fun _ =>
    iInf_le_of_le Γ (iInf_le_of_le h1 (iInf_le_of_le h2 le_rfl))

/-- If a minimizer has at most `K` particles, the truncated problem has the same value. -/
theorem GC.IsMinimizer.universalFle_eq (h : Γ.IsMinimizer ħ w) {K : ℕ} (hK : ∀ n ∈ Γ.supp, n ≤ K) :
    universalFle d q s ħ w K Γ.dens = GC.universalF d q s ħ w Γ.dens := by
  refine le_antisymm ?_ (universalF_le_universalFle ħ w K _)
  rw [← h.energy_eq]
  exact iInf_le_of_le Γ (iInf_le_of_le h.tot_eq (iInf_le_of_le rfl (iInf_le_of_le hK le_rfl)))

end GCOT
