import GCOT.DoublingSupport
import GCOT.Suppress
import GCOT.Finite
import GCOT.Hardy

/-!
# Consequences of the diagonal estimate for minimizers

`eq:diagonal_estimate`, `cor:exponential_diagonal`, the Riesz application of `thm:support_asymp_doubling`,
`thm:riesz_number_moments` and `prop:unb_positive` for bosons and fermions.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-! ### Small balls and tails of the density -/

lemma GC.dens_ac (Γ : GC d q s) : Γ.dens ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  unfold GC.dens
  rw [Measure.sum_apply _ hA, tsum_eq_zero_iff]
  exact fun n => (Γ n).dens_ac h0

/-- The mass of small balls is uniformly small. -/
lemma exists_small_balls [NeZero d] {ρ : Measure (X d)} [IsFiniteMeasure ρ] (hac : ρ ≪ volume)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ r : ℝ, 0 < r ∧ ∀ x, ρ (Metric.ball x (2 * r)) ≤ ε := by
  have h1 : ∫⁻ x, ρ.rnDeriv volume x ≠ ∞ := (Measure.lintegral_rnDeriv_lt_top ρ volume).ne
  obtain ⟨δ, hδ, h2⟩ := exists_pos_setLIntegral_lt_of_measure_lt h1 hε
  have h3 : Tendsto (fun r : ℝ => volume (Metric.ball (0 : X d) (2 * r))) (𝓝[>] 0) (𝓝 0) := by
    have e : ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal ((2 * r) ^ d) * volume (Metric.ball (0 : X d) 1)
        = volume (Metric.ball (0 : X d) (2 * r)) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : 0 ≤ 2 * r := by have : (0 : ℝ) < r := hr; linarith
      rw [Measure.addHaar_ball volume (0 : X d) hr', finrank_euclideanSpace, Fintype.card_fin]
    refine Tendsto.congr' e ?_
    have h4 : Tendsto (fun r : ℝ => ENNReal.ofReal ((2 * r) ^ d)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r : ℝ => (2 * r) ^ d) (𝓝[>] 0) (𝓝 0) := by
        have h5 : Continuous fun r : ℝ => (2 * r) ^ d := by fun_prop
        have h6 := h5.tendsto 0
        simp only [mul_zero, zero_pow (NeZero.ne d)] at h6
        exact h6.mono_left nhdsWithin_le_nhds
      simpa using ENNReal.tendsto_ofReal this
    have h7 := ENNReal.Tendsto.mul_const (b := volume (Metric.ball (0 : X d) 1)) h4
      (Or.inr measure_ball_lt_top.ne)
    simpa using h7
  obtain ⟨r, hr, hr0⟩ := ((h3.eventually (gt_mem_nhds hδ)).and self_mem_nhdsWithin).exists
  refine ⟨r, hr0, fun x => ?_⟩
  have h4 : volume (Metric.ball x (2 * r)) < δ := by
    rw [Measure.addHaar_ball_center]; exact hr
  have h5 := (h2 _ h4).le
  rwa [← withDensity_apply _ measurableSet_ball, Measure.withDensity_rnDeriv_eq _ _ hac] at h5

/-- The mass is concentrated in a ball, up to a small error. -/
lemma exists_tail {ρ : Measure (X d)} [IsFiniteMeasure ρ] {ε : ℝ≥0∞} (hε : ε ≠ 0) (a : ℝ) :
    ∃ R₀ : ℝ, a ≤ R₀ ∧ ρ (Metric.ball 0 (R₀ / 2))ᶜ ≤ ε := by
  have h1 : Tendsto (fun k : ℕ => ρ (Metric.ball (0 : X d) k)ᶜ) atTop
      (𝓝 (ρ (⋂ k : ℕ, (Metric.ball (0 : X d) k)ᶜ))) := by
    refine tendsto_measure_iInter_atTop
      (fun k => measurableSet_ball.compl.nullMeasurableSet) (fun i j hij => ?_)
      ⟨0, measure_ne_top _ _⟩
    exact Set.compl_subset_compl.2 (Metric.ball_subset_ball (by exact_mod_cast hij))
  have h2 : (⋂ k : ℕ, (Metric.ball (0 : X d) k)ᶜ) = ∅ := by
    rw [← Set.compl_iUnion, Set.compl_empty_iff, Set.eq_univ_iff_forall]
    intro x
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact Set.mem_iUnion.2 ⟨k, by rwa [Metric.mem_ball, dist_zero_right]⟩
  rw [h2, measure_empty] at h1
  obtain ⟨k, hk, hka⟩ := ((h1.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε))).and
    (eventually_ge_atTop ⌈a / 2⌉₊)).exists
  refine ⟨2 * k, ?_, ?_⟩
  · have h3 : a / 2 ≤ ⌈a / 2⌉₊ := Nat.le_ceil _
    have h4 : (⌈a / 2⌉₊ : ℝ) ≤ k := by exact_mod_cast hka
    linarith
  · rw [mul_div_cancel_left₀ _ (two_ne_zero)]; exact hk.le

/-! ### Riesz costs are asymptotically doubling -/

lemma riesz_scale {e : ℝ} (he : 0 < e) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (2 ^ (-e)) * ENNReal.ofReal t ^ (-e) = ENNReal.ofReal (2 * t) ^ (-e) := by
  rcases ht.eq_or_lt with rfl | ht
  · have h1 : ENNReal.ofReal ((2 : ℝ) ^ (-e)) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    rw [mul_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top h1]
  · rw [ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) ht.le]

lemma asympDoubling_riesz {e : ℝ} (he : 0 < e) : AsympDoubling (riesz d e) (2 ^ (-e)) 0 := by
  refine ⟨by positivity, le_rfl, fun t ht => ?_⟩
  calc _ ≤ ENNReal.ofReal (2 ^ (-e)) * ENNReal.ofReal t ^ (-e) := by
        gcongr; exact supW_riesz_le he t
    _ = ENNReal.ofReal (2 * t) ^ (-e) := riesz_scale he ht
    _ ≤ _ := le_infW_riesz he _

lemma longRange_riesz {e : ℝ} (he : 0 < e) (he2 : e ≤ 2) {r R₀ : ℝ} (hr : 0 < r) (hR : 4 * r ≤ R₀) :
    LongRange (riesz d e) (2 ^ (-e)) 0 r R₀ (2 ^ (-e) * (2 * R₀) ^ (2 - e)) := by
  have hR0 : 0 < R₀ := by linarith
  refine ⟨asympDoubling_riesz he, hr, supW_riesz_ne_top he hr, by linarith, hR, by positivity,
    fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  calc ENNReal.ofReal (2 ^ (-e) * (2 * R₀) ^ (2 - e))
      ≤ ENNReal.ofReal (t ^ 2 * (2 * t) ^ (-e)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : t ^ 2 * (2 * t) ^ (-e) = 2 ^ (-e) * t ^ (2 - e) := by
          rw [Real.mul_rpow (by norm_num) ht0.le, Real.rpow_sub ht0, Real.rpow_neg ht0.le,
            Real.rpow_two]
          field_simp
        rw [h1]
        gcongr
    _ = ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (2 * t) ^ (-e) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_rpow_of_pos (by positivity)]
    _ ≤ _ := by gcongr; exact le_infW_riesz he _

variable {ħ : ℝ} {Γ : GC d q s}

/-- **Riesz costs** (the Riesz application of `thm:support_asymp_doubling`): for `w(x) = |x|^{-e}` with `0 < e ≤ 2`, in any dimension `d ≥ 1`,
every minimizer has finitely many particles, for bosons and fermions. -/
theorem riesz_finite_support [NeZero d] {e : ℝ} (he : 0 < e) (he2 : e ≤ 2)
    (h : Γ.IsMinimizer ħ (riesz d e)) : Γ.supp.Finite := by
  have : IsFiniteMeasure Γ.dens := ⟨lt_top_iff_ne_top.2 h.dens_fin⟩
  obtain ⟨r, hr, h1⟩ := exists_small_balls Γ.dens_ac (ε := ENNReal.ofReal (1 / 2)) (by simp)
  obtain ⟨R₀, hR, h2⟩ := exists_tail (ρ := Γ.dens) (ε := 2⁻¹) (by simp) (4 * r)
  exact finite_support_asymp_doubling (measurable_riesz e) (riesz_neg e) h
    (longRange_riesz he he2 hr hR) (by norm_num : (1 / 2 : ℝ) < 1) h1 h2

lemma riesz_one : riesz d 1 = coul := by
  ext1 x; unfold riesz coul; rw [ENNReal.rpow_neg_one]

/-- The Coulomb cost `1/|x|` in any dimension `d ≥ 1`, including `d = 1`. -/
theorem coulomb_finite_support' [NeZero d] (h : Γ.IsMinimizer ħ coul) : Γ.supp.Finite := by
  rw [← riesz_one] at h
  exact riesz_finite_support one_pos one_le_two h

/-! ### The diagonal estimate and its consequences -/

variable {w : X d → ℝ≥0∞} {r κ : ℝ}

/-- **The diagonal estimate** (`eq:diagonal_estimate`), for bosons and fermions. -/
theorem diagonal_estimate (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (h : Γ.IsMinimizer ħ w)
    (hr : 0 < r) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) {N : ℕ} (hN : N ∈ Γ.supp)
    (hN1 : 1 ≤ N) :
    (N : ℝ≥0∞)⁻¹ * ∫⁻ p, w (p.1 - p.2) ∂(Γ.npair N)
      ≤ (Γ.dens Set.univ * supW w r + ENNReal.ofReal (2 * κ * ħ ^ 2 / r ^ 2)) / ENNReal.ofReal (1 - κ)
        + s.bC d * ENNReal.ofReal (ħ ^ 2 / r ^ 2) :=
  (diagBound hw hwe h hr hκ0 hκ hρ).diagonal hw hN hN1

/-- **Particle-number cutoff for Riesz costs** (`thm:riesz_number_moments` (i)). -/
theorem riesz_number_cutoff {e : ℝ} (he : 0 < e) (h : Γ.IsMinimizer ħ (riesz d e)) (hr : 0 < r)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ)
    {S : Set (X d)} (hS : MeasurableSet S) (h0 : Γ.dens Sᶜ = 0) {D : ℝ} (hD0 : 0 < D)
    (hD : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) {n : ℕ} (hn : n ∈ Γ.supp) :
    (n : ℝ≥0∞) ≤ 1 + Γ.Bdiag ħ (riesz d e) r κ (s.bC d) * ENNReal.ofReal (D ^ e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp
  have h1 := (diagBound (measurable_riesz e) (riesz_neg e) h hr hκ0 hκ hρ).riesz_cutoff he hS h0 hD0
    hD hn hn1
  calc (n : ℝ≥0∞) = ((1 + (n - 1) : ℕ) : ℝ≥0∞) := by congr 1; omega
    _ = 1 + ((n - 1 : ℕ) : ℝ≥0∞) := by push_cast; rfl
    _ ≤ _ := by gcongr

/-- **Particle-number moments for Riesz costs** (`thm:riesz_number_moments` (ii)). -/
theorem riesz_number_moments {e : ℝ} (he : 0 < e) (h : Γ.IsMinimizer ħ (riesz d e)) (hr : 0 < r)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ)
    {p : ℝ} (hp : 0 < p) (a : X d) :
    ∑' n : ℕ, (if 2 ≤ n then (Γ n).trace * (n * ((n - 1 : ℕ) : ℝ≥0∞) ^ (p / e)) else 0)
      ≤ 2 ^ (max 1 p) * Γ.Bdiag ħ (riesz d e) r κ (s.bC d) ^ (p / e)
        * ∫⁻ x, ‖x - a‖ₑ ^ p ∂Γ.dens :=
  (diagBound (measurable_riesz e) (riesz_neg e) h hr hκ0 hκ hρ).riesz_moments he
    (GC.Bdiag_ne_top h.dens_fin (supW_riesz_ne_top he hr) hκ (Stat.bC_ne_top s)) hp a

/-- **Costs which are positive close to the origin** (`prop:unb_positive`). -/
theorem unb_positive (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (h : Γ.IsMinimizer ħ w)
    (hr : 0 < r) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) {J : ℕ}
    {A : Fin J → Set (X d)} (hA : ∀ j, MeasurableSet (A j)) (h0 : Γ.dens (⋃ j, A j)ᶜ = 0) {a : ℝ}
    (ha : ∀ j, ∀ x ∈ A j, ∀ y ∈ A j, ‖x - y‖ ≤ a) (hm0 : infW w a ≠ 0) (hmt : infW w a ≠ ∞) {n : ℕ}
    (hn : n ∈ Γ.supp) :
    (n : ℝ≥0∞) ≤ J * (1 + Γ.Bdiag ħ w r κ (s.bC d) / infW w a) :=
  (diagBound hw hwe h hr hκ0 hκ hρ).cells' hw hA h0 ha hm0 hmt hn

/-- **Exponential suppression of close pairs** (`cor:exponential_diagonal`). -/
theorem exponential_diagonal (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (h : Γ.IsMinimizer ħ w)
    (hħ : 0 < ħ) (hr : 0 < r) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) (hM : supW w r ≠ ∞) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ)
    (hm : Γ.Bdiag ħ w r κ (s.bC d) + ENNReal.ofReal δ ≤ infW w (2 * a)) :
    Γ.glaw {c | c.2 ∈ closeSet d c.1 a} ≤ Γ.dens Set.univ * Γ.Bdiag ħ w r κ (s.bC d)
      / ENNReal.ofReal δ * ENNReal.ofReal (Real.exp (-(a * √δ / ħ))) :=
  (diagBound hw hwe h hr hκ0 hκ hρ).suppression_total hħ
    (GC.Bdiag_ne_top h.dens_fin hM hκ (Stat.bC_ne_top s)) ha hδ hm

/-- **Close pairs in the limit `ħ → 0`** (last part of `cor:exponential_diagonal`): for a fixed
density `ρ` with `m(2a) > ρ(ℝ^d) M(r)/(1-κ)`, the probability of a pair at a distance at most `a` is
`O(exp(-c/ħ))`, uniformly over the minimizers. -/
theorem exponential_diagonal_limit (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (ρ : Measure (X d)) (hρf : ρ Set.univ ≠ ∞) (hr : 0 < r) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hρ : ∀ x, ρ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) (hM : supW w r ≠ ∞) {a : ℝ}
    (ha : 0 < a) (hm : ρ Set.univ * supW w r / ENNReal.ofReal (1 - κ) < infW w (2 * a)) :
    ∃ c > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ ħ₀ > 0, ∀ ħ, 0 < ħ → ħ < ħ₀ → ∀ Γ : GC d q s,
      Γ.IsMinimizer ħ w → Γ.dens = ρ →
        Γ.glaw {c | c.2 ∈ closeSet d c.1 a} ≤ C * ENNReal.ofReal (Real.exp (-(c / ħ))) := by
  have hz : ENNReal.ofReal (1 - κ) ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
  set B₀ := ρ Set.univ * supW w r / ENNReal.ofReal (1 - κ) with hB₀
  have hB₀t : B₀ ≠ ∞ := ENNReal.div_ne_top (ENNReal.mul_ne_top hρf hM) hz
  obtain ⟨m, hm1, hm2⟩ := exists_between hm
  have hmt : m ≠ ∞ := ne_top_of_lt hm2
  set δ : ℝ := (m.toReal - B₀.toReal) / 2 with hδd
  have h1 : B₀.toReal < m.toReal := (ENNReal.toReal_lt_toReal hB₀t hmt).2 hm1
  have hδ : 0 < δ := by rw [hδd]; linarith
  have h2 : B₀ + ENNReal.ofReal δ + ENNReal.ofReal δ = m := by
    rw [add_assoc, ← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_toReal hB₀t,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith), ← ENNReal.ofReal_toReal hmt]
    congr 1; rw [hδd]; ring
  -- the kinetic part of the constant tends to zero
  set E : ℝ → ℝ≥0∞ := fun ħ => ENNReal.ofReal (2 * κ * ħ ^ 2 / r ^ 2) / ENNReal.ofReal (1 - κ)
    + s.bC d * ENNReal.ofReal (ħ ^ 2 / r ^ 2) with hE
  have hlim : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have a1 : Tendsto (fun ħ : ℝ => ENNReal.ofReal (2 * κ * ħ ^ 2 / r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have h5 : Continuous fun ħ : ℝ => 2 * κ * ħ ^ 2 / r ^ 2 := by fun_prop
      have h6 := h5.tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at h6
      simpa using ENNReal.tendsto_ofReal (h6.mono_left nhdsWithin_le_nhds)
    have a2 : Tendsto (fun ħ : ℝ => ENNReal.ofReal (ħ ^ 2 / r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have h5 : Continuous fun ħ : ℝ => ħ ^ 2 / r ^ 2 := by fun_prop
      have h6 := h5.tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at h6
      simpa using ENNReal.tendsto_ofReal (h6.mono_left nhdsWithin_le_nhds)
    have a3 := ENNReal.Tendsto.div_const a1 (b := ENNReal.ofReal (1 - κ)) (Or.inr hz)
    have a4 := ENNReal.Tendsto.const_mul (a := s.bC d) a2 (Or.inr (Stat.bC_ne_top s))
    simpa using a3.add a4
  have hev : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), E ħ < ENNReal.ofReal δ :=
    hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))
  obtain ⟨ħ₀, hħ₀, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨a * √δ, by positivity, ρ Set.univ * (B₀ + ENNReal.ofReal δ) / ENNReal.ofReal δ, ?_, ħ₀, hħ₀,
    fun ħ hħ hħ1 Γ hΓ hdens => ?_⟩
  · refine ENNReal.div_ne_top (ENNReal.mul_ne_top hρf (ENNReal.add_ne_top.2
      ⟨hB₀t, ENNReal.ofReal_ne_top⟩)) (ENNReal.ofReal_pos.2 hδ).ne'
  · have h4 : E ħ < ENNReal.ofReal δ := h3 ⟨hħ, hħ1⟩
    have h5 : Γ.Bdiag ħ w r κ (s.bC d) ≤ B₀ + ENNReal.ofReal δ := by
      have e : Γ.Bdiag ħ w r κ (s.bC d) = B₀ + E ħ := by
        unfold GC.Bdiag
        rw [hdens, ENNReal.add_div, add_assoc]
      rw [e]; gcongr
    have h6 : Γ.Bdiag ħ w r κ (s.bC d) + ENNReal.ofReal δ ≤ infW w (2 * a) :=
      (add_le_add_left h5 _).trans (h2.le.trans hm2.le)
    refine (exponential_diagonal hw hwe hΓ hħ hr hκ0 hκ (by rw [hdens]; exact hρ) hM ha hδ h6).trans ?_
    rw [hdens]
    gcongr

end GCOT
