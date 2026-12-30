import GCOT.UEG
import GCOT.Riesz

/-!
# The finite-volume uniform electron gas

`thm:bounded_density_fluctuations` for minimizers, and `cor:ueg_charge`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {q : ℕ} {σ : Stat} {ħ : ℝ} {Γ : GC 3 q σ}

/-! ### The theorem for minimizers -/

/-- **`thm:bounded_density_fluctuations`**, the inequality `eq:bounded_density_sector`, for bosons
and fermions. -/
theorem bounded_density_sector (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul) {ρb : ℝ} (hρb : 0 < ρb)
    (hρ : Γ.dens ≤ ENNReal.ofReal ρb • volume) :
    Summable (fun k : ℕ => (Γ k).trace.toReal * ((k : ℝ) - (Γ.dens univ).toReal) ^ 2) ∧
    ∀ n ∈ Γ.supp, ((n : ℝ) - (Γ.dens univ).toReal) ^ 2
        + ∑' k : ℕ, (Γ k).trace.toReal * ((k : ℝ) - (Γ.dens univ).toReal) ^ 2
      ≤ GC.uegA ħ ρb * (n + (Γ.dens univ).toReal) :=
  (exchangeBound_coulomb h).bounded_density_sector hħ.le h.tot_eq h.dens_fin
    (ne_top_of_le_ne_top h.energy_fin le_add_self) hρb hρ

/-- **`thm:bounded_density_fluctuations`**, the variance: `V ≤ A λ`. -/
theorem bounded_density_variance (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul) {ρb : ℝ} (hρb : 0 < ρb)
    (hρ : Γ.dens ≤ ENNReal.ofReal ρb • volume) :
    ∑' k : ℕ, (Γ k).trace.toReal * ((k : ℝ) - (Γ.dens univ).toReal) ^ 2
      ≤ GC.uegA ħ ρb * (Γ.dens univ).toReal := by
  obtain ⟨hs, hn⟩ := bounded_density_sector hħ h hρb hρ
  set P := (Γ.dens univ).toReal
  set V := ∑' k : ℕ, (Γ k).trace.toReal * ((k : ℝ) - P) ^ 2
  have h1 := GC.hasSum_trace h.tot_eq
  have h2 := GC.hasSum_number h.dens_fin
  have h3 : HasSum (fun k : ℕ => (Γ k).trace.toReal * ((k : ℝ) - P) ^ 2
      + V * (Γ k).trace.toReal) (V + V * 1) := hs.hasSum.add (h1.mul_left V)
  have h4 : HasSum (fun k : ℕ => GC.uegA ħ ρb * ((k : ℝ) * (Γ k).trace.toReal)
      + GC.uegA ħ ρb * P * (Γ k).trace.toReal) (GC.uegA ħ ρb * P + GC.uegA ħ ρb * P * 1) :=
    (h2.mul_left _).add (h1.mul_left _)
  have h5 := hasSum_le (fun k => ?_) h3 h4
  · linarith
  · by_cases hk : k ∈ Γ.supp
    · have := mul_le_mul_of_nonneg_left (hn k hk) (ENNReal.toReal_nonneg (a := (Γ k).trace))
      linarith
    · have h0 : (Γ k).trace = 0 := by simpa [GC.mem_supp] using hk
      simp [h0]

/-- **`thm:bounded_density_fluctuations`**, the support: `Supp(Γ) ⊂ I_{λ,A}`. -/
theorem bounded_density_window (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul) {ρb : ℝ} (hρb : 0 < ρb)
    (hρ : Γ.dens ≤ ENNReal.ofReal ρb • volume) {n : ℕ} (hn : n ∈ Γ.supp) :
    |(n : ℝ) - ((Γ.dens univ).toReal + GC.uegA ħ ρb / 2)|
      ≤ √(2 * GC.uegA ħ ρb * (Γ.dens univ).toReal + GC.uegA ħ ρb ^ 2 / 4) := by
  obtain ⟨-, h1⟩ := bounded_density_sector hħ h hρb hρ
  have h2 := h1 n hn
  have hV : 0 ≤ ∑' k : ℕ, (Γ k).trace.toReal * ((k : ℝ) - (Γ.dens univ).toReal) ^ 2 :=
    tsum_nonneg fun k => by positivity
  refine Real.abs_le_sqrt ?_
  nlinarith

/-! ### The uniform electron gas -/

/-- The distance of the occupied sectors to the average number of particles. -/
lemma window_abs (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul) {ρb : ℝ} (hρb : 0 < ρb)
    (hρ : Γ.dens ≤ ENNReal.ofReal ρb • volume) {n : ℕ} (hn : n ∈ Γ.supp) :
    |(n : ℝ) - (Γ.dens univ).toReal|
      ≤ GC.uegA ħ ρb + √(2 * GC.uegA ħ ρb * (Γ.dens univ).toReal) := by
  have hA := GC.uegA_one_le hħ.le hρb.le
  have hP : 0 ≤ (Γ.dens univ).toReal := ENNReal.toReal_nonneg
  set A := GC.uegA ħ ρb
  set P := (Γ.dens univ).toReal
  have h1 := bounded_density_window hħ h hρb hρ hn
  have h2 : √(2 * A * P + A ^ 2 / 4) ≤ √(2 * A * P) + A / 2 := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have := Real.sq_sqrt (by positivity : 0 ≤ 2 * A * P)
    nlinarith [Real.sqrt_nonneg (2 * A * P)]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- **`cor:ueg_charge`**, first part: for densities `ρ_L ≤ ρ₀` with `∫ ρ_L ≤ c L³` the occupied
sectors are at distance `O(L^{3/2})` of the average, with a constant which depends only on `ħ`, `ρ₀`
and `c`. -/
theorem ueg_sectors (hħ : 0 < ħ) {ρ₀ c : ℝ} (hρ₀ : 0 < ρ₀) (hc : 0 ≤ c) :
    ∃ C : ℝ, ∀ (Γ : GC 3 q σ) (L : ℝ), 1 ≤ L → Γ.IsMinimizer ħ coul →
      Γ.dens ≤ ENNReal.ofReal ρ₀ • volume → (Γ.dens univ).toReal ≤ c * L ^ 3 →
      (∀ n ∈ Γ.supp, |(n : ℝ) - (Γ.dens univ).toReal| ≤ C * L ^ (3 / 2 : ℝ)) ∧
      ∑' k : ℕ, (Γ k).trace.toReal * ((k : ℝ) - (Γ.dens univ).toReal) ^ 2 ≤ C * L ^ 3 := by
  have hA := GC.uegA_one_le hħ.le hρ₀.le
  set A := GC.uegA ħ ρ₀ with hAdef
  refine ⟨A + √(2 * A * c) + A * c, fun Γ L hL h hρ hP => ⟨fun n hn => ?_, ?_⟩⟩
  · have hL0 : 0 < L := by linarith
    have h1 := window_abs hħ h hρ₀ hρ hn
    rw [← hAdef] at h1
    have h32 : (1 : ℝ) ≤ L ^ (3 / 2 : ℝ) := Real.one_le_rpow hL (by norm_num)
    have hsq : √(L ^ 3) = L ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    have h2 : √(2 * A * (Γ.dens univ).toReal) ≤ √(2 * A * c) * L ^ (3 / 2 : ℝ) := by
      rw [← hsq, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      calc _ ≤ 2 * A * (c * L ^ 3) := by gcongr
        _ = _ := by ring
    have h3 : A ≤ A * L ^ (3 / 2 : ℝ) := le_mul_of_one_le_right (by linarith) h32
    have h4 : 0 ≤ A * c * L ^ (3 / 2 : ℝ) := by positivity
    calc _ ≤ _ := h1
      _ ≤ A * L ^ (3 / 2 : ℝ) + √(2 * A * c) * L ^ (3 / 2 : ℝ) + A * c * L ^ (3 / 2 : ℝ) := by linarith
      _ = _ := by ring
  · have h1 := bounded_density_variance hħ h hρ₀ hρ
    rw [← hAdef] at h1
    have hL0 : 0 < L := by linarith
    have h2 : A * (Γ.dens univ).toReal ≤ A * (c * L ^ 3) := by gcongr
    have h3 : 0 ≤ (A + √(2 * A * c)) * L ^ 3 := by positivity
    linarith

/-- The minimization problem restricted to the sectors in a set `I`. -/
noncomputable def universalFon (d q : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞) (I : Set ℕ)
    (ρ : Measure (X d)) : ℝ≥0∞ :=
  ⨅ (Γ : GC d q s) (_ : Γ.tot = 1) (_ : Γ.dens = ρ) (_ : Γ.supp ⊆ I), Γ.energy ħ w

/-- If the support of a minimizer is contained in `I`, the restricted problem has the same value. -/
theorem GC.IsMinimizer.universalFon_eq {d : ℕ} {w : X d → ℝ≥0∞} {Γ : GC d q σ}
    (h : Γ.IsMinimizer ħ w) {I : Set ℕ} (hI : Γ.supp ⊆ I) :
    universalFon d q σ ħ w I Γ.dens = GC.universalF d q σ ħ w Γ.dens := by
  refine le_antisymm ?_ ?_
  · rw [← h.energy_eq]
    exact iInf_le_of_le Γ (iInf_le_of_le h.tot_eq (iInf_le_of_le rfl (iInf_le_of_le hI le_rfl)))
  · exact le_iInf fun Γ => le_iInf fun h1 => le_iInf fun h2 => le_iInf fun _ =>
      iInf_le_of_le Γ (iInf_le_of_le h1 (iInf_le_of_le h2 le_rfl))

/-- The integers of the interval `I_{λ,A}` of `eq:bounded_density_window`. -/
def window (lam A : ℝ) : Set ℕ := {n | |(n : ℝ) - (lam + A / 2)| ≤ √(2 * A * lam + A ^ 2 / 4)}

/-- **`cor:ueg_charge`**, second part: the minimization can be restricted to the sectors in
`I_{λ,A}`. -/
theorem ueg_restricted (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρ : Γ.dens ≤ ENNReal.ofReal ρ₀ • volume) :
    universalFon 3 q σ ħ coul (window (Γ.dens univ).toReal (GC.uegA ħ ρ₀)) Γ.dens
      = GC.universalF 3 q σ ħ coul Γ.dens :=
  h.universalFon_eq fun _ hn => bounded_density_window hħ h hρ₀ hρ hn

/-! ### Smoothed balls -/

/-- The density `ρ₀ 1_{B_{L-2δ}} * χ_δ` with `χ_δ(x) = δ⁻³ χ(x/δ)`. -/
noncomputable def ballD (ρ₀ L δ : ℝ) (χ : X 3 → ℝ≥0∞) (x : X 3) : ℝ≥0∞ :=
  ENNReal.ofReal ρ₀ * ∫⁻ y, (Metric.ball (0 : X 3) (L - 2 * δ)).indicator 1 (x - y)
    * (ENNReal.ofReal (δ ^ 3)⁻¹ * χ (δ⁻¹ • y))

section ball

variable {ρ₀ L δ : ℝ} {χ : X 3 → ℝ≥0∞}

lemma lintegral_rescaled (hχm : Measurable χ) (hχ : ∫⁻ x, χ x = 1) (hδ : 0 < δ) :
    ∫⁻ y, ENNReal.ofReal (δ ^ 3)⁻¹ * χ (δ⁻¹ • y) = 1 := by
  have hd := inv_pos.2 hδ
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h0 := Measure.map_addHaar_smul (volume : Measure (X 3)) hd.ne'
  rw [finrank_euclideanSpace, Fintype.card_fin] at h0
  have h1 : ∫⁻ y : X 3, χ (δ⁻¹ • y) = ENNReal.ofReal |(δ⁻¹ ^ 3)⁻¹| * ∫⁻ y, χ y := by
    rw [← lintegral_map hχm (measurable_const_smul δ⁻¹), h0, lintegral_smul_measure, smul_eq_mul]
  rw [h1, hχ, mul_one, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity)]
  rw [show (δ ^ 3)⁻¹ * ((δ⁻¹) ^ 3)⁻¹ = 1 by field_simp, ENNReal.ofReal_one]

lemma ballD_le (hχm : Measurable χ) (hχ : ∫⁻ x, χ x = 1) (hδ : 0 < δ) (x : X 3) :
    ballD ρ₀ L δ χ x ≤ ENNReal.ofReal ρ₀ := by
  unfold ballD
  calc _ ≤ ENNReal.ofReal ρ₀ * ∫⁻ y, ENNReal.ofReal (δ ^ 3)⁻¹ * χ (δ⁻¹ • y) := by
        refine mul_le_mul_right (lintegral_mono fun y => ?_) _
        refine (mul_le_mul_left (?_ : _ ≤ (1 : ℝ≥0∞)) _).trans (one_mul _).le
        exact indicator_le_self' (fun _ _ => zero_le_one) _
    _ = _ := by rw [lintegral_rescaled hχm hχ hδ, mul_one]

lemma lintegral_ballD (hχm : Measurable χ) (hχ : ∫⁻ x, χ x = 1) (hδ : 0 < δ) :
    ∫⁻ x, ballD ρ₀ L δ χ x = ENNReal.ofReal ρ₀ * volume (Metric.ball (0 : X 3) (L - 2 * δ)) := by
  unfold ballD
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hi : Measurable ((Metric.ball (0 : X 3) (L - 2 * δ)).indicator (1 : X 3 → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_ball
  have hc : Measurable fun y : X 3 => ENNReal.ofReal (δ ^ 3)⁻¹ * χ (δ⁻¹ • y) :=
    (hχm.comp (by fun_prop)).const_mul _
  have hm : Measurable fun p : X 3 × X 3 =>
      (Metric.ball (0 : X 3) (L - 2 * δ)).indicator 1 (p.1 - p.2)
        * (ENNReal.ofReal (δ ^ 3)⁻¹ * χ (δ⁻¹ • p.2)) :=
    (hi.comp (by fun_prop)).mul (hc.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have e : ∀ y : X 3, ∫⁻ x, (Metric.ball (0 : X 3) (L - 2 * δ)).indicator 1 (x - y)
        * (ENNReal.ofReal (δ ^ 3)⁻¹ * χ (δ⁻¹ • y))
      = volume (Metric.ball (0 : X 3) (L - 2 * δ)) * (ENNReal.ofReal (δ ^ 3)⁻¹ * χ (δ⁻¹ • y)) := by
    intro y
    have hi' : Measurable fun x : X 3 => (Metric.ball (0 : X 3) (L - 2 * δ)).indicator
        (1 : X 3 → ℝ≥0∞) (x - y) := hi.comp (by fun_prop)
    rw [lintegral_mul_const _ hi', lintegral_sub_right_eq_self
      (fun x => (Metric.ball (0 : X 3) (L - 2 * δ)).indicator (1 : X 3 → ℝ≥0∞) x) y,
      lintegral_indicator_one measurableSet_ball]
  simp_rw [e]
  rw [lintegral_const_mul _ hc, lintegral_rescaled hχm hχ hδ, mul_one]

end ball

/-- **`cor:ueg_charge`**, third part: for the smoothed balls, with `δ_L = L^{-1/2}`, the occupied
sectors are at distance `O(L^{3/2})` of the charge `ρ₀ |B_L|` of the background. -/
theorem ueg_ball (hħ : 0 < ħ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {χ : X 3 → ℝ≥0∞} (hχm : Measurable χ)
    (hχ : ∫⁻ x, χ x = 1) :
    ∃ C : ℝ, ∀ (Γ : GC 3 q σ) (L : ℝ), 2 ≤ L → Γ.IsMinimizer ħ coul →
      Γ.dens = volume.withDensity (ballD ρ₀ L (L ^ (-(1 / 2) : ℝ)) χ) →
      ∀ n ∈ Γ.supp, |(n : ℝ) - ρ₀ * (volume (Metric.ball (0 : X 3) L)).toReal|
        ≤ C * L ^ (3 / 2 : ℝ) := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC⟩ := ueg_sectors (q := q) (σ := σ) hħ hρ₀
    (by positivity : 0 ≤ ρ₀ * (4 * Real.pi / 3))
  refine ⟨C + 8 * Real.pi * ρ₀, fun Γ L hL h hd n hn => ?_⟩
  have hL0 : 0 < L := by linarith
  set δ : ℝ := L ^ (-(1 / 2) : ℝ) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hδL : 0 ≤ L - 2 * δ := by linarith
  have hvol : ∀ r : ℝ, 0 ≤ r → volume (Metric.ball (0 : X 3) r)
      = ENNReal.ofReal (4 * Real.pi / 3 * r ^ 3) := by
    intro r hr
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hmass : (Γ.dens univ).toReal = ρ₀ * (4 * Real.pi / 3 * (L - 2 * δ) ^ 3) := by
    rw [hd, withDensity_apply _ .univ, Measure.restrict_univ, lintegral_ballD hχm hχ hδ,
      hvol _ hδL, ← ENNReal.ofReal_mul hρ₀.le, ENNReal.toReal_ofReal (by positivity)]
  have hle : Γ.dens ≤ ENNReal.ofReal ρ₀ • volume := by
    rw [hd, ← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun x => ballD_le hχm hχ hδ x)
  have hp3 : (L - 2 * δ) ^ 3 ≤ L ^ 3 := by gcongr; linarith
  have hPle : (Γ.dens univ).toReal ≤ ρ₀ * (4 * Real.pi / 3) * L ^ 3 := by
    rw [hmass, mul_assoc]; gcongr
  have h1 := (hC Γ L (by linarith) h hle hPle).1 n hn
  have h2 : |(Γ.dens univ).toReal - ρ₀ * (volume (Metric.ball (0 : X 3) L)).toReal|
      ≤ 8 * Real.pi * ρ₀ * L ^ (3 / 2 : ℝ) := by
    rw [hvol L hL0.le, ENNReal.toReal_ofReal (by positivity), hmass, abs_sub_comm, abs_of_nonneg]
    · have e : L ^ 2 * δ = L ^ (3 / 2 : ℝ) := by
        rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_add hL0]; norm_num
      rw [← e]
      have h3 : L ^ 3 - (L - 2 * δ) ^ 3 ≤ 6 * (L ^ 2 * δ) := by
        have : 0 ≤ δ ^ 2 * (3 * L - 2 * δ) := by
          have : 0 ≤ 3 * L - 2 * δ := by linarith
          positivity
        nlinarith
      calc _ = ρ₀ * (4 * Real.pi / 3) * (L ^ 3 - (L - 2 * δ) ^ 3) := by ring
        _ ≤ ρ₀ * (4 * Real.pi / 3) * (6 * (L ^ 2 * δ)) := by gcongr
        _ = _ := by ring
    · have : 0 ≤ ρ₀ * (4 * Real.pi / 3) * (L ^ 3 - (L - 2 * δ) ^ 3) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
  calc _ ≤ |(n : ℝ) - (Γ.dens univ).toReal|
        + |(Γ.dens univ).toReal - ρ₀ * (volume (Metric.ball (0 : X 3) L)).toReal| :=
        abs_sub_le _ _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2

end GCOT
