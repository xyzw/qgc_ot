import GCOT.CanDiag
import GCOT.Suppress
import GCOT.Hardy

/-! Exponential suppression in the canonical problem at independent inner and outer radii. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GCOT

variable {d q N : ℕ} {s : Stat} {ħ r R p a t δ : ℝ} {w : X d → ℝ≥0∞}

/-- The canonical estimate for the probability of any pair at distance at most `a`.
The barrier need only hold up to an arbitrary `t > a`. -/
theorem canonical_exponential (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {C : Comp d q s N} (h : C.IsCanonical ħ w) (hs : CanScale C r R p)
    (hħ : 0 < ħ) (hM : supW w r ≠ ∞) (ha : 0 < a) (hat : a < t) (hδ : 0 < δ)
    (hm : canB N s ħ w r R p + ENNReal.ofReal δ ≤ infW w t) :
    C.plaw (closeSet d N a) ≤ N * canB N s ħ w r R p / ENNReal.ofReal δ *
      ENNReal.ofReal (Real.exp (-((t - a) * √δ / ħ))) := by
  have hδ0 := (ENNReal.ofReal_pos.2 hδ).ne'
  have key := (canonical_diagBound hw hwe h hs).suppression_strip hħ (canB_ne_top hM) ha hat hδ hm N
  rw [GC.single_same, h.trace_eq, mul_one] at key
  rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.mul_le_iff_le_inv hδ0 ENNReal.ofReal_ne_top]
  exact key

/-- Uniform semiclassical suppression over all canonical minimizers with the stated
concentration bound. The constants do not depend on the choice of density. -/
theorem canonical_exponential_limit (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (q : ℕ) (s : Stat) (hr : 0 < r) (hrR : r < R) (hp0 : 0 ≤ p) (hp : 2 * p < 1)
    (hM : supW w r ≠ ∞) (ha : 0 < a) (hat : a < t)
    (hm : 2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r < infW w t) :
    ∃ c > 0, ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∃ ħ₀ > 0, ∀ ħ, 0 < ħ → ħ < ħ₀ → ∀ C : Comp d q s N,
      C.IsCanonical ħ w → (∀ x, ((N - 1 : ℕ) : ℝ≥0∞) * C.dens (Metric.ball x R) ≤
        (N : ℝ≥0∞) * ENNReal.ofReal p) →
      C.plaw (closeSet d N a) ≤ D * ENNReal.ofReal (Real.exp (-(c / ħ))) := by
  set B₀ := 2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r
  have hB₀t : B₀ ≠ ∞ := ne_top_of_lt hm
  obtain ⟨m, hm1, hm2⟩ := exists_between hm
  have hmt : m ≠ ∞ := ne_top_of_lt hm2
  set δ : ℝ := (m.toReal - B₀.toReal) / 2 with hδd
  have h1 : B₀.toReal < m.toReal := (ENNReal.toReal_lt_toReal hB₀t hmt).2 hm1
  have hδ : 0 < δ := by rw [hδd]; linarith
  have h2 : B₀ + ENNReal.ofReal δ + ENNReal.ofReal δ = m := by
    rw [add_assoc, ← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_toReal hB₀t,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith), ← ENNReal.ofReal_toReal hmt]
    congr 1; rw [hδd]; ring
  let E : ℝ → ℝ≥0∞ := fun ħ => 2 * s.bC d * ENNReal.ofReal (ħ ^ 2 / r ^ 2) +
    ENNReal.ofReal (ħ ^ 2) * ENNReal.ofReal (4 * p / ((1 - 2 * p) * (R - r) ^ 2))
  have hlim : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have hsq : Tendsto (fun ħ : ℝ => ħ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using hid.pow 2
    have h₁ := ENNReal.Tendsto.const_mul (a := 2 * s.bC d)
      (ENNReal.tendsto_ofReal (hsq.div_const (r ^ 2)))
      (Or.inr (ENNReal.mul_ne_top (by norm_num) s.bC_ne_top))
    have h₂ := ENNReal.Tendsto.mul_const
      (b := ENNReal.ofReal (4 * p / ((1 - 2 * p) * (R - r) ^ 2)))
      (ENNReal.tendsto_ofReal hsq) (Or.inr ENNReal.ofReal_ne_top)
    simpa [E] using h₁.add h₂
  have hev : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), E ħ < ENNReal.ofReal δ :=
    hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))
  obtain ⟨ħ₀, hħ₀, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hgap := sub_pos.2 hat
  refine ⟨(t - a) * √δ, by positivity, N * (B₀ + ENNReal.ofReal δ) / ENNReal.ofReal δ, ?_,
    ħ₀, hħ₀, fun ħ hħ hħ1 C h hρ => ?_⟩
  · exact ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
      (ENNReal.add_ne_top.2 ⟨hB₀t, ENNReal.ofReal_ne_top⟩)) (ENNReal.ofReal_pos.2 hδ).ne'
  · have hs : CanScale C r R p := ⟨h.trace_eq, hr, hrR, hp0, hp, hρ⟩
    have h4 : E ħ < ENNReal.ofReal δ := h3 ⟨hħ, hħ1⟩
    have h5 : canB N s ħ w r R p ≤ B₀ + ENNReal.ofReal δ := by
      rw [canB, add_assoc]
      exact add_le_add le_rfl h4.le
    have h6 : canB N s ħ w r R p + ENNReal.ofReal δ ≤ infW w t :=
      (add_le_add_left h5 _).trans (h2.le.trans hm2.le)
    refine (canonical_exponential hw hwe h hs hħ hM ha hat hδ h6).trans ?_
    gcongr

lemma supW_coul_le (hr : 0 < r) : supW (coul (d := d)) r ≤ ENNReal.ofReal (1 / r) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos hr]
  refine iSup₂_le fun x hx => ?_
  rw [coul, ← ofReal_norm]
  exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hx)

lemma le_infW_coul (ht : 0 < t) : ENNReal.ofReal (1 / t) ≤ infW (coul (d := d)) t := by
  rw [one_div, ENNReal.ofReal_inv_of_pos ht]
  refine le_iInf₂ fun x hx => ?_
  rw [coul, ← ofReal_norm]
  exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hx)

/-- For Coulomb repulsion any width strictly below `R / (2 (N - 1))` is admissible. -/
theorem canonical_coulomb_limit (d q : ℕ) (s : Stat) (hN : 2 ≤ N)
    (hp0 : 0 ≤ p) (hp : 2 * p < 1) (ha : 0 < a)
    (haR : a < R / (2 * ((N - 1 : ℕ) : ℝ))) :
    ∃ c > 0, ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∃ ħ₀ > 0, ∀ ħ, 0 < ħ → ħ < ħ₀ → ∀ C : Comp d q s N,
      C.IsCanonical ħ coul → (∀ x, ((N - 1 : ℕ) : ℝ≥0∞) * C.dens (Metric.ball x R) ≤
        (N : ℝ≥0∞) * ENNReal.ofReal p) →
      C.plaw (closeSet d N a) ≤ D * ENNReal.ofReal (Real.exp (-(c / ħ))) := by
  have hn : 0 < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  obtain ⟨t, hat, ht⟩ := exists_between haR
  have ht0 := ha.trans hat
  obtain ⟨r, htr, hrR⟩ := exists_between ((lt_div_iff₀ (by positivity)).1 ht)
  have hr : 0 < r := lt_trans (by positivity) htr
  refine canonical_exponential_limit measurable_coul coul_neg q s hr hrR hp0 hp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (supW_coul_le hr)) ha hat ?_
  have hgap : 2 * ((N - 1 : ℕ) : ℝ) * (1 / r) < 1 / t := by
    rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ hr ht0]
    linarith
  have hgap' := (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 ht0)).2 hgap
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, show ENNReal.ofReal 2 = 2 by norm_num] at hgap'
  exact lt_of_le_of_lt (mul_le_mul_right (supW_coul_le hr) _)
    (lt_of_lt_of_le hgap' (le_infW_coul ht0))

end GCOT
