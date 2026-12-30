import GCOT.NecTwo

/-!
# The abstract form of `thm:necessity`

If the tubes have a trial state of energy `< -Λ`, where `Λ ≥ κ` and `-κ` is a lower bound on the energy per particle, then there are minimizers with
the support `{1,N}` where `N > Λ/κ`.
-/

open MeasureTheory Filter Topology Set Laplacian
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d q : ℕ} {s : Stat}

section abs

variable {ħ κ r₀ R : ℝ} {B γ : X d → ℝ}

/-- Removing the truncation of the external potential. -/
lemma trial_trunc (D : NecData d ħ κ B γ r₀ R) {L : ℕ} (C : Comp d q s L) (hC : C.dens {x | B x ≠ 0}ᶜ = 0) (hF : C.FinE (potW ħ B)) {E : ℝ}
    (hE : C.eV ħ (potW ħ B) < E) : ∃ m : ℝ, 0 ≤ m ∧ C.FinE (potT ħ B m) ∧ C.eV ħ (potT ħ B m) < E := by
  have hae : ∀ᵐ x ∂C.dens, B x ≠ 0 := hC
  have hb : ∀ m : ℝ, 0 ≤ m → ∀ᵐ x ∂C.dens, ‖potT ħ B m x‖ ≤ ‖potW ħ B x‖ := fun m hm => by
    filter_upwards [hae] with x hx
    unfold potT; rw [ite_eq_right hx, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total (potW ħ B x) (-m) with h | h
    · rw [max_eq_right h, abs_neg, abs_of_nonneg hm, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left h]
  have hF' : ∀ m : ℝ, 0 ≤ m → C.FinE (potT ħ B m) := fun m hm =>
    ⟨hF.kin, hF.cost, hF.pot.norm.mono' (D.measurable_potT m).aestronglyMeasurable (hb m hm)⟩
  have hlim : Tendsto (fun k : ℕ => ∫ x, potT ħ B k x ∂C.dens) atTop (𝓝 (∫ x, potW ħ B x ∂C.dens)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖potW ħ B x‖) (fun k => (D.measurable_potT k).aestronglyMeasurable) hF.pot.norm
      (fun k => hb k (Nat.cast_nonneg k)) ?_
    filter_upwards [hae] with x hx
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge (-potW ħ B x)
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have h1 : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    unfold potT; rw [ite_eq_right hx, max_eq_left (by linarith)]
  have hlim2 : Tendsto (fun k : ℕ => C.eV ħ (potT ħ B k)) atTop (𝓝 (C.eV ħ (potW ħ B))) := (hlim.const_add _).add_const _
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim2).2 E hE).exists
  exact ⟨k, Nat.cast_nonneg k, hF' k (Nat.cast_nonneg k), hk⟩

/-- **The abstract form of `thm:necessity`.** -/
theorem nec_abstract (D : NecData d ħ κ B γ r₀ R) (hR : 0 < R) (σ₀ : Fin q) {Λ : ℝ} (hΛ : κ ≤ Λ)
    (trial : ∃ (L : ℕ) (C : Comp d q s L), C.trace = 1 ∧ C.dens {x | B x ≠ 0}ᶜ = 0 ∧ C.FinE (potW ħ B) ∧ C.eV ħ (potW ħ B) < -Λ) :
    ∃ (N : ℕ) (C₁ : Comp d q s 1) (CN : Comp d q s N), Λ < κ * N ∧ C₁.trace = 1 ∧ CN.trace = 1 ∧
      coulD CN.dens C₁.dens ≤ ENNReal.ofReal (4 * κ * N) ∧ NecOpt ħ C₁ CN := by
  have hκ := D.hκ
  have hr := D.hr
  obtain ⟨L, C, c1, c2, c3, c4⟩ := trial
  obtain ⟨m, hm, c5, c6⟩ := trial_trunc D C c2 c3 c4
  obtain ⟨N, CN, b1, b2, b3, b4, b5⟩ := D.exists_opt (s := s) (q := q) hm hR (hκ.le.trans hΛ) ⟨L, C, c1, c2, c5, c6⟩
  set μ₀ : ℝ := -CN.eV ħ (potT ħ B m) with hμ₀
  have hμΛ : Λ < μ₀ := by linarith
  have hμ : κ < μ₀ := by linarith
  have hμ0 : 0 < μ₀ := by linarith
  set δ : ℝ := min (r₀ / 2) (1 / (4 * μ₀)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ1 : δ ≤ r₀ / 2 := min_le_left _ _
  have hδ2 : μ₀ < 1 / (2 * δ) := by
    have h1 : δ ≤ 1 / (4 * μ₀) := min_le_right _ _
    rw [lt_div_iff₀ (by linarith)]
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  obtain ⟨b₀, e1, e2, e3, e4, e5⟩ := exists_bump (0 : X d) hδ0
  have E : NecBump d b₀ δ := ⟨hδ0, contDiff_infty.1 e1 2, e4, e2, fun x => by rw [e3 x]; simp, e5⟩
  have hopt : ∀ (n : ℕ) (C' : Comp d q s n), C'.trace = 1 → C'.dens {x | B x ≠ 0}ᶜ = 0 → C'.FinE (potT ħ B m) → -μ₀ ≤ C'.eV ħ (potT ħ B m) :=
    fun n C' h1 h2 h3 => by rw [hμ₀, neg_neg]; exact b5 n C' h1 h2 h3
  obtain ⟨C₁, a1, a2, a3, a4⟩ := E.exists_comp (s := s) (ħ := ħ) (m := m) (μ₀ := μ₀) (B := B) σ₀
  -- the number of particles
  obtain ⟨l1, l2⟩ := D.lower CN b2 (fun x hx => NecData.potW_le hx m) b3
  have l3 : 0 ≤ ∫ x, 1 / ‖x‖ ∂CN.dens := integral_nonneg fun x => by positivity
  have l4 : 0 ≤ (CN.cost coul).toReal := ENNReal.toReal_nonneg
  rw [b1, ENNReal.toReal_one, mul_one] at l2
  have hN1 : Λ < κ * N := by linarith
  have hN2 : 1 < N := by
    have h1 : κ * 1 < κ * N := by linarith
    exact_mod_cast lt_of_mul_lt_mul_left h1 hκ.le
  have hae : ∀ᵐ x ∂CN.dens, B x ≠ 0 := b2
  have hae1 : ∀ᵐ x ∂C₁.dens, b₀ x ≠ 0 := a2
  -- the external potentials
  have hv : ∀ᵐ x ∂CN.dens, potT ħ B m x = potV ħ B m b₀ μ₀ x := by
    filter_upwards [hae] with x hx
    unfold potV; rw [ite_eq_left (b₀_zero D E hδ1 hx)]
  have b3' : CN.FinE (potV ħ B m b₀ μ₀) := ⟨b3.kin, b3.cost, b3.pot.congr hv⟩
  have b4' : CN.eV ħ (potV ħ B m b₀ μ₀) = -μ₀ := by
    have h1 : CN.eV ħ (potV ħ B m b₀ μ₀) = CN.eV ħ (potT ħ B m) := by unfold Comp.eV; rw [integral_congr_ae hv]
    rw [h1]; linarith
  refine ⟨N, C₁, CN, hN1, a1, b1, ?_, necOpt_of D E hδ1 hμ hδ2 hopt a1 a2 a3 a4 hN2 b1 b2 b3' b4'⟩
  -- the mutual interaction
  have h1 : coulD CN.dens C₁.dens ≤ ∫⁻ x, ENNReal.ofReal (2 * (1 / ‖x‖)) ∂CN.dens := by
    unfold coulD
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with x hx
    have h2 : ∀ᵐ y ∂C₁.dens, coul (x - y) ≤ ENNReal.ofReal (2 * (1 / ‖x‖)) := by
      filter_upwards [hae1] with y hy
      have h3 := (E.supp y).1 hy
      have h4 := D.low x hx
      have h5 := norm_sub_norm_le x y
      have h6 : 0 < ‖x‖ / 2 := by linarith
      have h7 : 2 * (1 / ‖x‖) = (‖x‖ / 2)⁻¹ := by rw [inv_div]; ring
      unfold coul
      rw [h7, ENNReal.ofReal_inv_of_pos h6, ← ofReal_norm]
      exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (by linarith))
    refine (lintegral_mono_ae h2).trans ?_
    rw [lintegral_const, C₁.dens_univ, a1]; simp
  refine h1.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (l1.const_mul 2) (ae_of_all _ fun x => by positivity), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end abs

end GCOT
