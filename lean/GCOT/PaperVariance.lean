import GCOT.PaperCoulomb

/-!
# The inverse-square variance bound in three dimensions

The Laplace representation of `uegH` lets us integrate each exponential over
the half-line. The remaining series gives the factor `π² / 12`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GCOT

private lemma laplace_first_moment {r : ℝ} (hr : 0 < r) :
    (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * u) * ENNReal.ofReal (Real.exp (-(r * u))))
      ≤ ENNReal.ofReal (2 / r ^ 2) := by
  have hΓ : Real.Gamma 2 = 1 := by simp
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) hr
  norm_num [hΓ] at h
  have hi : IntegrableOn (fun u => u * Real.exp (-(r * u))) (Ioi 0) := by
    by_contra hbad
    rw [integral_undef hbad] at h
    exact (by positivity : (0 : ℝ) < (r ^ 2)⁻¹).ne h
  have he : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (2 * u) * ENNReal.ofReal (Real.exp (-(r * u))) =
      ENNReal.ofReal (2 / r ^ 2) := by
    have hp : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ 2 * (u * Real.exp (-(r * u))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have : 0 < u := hu
      positivity
    rw [show 2 / r ^ 2 = 2 * (r ^ 2)⁻¹ by ring, ← h, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hi.const_mul 2) hp]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have : 0 < u := hu
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact (lintegral_mono_set Ioc_subset_Ioi_self).trans_eq he

/-- The inverse-square estimate for the remainder of the spherical average. -/
theorem uegH_le_coul_sq {s : ℝ} (hs : 0 < s) (z : X 3) :
    uegH s z ≤ ENNReal.ofReal (Real.pi ^ 2 / 12 * s ^ 2) * coul z ^ 2 := by
  by_cases hz : z = 0
  · rw [hz, coul, eNorm_zero, ENNReal.inv_zero, ENNReal.top_pow (by decide),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsum : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff (f := fun j : ℕ => (1 : ℝ) / j ^ 2)
      (g := Real.pi ^ 2 / 6) 1).2 (by simpa using hasSum_zeta_two)
    simpa using h
  have h := hsum.mul_left (s ^ 2 / (2 * ‖z‖ ^ 2))
  have he : ENNReal.ofReal (Real.pi ^ 2 / 12 * s ^ 2) * coul z ^ 2 =
      ∑' j : ℕ, ENNReal.ofReal (s ^ 2 / (2 * ‖z‖ ^ 2) * (1 / ((j : ℝ) + 1) ^ 2)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) h.summable, h.tsum_eq,
      coul, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hn, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hm : ∀ j : ℕ, Measurable fun u =>
      ENNReal.ofReal (2 * u) * expK (uegT s (u, j)) z := fun j =>
    (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)).mul
      ((measurable_expK_left s z).comp measurable_prodMk_right)
  rw [uegH, lintegral_uegM (measurable_expK_left s z), he]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun j => (hm j).aemeasurable]
  refine tsum_le_tsum fun j => ?_
  let r := ((j : ℝ) + 1) * 2 * ‖z‖ / s
  have hr : 0 < r := by unfold r; positivity
  have harg : ∀ u, uegT s (u, j) * ‖z‖ = r * u := by intro u; unfold uegT r; ring
  simp only [expK, harg]
  refine (laplace_first_moment hr).trans_eq ?_
  congr 1
  unfold r
  field_simp


/-- The inverse-square interaction between two densities. -/
noncomputable def coulSqD (ρ σ : Measure (X 3)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, coul (x - y) ^ 2 ∂σ ∂ρ

lemma mixed_remainder_le {s : ℝ} (hs : 0 < s) (ρ σ : Measure (X 3)) :
    (∫⁻ x, ∫⁻ y, uegH s (x - y) ∂σ ∂ρ)
      ≤ ENNReal.ofReal (Real.pi ^ 2 / 12 * s ^ 2) * coulSqD ρ σ := by
  unfold coulSqD
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y => uegH_le_coul_sq hs _

variable {σ : Stat} {Γ : GC 3 1 σ} {ħ : ℝ}

/-- Summing the sector bounds in the first particle number gives the
inverse-square estimate before optimizing the exchange scale. -/
lemma variance_sq_pre (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul)
    (hD : coulSqD Γ.dens Γ.dens ≠ ∞) {s : ℝ} (hs : 0 < s) :
    (∑' k : ℕ, (Γ k).trace.toReal * ((k : ℝ) - (Γ.dens univ).toReal) ^ 2) - (Γ.dens univ).toReal
      ≤ (Real.pi ^ 2 / 6 * (coulSqD Γ.dens Γ.dens).toReal) * s ^ 2
        + 2 * (ħ ^ 2 * (Γ.dens univ).toReal) / s := by
  set P := (Γ.dens univ).toReal
  set V := ∑' k : ℕ, (Γ k).trace.toReal * ((k : ℝ) - P) ^ 2
  set C := Real.pi ^ 2 / 12 * s ^ 2
  have hc : 0 ≤ C := by unfold C; positivity
  let D := fun k => coulSqD (Γ k).dens Γ.dens
  have hd : ∑' k, D k = coulSqD Γ.dens Γ.dens := by
    unfold coulSqD D
    exact (lintegral_sum_measure _ _).symm
  have hDk : ∀ k, D k ≠ ∞ := fun k =>
    ne_top_of_le_ne_top hD ((le_tsum D k).trans_eq hd)
  have hsD : HasSum (fun k => (D k).toReal) (coulSqD Γ.dens Γ.dens).toReal := by
    have ht := ENNReal.hasSum_toReal (f := D) (hd ▸ hD)
    rwa [← ENNReal.tsum_toReal_eq hDk, hd] at ht
  have hv := (coulomb_variance_three hħ h).1.hasSum
  have hm := (GC.hasSum_number h.dens_fin).add ((GC.hasSum_trace h.tot_eq).mul_left P)
  have hi : V + V * 1 ≤ (1 + 2 * ħ ^ 2 / s) * (P + P * 1)
      + 4 * C * (coulSqD Γ.dens Γ.dens).toReal := by
    refine hasSum_le ?_ (hv.add ((GC.hasSum_trace h.tot_eq).mul_left V))
      ((hm.mul_left _).add (hsD.mul_left _))
    intro k
    by_cases hk : k ∈ Γ.supp
    · have he : (Γ k).trace * coulSqD (Γ.ndens k) Γ.dens = D k :=
        GC.trace_mul_ndens hk _
      have ht : coulSqD (Γ.ndens k) Γ.dens ≠ ∞ := by
        intro ht
        rw [ht, ENNReal.mul_top hk] at he
        exact hDk k he.symm
      have hb := (exchangeBound_coulomb h).coulomb_sector_remainder h.tot_eq h.dens_fin hk hs
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) (mixed_remainder_le hs _ _)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hb
      rw [← he, ENNReal.toReal_mul]
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hb (Γ k).trace.toReal_nonneg).trans
        (le_of_eq ?_)) <;> ring
    · have ht : (Γ k).trace = 0 := by simpa [GC.mem_supp] using hk
      simp only [ht, ENNReal.toReal_zero, zero_mul, mul_zero, add_zero]
      positivity
  unfold C at hi
  simp only [div_eq_mul_inv] at hi ⊢
  linarith

private lemma optimize_cubic {A B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ s : ℝ, 0 < s → A ≤ B * s ^ 2 + 2 * C / s) :
    A ^ 3 ≤ 27 * B * C ^ 2 := by
  by_cases hA : 0 < A
  · rcases hC.eq_or_lt with hC0 | hC0
    · have hc : Tendsto (fun s : ℝ => B * s ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ => B * s ^ 2) := by fun_prop
        simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
      exfalso
      apply hA.not_ge
      refine ge_of_tendsto hc ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [← hC0] using h s hs
    have ha := h (3 * C / A) (by positivity)
    field_simp at ha
    linarith
  have hA' := le_of_not_gt hA
  rw [pow_succ]
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hA').trans (by positivity)

/-- The second variance bound `eq:variance_3D` for a finite inverse-square interaction. -/
theorem coulomb_variance_inverse_sq_of_finite (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul)
    (hD : coulSqD Γ.dens Γ.dens ≠ ∞) :
    ∑' k : ℕ, (Γ k).trace.toReal * ((k : ℝ) - (Γ.dens univ).toReal) ^ 2
      ≤ (Γ.dens univ).toReal + 3 * (Real.pi ^ 2 / 6) ^ (1 / 3 : ℝ)
        * (ħ ^ 2 * (Γ.dens univ).toReal) ^ (2 / 3 : ℝ)
        * (coulSqD Γ.dens Γ.dens).toReal ^ (1 / 3 : ℝ) := by
  rw [add_comm, ← sub_le_iff_le_add]
  refine le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity) ?_
  refine (optimize_cubic (by positivity) (by positivity)
    (fun _ hs => variance_sq_pre hħ h hD hs)).trans_eq ?_
  have he : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hf : ∀ x : ℝ, 0 ≤ x → (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  conv_rhs => rw [mul_pow, mul_pow, mul_pow]
  rw [he _ (by positivity), hf _ (by positivity),
    he _ (by positivity)]
  ring

end GCOT
