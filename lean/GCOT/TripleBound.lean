import GCOT.TripleAbsorb
import GCOT.TripleComparison
import GCOT.TripleNormalized
import GCOT.PaperExcess

/-!
# Linear lower bound for a fixed pair of tests

We select one ordered triple capturing a fixed fraction of the pair
mass times the one-body mass. Stationarity bounds the signed interaction
by the current. The averaged kernel and the spectral gap bound it from
the other side. The resulting constant is uniform over the sectors.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GCOT.Triple

variable {s : Stat} {Γ : GC 3 1 s} {ħ : ℝ} {w : X 3 → ℝ≥0∞}
    {n m N : ℕ} {B : Set (X 3)} {ψ χ : X 3 → ℝ}

private theorem finish {M P T H S V E : ℝ≥0∞}
    (t : Linear.Tests M.toReal N) (ħ : ℝ) (L : ℝ≥0)
    (hM : M ≠ ∞) (hP : P ≠ ∞) (hH : H ≠ ∞) (hS : S ≠ ∞) (hE : E ≠ ∞)
    (hp : P * M / (N + 1 : ℝ≥0∞)^5 ≤ H) (he : E = 2*M*T / ENNReal.ofReal t.γ)
    (hh : H ≤ 2 * M * S + 2 * E) (hv : V ≤ 12 * M * E)
    (hs : gain M.toReal (2*t.c*t.D) * S.toReal ≤
      ħ^2 * (2 * ((2:ℝ)*N) * 3 * (L:ℝ) * √T.toReal * √H.toReal) +
      loss M.toReal (2*t.c*t.D) (√(kernelBoundSq t)) * V.toReal) :
    ENNReal.ofReal (coef t ħ L) * P ≤ T := by
  have hp' := ENNReal.toReal_mono hH hp
  have he' := congrArg ENNReal.toReal he
  have hf : 2 * M * S ≠ ∞ := by finiteness
  have hf' : 2 * E ≠ ∞ := by finiteness
  have hh' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,hf'⟩) hh
  have hv' := ENNReal.toReal_mono (by finiteness) hv
  rw [ENNReal.toReal_add hf hf'] at hh'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal t.hγ.le,
    ENNReal.toReal_add (ENNReal.natCast_ne_top N) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_natCast] at hp' he' hh' hv'
  have h := ENNReal.ofReal_le_ofReal (coef_absorb t ħ L ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hp' he' hh' hv' hs)
  rw [ENNReal.ofReal_mul (coef_pos t ħ L).le, ENNReal.ofReal_toReal hP] at h
  exact h.trans ENNReal.ofReal_toReal_le

private lemma positive_ae (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B)
    (hac : volume.restrict B ≪ Γ.dens.restrict B) :
    ∀ᵐ x ∂volume.restrict B, Γ.sqrtD x ≠ 0 := by
  apply hac.ae_le
  change ∀ᵐ x ∂Γ.dens.restrict B, Γ.sqrtD x ≠ 0
  rw [Γ.dens_eq hd, restrict_withDensity hB,
    ae_withDensity_iff (Γ.measurable_sqrtD.pow_const 2).ennreal_ofReal]
  exact ae_of_all _ fun x hx h => hx (by simp [h])

private lemma bounds (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B)
    (hne : 0 < Γ.dens B) (hp : ∀ᵐ x ∂volume.restrict B, Γ.sqrtD x ≠ 0)
    {γ : ℝ≥0∞} (hg : 0 < γ) (hgfin : γ ≠ ∞) (hγ : γ ≤ gap Γ.sqrtD B)
    (i : Fin (n+2)) (k : Fin (n+1)) (j : Fin (m+1)) :
    let E := 2 * Γ.dens B * (∫⁻ x in B, Γ.theta x) / γ
    shared Γ B i k j ≠ ∞ ∧
    mass₃ Γ B i k j ≤ 2 * Γ.dens B * shared Γ B i k j + 2 * E ∧
    variation Γ B i k j ≤ 12 * Γ.dens B * E := by
  have : IsFiniteMeasure Γ.dens := ⟨hd.lt_top⟩
  have hb := overlap_bounds (f := f Γ i k) (g := g Γ j) (ν := Γ.dens.restrict B)
    (μA := μA Γ n) (μB := μD Γ m) (measurable_f Γ i k) (measurable_g Γ j)
    (f_mass_le hd hB hp i k) (g_mass_le hd hB hp j)
    (f_distance_x_le hk hd hB hne hp hg hgfin hγ i k)
    (f_distance_z_le hk hd hB hne hp hg hgfin hγ i k)
    (g_distance_le hk hd hB hne hp hg hgfin hγ j)
  rw [Measure.restrict_apply_univ] at hb
  rw [mass₃, transform_mass Γ i k j hd hB hp]
  exact hb

/-- The quantitative lower bound for fixed test data. The reference measure ν
only needs to agree with the state density on B. -/
theorem local_bound {ν : Measure (X 3)} (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w Γ.dens Γ.dens ≠ ∞)
    (hB : MeasurableSet B) (he : Γ.dens.restrict B = ν) (hac : volume.restrict B ≪ ν)
    (hs : ∀ n ∈ Γ.supp, n ≤ N) {t : Linear.Tests (ν.real univ) N}
    (ht : Linear.Realizes t B w t.γ ψ χ) (hg : ENNReal.ofReal t.γ ≤ gap Γ.sqrtD B)
    {L : ℝ≥0} (hl : LipschitzWith L (test3 ψ χ)) :
    ENNReal.ofReal (coef t ħ L) * Γ.pairS (B ×ˢ B) ≤ ∫⁻ x in B, Γ.theta x := by
  subst ν
  rw [Γ.pairS_prod_self hB]
  by_cases hz : Γ.orderedPairs B = 0
  · simp [hz]
  have hd := h.dens_fin
  have hk := h.kinetic_ne_top hħ
  have : IsFiniteMeasure Γ.dens := ⟨hd.lt_top⟩
  have hne : 0 < Γ.dens B := by
    have hm := t.mass_pos
    rw [Measure.real, Measure.restrict_apply_univ] at hm
    exact (ENNReal.toReal_pos_iff.mp hm).1
  have hT : (∫⁻ x in B, Γ.theta x) ≠ ∞ := by
    refine ne_top_of_le_ne_top hk ?_
    rw [Γ.kinetic_eq_weiz_add hk hd]
    exact (setLIntegral_le_lintegral _ _).trans (le_add_self)
  have hp := positive_ae hd hB hac
  obtain ⟨n,m,i,k,j,hn,hm,hP⟩ := select_triple hB hs (pos_iff_ne_zero.mpr hz) hne
  have hγ := ENNReal.ofReal_pos.mpr t.hγ
  obtain ⟨hS,hH,hV⟩ := bounds hk hd hB hne hp hγ ENNReal.ofReal_ne_top hg i k j
  let E := 2 * Γ.dens B * (∫⁻ x in B, Γ.theta x) / ENNReal.ofReal t.γ
  have he : E ≠ ∞ := ENNReal.div_ne_top (by finiteness) hγ.ne'
  have hv : variation Γ B i k j ≠ ∞ := ne_top_of_le_ne_top
    (show 12 * Γ.dens B * E ≠ ∞ by finiteness) hV
  have hc := compare_triple h hħ hw hwe hD hB hp ht hl i k j hn hm hT hS hv
  refine finish (M := (Γ.dens.restrict B) univ) (E := E) t ħ L (measure_ne_top _ _)
    (Γ.orderedPairs_ne_top B h.tot_eq hs) (mass₃_fin i k j) hS he ?_ ?_ ?_ ?_ hc
  · rwa [Measure.restrict_apply_univ]
  · exact congrArg (fun a => 2 * a * (∫⁻ x in B, Γ.theta x) / ENNReal.ofReal t.γ)
      (show (Γ.dens.restrict B) univ = Γ.dens B by rw [Measure.restrict_apply_univ]).symm
  · rwa [Measure.restrict_apply_univ]
  · rwa [Measure.restrict_apply_univ]

end GCOT.Triple
