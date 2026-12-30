import GCOT.TripleGap
import GCOT.TripleMarginal
import GCOT.TripleNormalizedBase

/-!
# Marginal and resampling bounds for normalized slices

Dividing a slice by the square root of the density replaces Lebesgue
measure on B with the particle density on B. For the two-position slice
the estimate in the second coordinate follows by permutation symmetry.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace GCOT.Triple

variable {s : Stat} {Γ : GC 3 1 s} {n m : ℕ} {B : Set (X 3)}
  {γ : ℝ≥0∞}

private lemma dens_restrict (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B) :
    Γ.dens.restrict B = (volume.restrict B).withDensity fun x => ‖Γ.sqrtD x‖ₑ ^ 2 := by
  simp_rw [Γ.dens_eq hd, restrict_withDensity hB, Flow.enorm_real_sq]

private lemma dens_lintegral (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B)
    {h : X 3 → ℝ≥0∞} (hm : Measurable h) :
    (∫⁻ x, h x ∂Γ.dens.restrict B) = ∫⁻ x in B, ‖Γ.sqrtD x‖ₑ ^ 2 * h x := by
  rw [dens_restrict hd hB]
  exact lintegral_withDensity_eq_lintegral_mul _ (Γ.measurable_sqrtD.eNorm.pow_const 2) hm

private lemma smul_g (j : Fin (m+1)) (b : D Γ m) {x : X 3} (hx : Γ.sqrtD x ≠ 0) :
    Γ.sqrtD x • g Γ j b x = (Γ (m+1)).ψ (ins j (b,x)) := by
  rw [Complex.real_smul, g, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx)]

lemma g_mass_le (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B)
    (hpos : ∀ᵐ x ∂volume.restrict B, Γ.sqrtD x ≠ 0) (j : Fin (m+1)) :
    ∀ᵐ x ∂Γ.dens.restrict B, (∫⁻ b, ‖g Γ j b x‖ₑ ^ 2 ∂μD Γ m) ≤ 1 := by
  rw [dens_restrict hd hB]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [hpos, ae_restrict_of_ae (slice_mass_le hd j)] with x hx hm
  refine (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 (eNorm_ne_zero.mpr hx)) (by finiteness)).mp ?_
  rw [mul_one, ← lintegral_const_mul' _ _ (by finiteness)]
  simp_rw [← mul_pow, ← eNorm_smul, smul_g j _ hx]
  rw [← Flow.enorm_real_sq] at hm
  exact hm

private lemma relax_z (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B)
    (hpos : ∀ᵐ x ∂volume.restrict B, Γ.sqrtD x ≠ 0) (k : Fin (n+1))
    {H : D Γ (n+1) → ℝ≥0∞} {F : A Γ n → X 3 → ℝ≥0∞}
    (hH : Measurable H) (hF : ∀ a, Measurable (F a))
    (e : ∀ a z, Γ.sqrtD z ≠ 0 → ‖Γ.sqrtD z‖ₑ ^ 2 * F a z = H (insertZ Γ k (a,z))) :
    (∫⁻ a, ∫⁻ z, F a z ∂Γ.dens.restrict B ∂μA Γ n) ≤ ∫⁻ b, H b ∂μD Γ (n+1) := by
  have hp := measurePreserving_insertZ Γ k
  erw [← hp.lintegral_comp hH, lintegral_prod _ (hH.comp hp.measurable).aemeasurable]
  refine lintegral_mono fun a => ?_
  rw [dens_lintegral hd hB (hF a)]
  refine le_trans ?_ (setLIntegral_le_lintegral B _)
  refine lintegral_mono_ae ?_
  filter_upwards [hpos] with z hz using (e a z hz).le

private lemma smul_f (i : Fin (n+2)) (k : Fin (n+1)) (a : A Γ n)
    {z : X 3} (hz : Γ.sqrtD z ≠ 0) (x : X 3) :
    Γ.sqrtD z • f Γ i k a z x = g Γ i (insertZ Γ k (a,z)) x := by
  rw [Complex.real_smul, f, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz)]
  rfl

lemma f_mass_le (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B)
    (hpos : ∀ᵐ x ∂volume.restrict B, Γ.sqrtD x ≠ 0) (i : Fin (n+2)) (k : Fin (n+1)) :
    ∀ᵐ x ∂Γ.dens.restrict B,
      (∫⁻ a, ∫⁻ z, ‖f Γ i k a z x‖ₑ ^ 2 ∂Γ.dens.restrict B ∂μA Γ n) ≤ 1 := by
  filter_upwards [g_mass_le hd hB hpos i] with x hx
  refine le_trans ?_ hx
  refine relax_z hd hB hpos k ?_ ?_ ?_
  · exact ((measurable_g Γ i).comp measurable_prodMk_right).eNorm.pow_const 2
  · intro a
    exact ((measurable_f Γ i k).comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))).eNorm.pow_const 2
  · intro a z hz
    rw [← mul_pow, ← eNorm_smul, smul_f i k a hz x]

private lemma g_distance_eq (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B)
    (hpos : ∀ᵐ x ∂volume.restrict B, Γ.sqrtD x ≠ 0) (j : Fin (m+1)) (b : D Γ m) :
    (∫⁻ x, ∫⁻ y, ‖g Γ j b x - g Γ j b y‖ₑ ^ 2 ∂Γ.dens.restrict B ∂Γ.dens.restrict B) =
    ∫⁻ x in B, ∫⁻ y in B,
      ‖Γ.sqrtD y • (Γ (m+1)).ψ (ins j (b,x)) - Γ.sqrtD x • (Γ (m+1)).ψ (ins j (b,y))‖ₑ ^ 2 := by
  have : IsFiniteMeasure Γ.dens := ⟨hd.lt_top⟩
  have hm := (measurable_g Γ j).comp (measurable_prodMk_left (x := b))
  simp only [Function.comp_def] at hm
  have hxy : Measurable fun p : X 3 × X 3 => ‖g Γ j b p.1 - g Γ j b p.2‖ₑ ^ 2 :=
    ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).eNorm.pow_const 2
  rw [dens_lintegral hd hB hxy.lintegral_prod_right']
  refine lintegral_congr_ae ?_
  filter_upwards [hpos] with x hx
  have hy : Measurable fun y => ‖g Γ j b x - g Γ j b y‖ₑ ^ 2 :=
    (measurable_const.sub hm).eNorm.pow_const 2
  rw [dens_lintegral hd hB hy,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_congr_ae ?_
  filter_upwards [hpos] with y hy
  rw [← mul_pow, ← eNorm_smul, ← mul_pow, ← eNorm_smul, smul_sub, smul_sub,
    smul_comm (Γ.sqrtD x) (Γ.sqrtD y) (g Γ j b x), smul_g j b hx, smul_g j b hy]

lemma g_distance_le (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B)
    (hne : 0 < Γ.dens B) (hpos : ∀ᵐ x ∂volume.restrict B, Γ.sqrtD x ≠ 0)
    (hg : 0 < γ) (hgfin : γ ≠ ∞) (hγ : γ ≤ gap Γ.sqrtD B) (j : Fin (m+1)) :
    (∫⁻ b, ∫⁻ x, ∫⁻ y, ‖g Γ j b x - g Γ j b y‖ₑ ^ 2
      ∂Γ.dens.restrict B ∂Γ.dens.restrict B ∂μD Γ m) ≤
       2 * Γ.dens B * (∫⁻ x in B, Γ.theta x) / γ := by
  have he : (∫⁻ x in B, ‖Γ.sqrtD x‖ₑ ^ 2) = Γ.dens B := by
    rw [Γ.dens_eq hd, withDensity_apply _ hB]
    exact lintegral_congr fun x => Flow.enorm_real_sq _
  have hu : Swap.Regular (Γ (m+1)).μ (Γ (m+1)).ψ :=
    ⟨(Γ (m+1)).meas, (Γ (m+1)).fin, ne_top_of_le_ne_top hk
      (le_tsum (fun n => (Γ n).kinetic) (m+1))⟩
  have h := resample_bound _ j hu (Γ.reg_sqrtD hk hd) hB (he.symm ▸ hne) hg hgfin hγ
  rw [he] at h
  refine le_trans ?_ (h.trans (ENNReal.div_le_div_right
    (mul_le_mul_right (G_le hk hd hB j) _) γ))
  have hp := measurePreserving_ins (d := 3) (q := 1) j (Γ (m+1)).μ
  have hJ := measurable_resample_cost j hu.meas Γ.measurable_sqrtD hB
  erw [← hp.lintegral_comp hJ, lintegral_prod _ (hJ.comp hp.measurable).aemeasurable]
  refine le_of_eq (lintegral_congr fun b => ?_)
  exact (g_distance_eq hd hB hpos j b).trans
    (lintegral_reinsert_cost (u := (Γ (m+1)).ψ) (r := Γ.sqrtD) (Equiv.refl _) j hB b).symm

private lemma measurable_distance {P : Type} [MeasurableSpace P] {v : P → X 3 → ℂ}
    {ν : Measure (X 3)} [SFinite ν] (hm : Measurable fun p : P × X 3 => v p.1 p.2) :
    Measurable fun p => ∫⁻ x, ∫⁻ y, ‖v p x - v p y‖ₑ ^ 2 ∂ν ∂ν := by
  have hxy : Measurable fun p : (P × X 3) × X 3 => ‖v p.1.1 p.1.2 - v p.1.1 p.2‖ₑ ^ 2 :=
    ((hm.comp measurable_fst).sub
      (hm.comp (measurable_fst.fst.prodMk measurable_snd))).eNorm.pow_const 2
  exact hxy.lintegral_prod_right'.lintegral_prod_right'

lemma f_distance_x_le (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B)
    (hne : 0 < Γ.dens B) (hpos : ∀ᵐ x ∂volume.restrict B, Γ.sqrtD x ≠ 0)
    (hg : 0 < γ) (hgfin : γ ≠ ∞) (hγ : γ ≤ gap Γ.sqrtD B) (i : Fin (n+2)) (k : Fin (n+1)) :
    (∫⁻ a, ∫⁻ z, ∫⁻ x, ∫⁻ y, ‖f Γ i k a z x - f Γ i k a z y‖ₑ ^ 2
        ∂Γ.dens.restrict B ∂Γ.dens.restrict B ∂Γ.dens.restrict B ∂μA Γ n) ≤
      2 * Γ.dens B * (∫⁻ x in B, Γ.theta x) / γ := by
  have : IsFiniteMeasure Γ.dens := ⟨hd.lt_top⟩
  refine le_trans ?_ (g_distance_le hk hd hB hne hpos hg hgfin hγ i)
  refine relax_z hd hB hpos k (measurable_distance (measurable_g Γ i)) ?_ ?_
  · intro a
    have hm := (measurable_f Γ i k).comp (measurable_prodMk_left (x := a))
    simp only [Function.comp_def] at hm
    exact measurable_distance (v := f Γ i k a) (ν := Γ.dens.restrict B) hm
  · intro a z hz
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_congr fun y => ?_
    rw [← mul_pow, ← eNorm_smul, smul_sub, smul_f i k a hz, smul_f i k a hz]

private lemma swap_insert2 (i : Fin (n+2)) (k : Fin (n+1)) (a : A Γ n) (z x : X 3) :
    (insert2 Γ i k (a,x,z)).2 ∘ Equiv.swap i (i.succAbove k) =
      (insert2 Γ i k (a,z,x)).2 := by
  ext1 l
  by_cases hl : l = i
  · subst l
    simp only [Function.comp_apply, Equiv.swap_apply_left, insert2, insertZ, ins,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hl
  by_cases hb : b = k
  · subst b
    simp only [Function.comp_apply, Equiv.swap_apply_right, insert2, insertZ, ins,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hl (Fin.succAbove_right_injective.ne hb)]
  obtain ⟨c,rfl⟩ := Fin.exists_succAbove_eq hb
  simp only [insert2, insertZ, ins, Fin.insertNth_apply_succAbove]

private lemma swap_f (i : Fin (n+2)) (k : Fin (n+1)) (a : A Γ n) (z x : X 3) :
    f Γ i k a z x = s.sgn (Equiv.swap i (i.succAbove k)) * f Γ i k a x z := by
  have he := (Γ (n+2)).symm (Equiv.swap i (i.succAbove k)) a.1.1
    (insert2 Γ i k (a,x,z)).2
  rw [swap_insert2 i k a z x] at he
  change (Γ (n+2)).ψ (insert2 Γ i k (a,z,x)) =
    s.sgn _ * (Γ (n+2)).ψ (insert2 Γ i k (a,x,z)) at he
  rw [f, f, he]
  ring

lemma f_distance_z_le (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B)
    (hne : 0 < Γ.dens B) (hpos : ∀ᵐ x ∂volume.restrict B, Γ.sqrtD x ≠ 0)
    (hg : 0 < γ) (hgfin : γ ≠ ∞) (hγ : γ ≤ gap Γ.sqrtD B) (i : Fin (n+2)) (k : Fin (n+1)) :
    (∫⁻ a, ∫⁻ x, ∫⁻ z, ∫⁻ t, ‖f Γ i k a z x - f Γ i k a t x‖ₑ ^ 2
        ∂Γ.dens.restrict B ∂Γ.dens.restrict B ∂Γ.dens.restrict B ∂μA Γ n) ≤
      2 * Γ.dens B * (∫⁻ x in B, Γ.theta x) / γ := by
  refine le_trans ?_ (f_distance_x_le hk hd hB hne hpos hg hgfin hγ i k)
  refine lintegral_mono fun a => lintegral_mono fun x =>
    lintegral_mono fun z => lintegral_mono fun t => ?_
  rw [swap_f i k a z x, swap_f i k a t x, ← mul_sub, eNorm_mul, Stat.enorm_sgn, one_mul]

end GCOT.Triple
end
