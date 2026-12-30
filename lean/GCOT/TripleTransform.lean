import GCOT.TripleCoordinates
import GCOT.TripleForm

/-!
# From the original state to normalized slices on B

After the three marked positions are split off, the restricted density
measure absorbs the three squared amplitudes. In the potential term the
two sectors meet through the overlap at each exchanged position.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace GCOT.Triple

lemma triple_indicator {n m : ℕ} (B : Set (X 3)) (i : Fin n × Fin m) (k : Fin n)
    (z : Fin n ⊕ Fin m → Pt 3 1) :
    (Swap.tripleSet B i k).indicator (1 : (Fin n ⊕ Fin m → Pt 3 1) → ℝ≥0∞) z =
      B.indicator 1 (z (Sum.inl i.1)).1 * B.indicator 1 (z (Sum.inr i.2)).1 *
      B.indicator 1 (z (Sum.inl k)).1 := by
  by_cases hx : (z (Sum.inl i.1)).1 ∈ B
  · by_cases hy : (z (Sum.inr i.2)).1 ∈ B
    · by_cases hz : (z (Sum.inl k)).1 ∈ B <;> simp [Swap.tripleSet, hx, hy, hz]
    · simp [Swap.tripleSet, hx, hy]
  · simp [Swap.tripleSet, hx]

variable {s : Stat} (Γ : GC 3 1 s) {n m : ℕ} {B : Set (X 3)}

local notation "V" => (X 3 × X 3 × X 3)
local notation "P" => (A Γ n × D Γ m)
local notation "μ₀" => (Measure.prod (μA Γ n) (μD Γ m))
local notation "β₀" => (Measure.prod μ₀ (Measure.prod volume (Measure.prod volume volume)) :
  Measure (P × V))
local notation "ν" => (Measure.restrict (GC.dens Γ) B)
local notation "I" => (Fin (n+2) ⊕ Fin (m+1))
local notation "Z" => ((Comp.Ω (Γ (n+2)) × Comp.Ω (Γ (m+1))) × (I → Pt 3 1))
local notation "μ₁" => (Measure.prod (Comp.μ (Γ (n+2))) (Comp.μ (Γ (m+1))))
local notation "u" => (tens (Comp.ψ (Γ (n+2))) (Comp.ψ (Γ (m+1))))

private def weight (B : Set (X 3)) (v : V) : ℝ≥0∞ :=
  let b := B.indicator (fun x => ENNReal.ofReal (Γ.sqrtD x ^ 2))
  b v.1 * (b v.2.1 * b v.2.2)

private lemma weight_measurable (hB : MeasurableSet B) : Measurable (weight Γ B) := by
  have h := (Γ.measurable_sqrtD.pow_const 2).ennreal_ofReal.indicator hB
  exact (h.comp measurable_fst).mul ((h.comp measurable_snd.fst).mul (h.comp measurable_snd.snd))

private lemma weight_finite (B : Set (X 3)) (v : V) : weight Γ B v < ∞ := by
  have hb (x) : B.indicator (fun x => ENNReal.ofReal (Γ.sqrtD x ^ 2)) x < ∞ := by
    by_cases hx : x ∈ B <;> simp [hx]
  exact ENNReal.mul_lt_top (hb _) (ENNReal.mul_lt_top (hb _) (hb _))

private lemma weight_measure (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B) :
    Measure.prod μ₀ (Measure.prod ν (Measure.prod ν ν)) =
      Measure.withDensity β₀ (fun t => weight Γ B t.2) := by
  let b := B.indicator (fun x => ENNReal.ofReal (Γ.sqrtD x ^ 2))
  have hb : Measurable b := (Γ.measurable_sqrtD.pow_const 2).ennreal_ofReal.indicator hB
  have he : ν = volume.withDensity b := by
    rw [Γ.dens_eq hd, restrict_withDensity hB, ← withDensity_indicator hB]
  have hb' : Measurable fun v : X 3 × X 3 => b v.1 * b v.2 :=
    (hb.comp measurable_fst).mul (hb.comp measurable_snd)
  rw [he, prod_withDensity hb hb, prod_withDensity hb hb']
  exact prod_withDensity_right (weight_measurable Γ hB)

private lemma weight_pos_ae (hB : MeasurableSet B)
    (hp : ∀ᵐ x ∂volume.restrict B, Γ.sqrtD x ≠ 0) :
    ∀ᵐ t ∂β₀, t.2.2.1 ∈ B ∧ t.2.2.2 ∈ B ∧ t.2.1 ∈ B →
      Γ.sqrtD t.2.1 ≠ 0 ∧ Γ.sqrtD t.2.2.1 ≠ 0 ∧ Γ.sqrtD t.2.2.2 ≠ 0 := by
  have h := (ae_restrict_iff' hB).mp hp
  refine Measure.quasiMeasurePreserving_snd.ae (p := fun v : V =>
    v.2.1 ∈ B ∧ v.2.2 ∈ B ∧ v.1 ∈ B →
      Γ.sqrtD v.1 ≠ 0 ∧ Γ.sqrtD v.2.1 ≠ 0 ∧ Γ.sqrtD v.2.2 ≠ 0) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h)]
    with v hz hx hy hv
  exact ⟨hz hv.2.2, hx hv.1, hy hv.2.1⟩

private lemma weight_zero (v : V) (hv : ¬(v.2.1 ∈ B ∧ v.2.2 ∈ B ∧ v.1 ∈ B)) :
    weight Γ B v = 0 := by
  simp only [not_and_or] at hv
  rcases hv with h | h | h <;> simp [weight, h]

private lemma weight_eq (v : V) (hv : v.2.1 ∈ B ∧ v.2.2 ∈ B ∧ v.1 ∈ B) :
    weight Γ B v = ENNReal.ofReal ((Γ.sqrtD v.1 * Γ.sqrtD v.2.1 * Γ.sqrtD v.2.2)^2) := by
  simp only [weight, indicator_of_mem hv.1, indicator_of_mem hv.2.1, indicator_of_mem hv.2.2,
    mul_pow, mul_assoc, ENNReal.ofReal_mul (sq_nonneg _)]

variable (i : Fin (n+2)) (k : Fin (n+1)) (j : Fin (m+1))

/-- The triple mass equals the integral of the squared normalized product. -/
theorem transform_mass (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B)
    (hp : ∀ᵐ x ∂volume.restrict B, Γ.sqrtD x ≠ 0) :
    expect μ₁ u ((Swap.tripleSet B (i,j) (i.succAbove k)).indicator 1) =
      ∫⁻ p, ∫⁻ v, ‖f Γ i k p.1 v.1 v.2.1 * g Γ j p.2 v.2.2‖ₑ^2
        ∂Measure.prod ν (Measure.prod ν ν) ∂μ₀ := by
  have hfin : IsFiniteMeasure Γ.dens := ⟨hd.lt_top⟩
  have hm : Measurable (fun t : P × V => ‖f Γ i k t.1.1 t.2.1 t.2.2.1 *
      g Γ j t.1.2 t.2.2.2‖ₑ ^ 2) :=
    (((measurable_f Γ i k).comp (measurable_fst.fst.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.fst))).mul
      ((measurable_g Γ j).comp (measurable_fst.snd.prodMk measurable_snd.snd.snd))).eNorm.pow_const 2
  have hO : Measurable (fun z : Z => (Swap.tripleSet B (i,j) (i.succAbove k)).indicator
      (1 : (I → Pt 3 1) → ℝ≥0∞) z.2 * ‖u z‖ₑ ^ 2) :=
    ((measurable_one.indicator (Swap.measurableSet_tripleSet _ _ hB)).comp measurable_snd).mul
      ((measurable_tens (Γ (n+2)).meas (Γ (m+1)).meas).eNorm.pow_const 2)
  have hwt : Measurable (fun t : P × V => weight Γ B t.2) :=
    (weight_measurable Γ hB).comp measurable_snd
  unfold expect
  rw [← (measurePreserving_restore Γ i k j).lintegral_comp hO, ← lintegral_prod _ hm.aemeasurable,
    weight_measure Γ hd hB, lintegral_withDensity_eq_lintegral_mul _ hwt hm]
  apply lintegral_congr_ae
  filter_upwards [weight_pos_ae Γ hB hp] with t ht
  by_cases hv : t.2.2.1 ∈ B ∧ t.2.2.2 ∈ B ∧ t.2.1 ∈ B
  · obtain ⟨hz,hx,hy⟩ := ht hv
    have ha : (restore Γ i k j t).2 ∈ Swap.tripleSet B (i,j) (i.succAbove k) :=
      (joint_mem Γ i k j _ _ _ _ _).mpr hv
    rw [indicator_of_mem ha, Pi.one_apply, one_mul, tens_restore Γ i k j t.1 hz hx hy,
      eNorm_smul, mul_pow, Flow.enorm_real_sq]
    exact congrArg (· * _) (weight_eq Γ t.2 hv).symm
  · have ha : (restore Γ i k j t).2 ∉ Swap.tripleSet B (i,j) (i.succAbove k) :=
      mt (joint_mem Γ i k j _ _ _ _ _).mp hv
    simp only [indicator_of_notMem ha, Pi.mul_apply, weight_zero Γ t.2 hv,
      zero_mul]

/-- The signed integral of the original interaction is the integral of the
three-position kernel paired with two evaluations of the overlap. -/
theorem transform_potential {w : X 3 → ℝ≥0∞} {ψ χ : X 3 → ℝ}
    (hd : Γ.dens univ ≠ ∞) (hB : MeasurableSet B)
    (hp : ∀ᵐ x ∂volume.restrict B, Γ.sqrtD x ≠ 0)
    (hψ : tsupport ψ ⊆ B) (hχ : tsupport χ ⊆ B)
    (hi : Integrable (Swap.potential w (i,j) (Swap.triple (i,j) (i.succAbove k) ψ χ) u)
      (Measure.prod μ₁ (confMeas 3 1 I))) :
    let K := fun p => kernel ψ χ (fun z x y => Swap.delta w (i,j) (joint Γ i k j p z x y))
    let F := fun t : P × V => term (K t.1) (overlap (f Γ i k) (g Γ j) t.1) t.2
    Integrable F (Measure.prod μ₀ (Measure.prod ν (Measure.prod ν ν))) ∧
      (∫ z, Swap.potential w (i,j) (Swap.triple (i,j) (i.succAbove k) ψ χ) u z
        ∂Measure.prod μ₁ (confMeas 3 1 I)) =
      ∫ t, F t ∂Measure.prod μ₀ (Measure.prod ν (Measure.prod ν ν)) := by
  intro K F
  let a := Swap.triple (i,j) (i.succAbove k) ψ χ
  let H := Swap.potential w (i,j) a u
  have hm := measurePreserving_restore Γ i k j
  have hw : Measurable (fun t : P × V => weight Γ B t.2) :=
    (weight_measurable Γ hB).comp measurable_snd
  have hf : ∀ᵐ t ∂β₀, weight Γ B t.2 < ∞ := ae_of_all _ fun t => weight_finite Γ B t.2
  have he : (H ∘ restore Γ i k j) =ᵐ[β₀] fun t => (weight Γ B t.2).toReal • F t := by
    filter_upwards [weight_pos_ae Γ hB hp] with t ht
    by_cases hv : t.2.2.1 ∈ B ∧ t.2.2.2 ∈ B ∧ t.2.1 ∈ B
    · obtain ⟨hz,hx,hy⟩ := ht hv
      change a (pos (joint Γ i k j t.1 t.2.1 t.2.2.1 t.2.2.2)) *
          inner ℝ (u ((t.1.1.1.1,t.1.2.1),joint Γ i k j t.1 t.2.1 t.2.2.1 t.2.2.2 ∘ Swap.exchange (i,j)))
            (u (restore Γ i k j (t.1,t.2.1,t.2.2.1,t.2.2.2))) *
          Swap.delta w (i,j) (joint Γ i k j t.1 t.2.1 t.2.2.1 t.2.2.2) = _
      unfold a
      rw [triple_joint, inner_restore Γ i k j t.1 hz hx hy, weight_eq Γ t.2 hv,
        ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
      unfold F K term kernel
      ring
    · have ha : (restore Γ i k j t).2 ∉ Swap.tripleSet B (i,j) (i.succAbove k) :=
        mt (joint_mem Γ i k j _ _ _ _ _).mp hv
      have h0 : a (pos (restore Γ i k j t).2) = 0 :=
        (Swap.triple_eventually_zero _ _ hψ hχ ha).eq_of_nhds
      simp only [Function.comp_apply, H, Swap.potential, h0, weight_zero Γ t.2 hv,
        ENNReal.toReal_zero, zero_mul, zero_smul]
  rw [weight_measure Γ hd hB, integrable_withDensity_iff_integrable_smul' hw hf,
    integral_withDensity_eq_integral_toReal_smul hw hf]
  refine ⟨(hm.integrable_comp_of_integrable hi).congr he, ?_⟩
  have hmap := integral_map (μ := β₀) hm.measurable.aemeasurable
    (f := H) (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hm.map_eq] at hmap
  exact hmap.trans (integral_congr_ae he)

end GCOT.Triple
end
