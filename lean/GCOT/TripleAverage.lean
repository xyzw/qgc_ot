import GCOT.TripleRows

/-!
# The averaged coefficient of the exchange

The zero mean of ψ removes all interactions with unmarked particles.
The two orientations of the exchange contribute equally.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace GCOT.Triple

open Linear

private lemma integrable_rows {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {ν : Measure Y} {μ : Measure Z} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {F : Z × Y → ℝ} (hm : Measurable F) {C : ℝ}
    (he : ∀ z, MemLp (fun y => F (z,y)) 2 ν ∧ (∫ y, F (z,y)^2 ∂ν) ≤ C) :
    Integrable F (μ.prod ν) := by
  suffices h : MemLp F 2 (μ.prod ν) from h.integrable (by norm_num)
  have h := hm.pow_const 2
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ((integrable_prod_iff h.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z =>
      (he z).1.integrable_sq, ?_⟩)
  refine Integrable.of_bound h.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    C (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (he z).2

variable {N : ℕ} {ν : Measure (X 3)} [IsFiniteMeasure ν] {B : Set (X 3)}
    {w : X 3 → ℝ≥0∞} {ψ χ : X 3 → ℝ} {γ : ℝ} {t : Tests (ν.real univ) N}

private lemma ψ_int (ht : Realizes t B w γ ψ χ) : Integrable ψ ν :=
  Integrable.of_bound ht.ψ_lip.continuous.aestronglyMeasurable t.p
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (ht.ψ_bound x))

private lemma χ_int (ht : Realizes t B w γ ψ χ) : Integrable χ ν :=
  Integrable.of_bound ht.χ_lip.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (ht.χ_bound x).1]
                             exact (ht.χ_bound x).2)

private lemma orientation (ht : Realizes t B w γ ψ χ) {U : X 3 → ℝ} (hu : Integrable U ν) (z : X 3) :
    (∫ p, (ψ p.1 * χ p.2 - χ p.1 * ψ p.2) * ψ z * (U p.1 - U p.2) ∂ν.prod ν) =
      2 * t.c * (ψ z * ∫ x, ψ x * U x ∂ν) := by
  let F := fun p : X 3 × X 3 => (ψ p.1 * U p.1) * χ p.2 - (χ p.1 * U p.1) * ψ p.2
  have h₁ : Integrable (fun x => ψ x * U x) ν :=
    hu.bdd_mul ht.ψ_lip.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (ht.ψ_bound x))
  have h₂ : Integrable (fun x => χ x * U x) ν :=
    hu.bdd_mul ht.χ_lip.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (ht.χ_bound x).1]
                               exact (ht.χ_bound x).2)
  have hi : Integrable F (ν.prod ν) :=
    (h₁.mul_prod (χ_int ht)).sub (h₂.mul_prod (ψ_int ht))
  have hF : (∫ p, F p ∂ν.prod ν) = (∫ x, ψ x * U x ∂ν) * t.c := by
    unfold F
    rw [integral_sub (h₁.mul_prod (χ_int ht)) (h₂.mul_prod (ψ_int ht)),
      integral_prod_mul (fun x => ψ x * U x) χ, integral_prod_mul (fun x => χ x * U x) ψ,
      ht.ψ_mean, ht.mass, mul_zero, sub_zero]
  calc
    _ = ∫ p, ψ z * (F p + F p.swap) ∂ν.prod ν := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [F, Prod.fst_swap, Prod.snd_swap]
      ring
    _ = _ := by
      rw [integral_const_mul,integral_add (g := fun p : X 3 × X 3 => F p.swap) hi hi.swap,integral_prod_swap F,hF]
      ring

theorem kernel_average (ht : Realizes t B w γ ψ χ) (hw : Measurable w)
    {V : X 3 → ℝ} (hvm : Measurable V) (hv : MemLp V 2 ν)
    (he : (∫ x, V x^2 ∂ν) ≤ fieldBound t) :
    Integrable (kernel ψ χ (diff w V)) (ν.prod (ν.prod ν)) ∧
    (∫ v, kernel ψ χ (diff w V) v ∂ν.prod (ν.prod ν)) = 2 * t.c * t.D := by
  have hp := ht.ψ_lip.continuous.measurable
  have hc := ht.χ_lip.continuous.measurable
  have hm : Measurable (kernel ψ χ (diff w V)) := by unfold kernel diff; fun_prop
  have hi := integrable_rows (μ := ν) hm (kernel_estimate ht hw hv he)
  have hw' : Integrable (fun p => (w (p.2-p.1)).toReal) (ν.prod ν) :=
    integrable_rows (hw.comp (measurable_snd.sub measurable_fst)).ennreal_toReal
      (ht.single_row_estimate hw)
  let S := fun p : X 3 × X 3 => ψ p.1 * ψ p.2 * (w (p.2-p.1)).toReal
  have hs : Integrable S (ν.prod ν) := by
    refine hw'.bdd_mul ((hp.comp measurable_fst).mul (hp.comp measurable_snd)).aestronglyMeasurable
      (c := t.p*t.p) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (ht.ψ_bound _) (ht.ψ_bound _) (abs_nonneg _) t.hp.le
  have hD : (∫ p, S p ∂ν.prod ν) = t.D := by
    rw [ht.interaction,signedInteraction, ← integral_prod_swap S]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [S, Prod.fst_swap, Prod.snd_swap, mul_comm (ψ p.2)]
  let J := ∫ x, ψ x * V x ∂ν
  have hJ : Integrable (fun x => ψ x * V x) ν :=
    (hv.integrable (by norm_num)).bdd_mul hp.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (ht.ψ_bound x))
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  calc
    _ = ∫ z, 2 * t.c * ((∫ x, S (z,x) ∂ν) + ψ z * J) ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have hW := ((ht.single_row_estimate hw z).1.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      have him : Integrable (fun x => ψ x * (w (x-z)).toReal) ν :=
        hW.bdd_mul hp.aestronglyMeasurable
          (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (ht.ψ_bound x))
      have hu : Integrable (fun x => (w (x-z)).toReal + V x) ν :=
        hW.add (hv.integrable (by norm_num))
      refine (orientation ht hu z).trans ?_
      simp only [mul_add (ψ _), integral_add him hJ, J, S, mul_assoc (ψ z), integral_const_mul]
    _ = _ := by
      rw [integral_const_mul, integral_add hs.integral_prod_left ((ψ_int ht).mul_const J),
        ← integral_prod _ hs, integral_mul_const, hD, ht.ψ_mean, zero_mul,add_zero]

end GCOT.Triple
end
