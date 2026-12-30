import GCOT.LinearAbsorption
import GCOT.LinearWitness

/-!
# Instantiating the coefficient in the linear lower bound

The signed integral in `Tests.D` is the full interaction, as in Step 4.
The coefficient uses the supremum of the test and Lipschitz constants for
the gradient bounds. Both the test amplitude and the interaction moment
are positive by nonvanishing of this signed integral.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Pointwise

noncomputable section
namespace GCOT.Linear

variable {d N : ℕ} {ν : Measure (X d)} [IsFiniteMeasure ν] {B : Set (X d)}
    {w : X d → ℝ≥0∞} {ψ χ : X d → ℝ}

/-- Square of the local interaction scale, with ν = ρ restricted to B. -/
def interactionMoment (ν : Measure (X d)) (w : X d → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ y : X d, ∫⁻ x, w (x-y) ^ 2 ∂ν

lemma interactionMoment_ne_zero (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hD : signedInteraction ν w ψ ψ ≠ 0) : interactionMoment ν w ≠ 0 := by
  intro h
  have hz : ∀ᵐ p ∂ν.prod ν, w (p.1 - p.2) = 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hw.comp (measurable_fst.sub measurable_snd)) measurable_const)).mpr
    refine ae_of_all _ fun y => ?_
    have hrow : ∫⁻ x, w (x-y) ^ 2 ∂ν = 0 :=
      nonpos_iff_eq_zero.mp ((le_iSup (fun y => ∫⁻ x, w (x-y) ^ 2 ∂ν) y).trans h.le)
    filter_upwards [(lintegral_eq_zero_iff ((hw.comp
      (measurable_id.sub (measurable_const (a := y)))).pow_const 2)).mp hrow] with x hx
    have he : w (x-y) ^ 2 = 0 := hx
    change w (y-x) = 0
    rw [← neg_sub x y, hwe]
    exact eq_zero_of_pow_eq_zero he
  apply hD
  unfold signedInteraction
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz] with p hp
  simp [hp]

/-- Identification of every parameter with the data of the two tests. -/
structure Realizes (t : Tests (ν.real univ) N) (B : Set (X d)) (w : X d → ℝ≥0∞)
    (γ : ℝ) (ψ χ : X d → ℝ) : Prop where
  ψ_lip : LipschitzWith t.g.toNNReal ψ
  ψ_compact : HasCompactSupport ψ
  ψ_support : tsupport ψ ⊆ B
  ψ_mean : ∫ x, ψ x ∂ν = 0
  ψ_sup : t.p = ⨆ x, |ψ x|
  ψ_bound : ∀ x, |ψ x| ≤ t.p
  χ_lip : LipschitzWith t.b.toNNReal χ
  χ_compact : HasCompactSupport χ
  χ_support : tsupport χ ⊆ B
  χ_bound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1
  mass : t.c = ∫ x, χ x ∂ν
  interaction : t.D = signedInteraction ν w ψ ψ
  moment : t.ω = √(interactionMoment ν w).toReal
  gap : t.γ = γ

/-- Construct all numerical inputs to the explicit positive coefficient.
No nonzero lower bound on the interaction moment needs to be supplied. -/
theorem exists_test_data {γ : ℝ} (hγ : 0 < γ) (hN : 2 ≤ N)
    (hB : IsOpen B) (hne : B.Nonempty) (hνB : ∀ᵐ x ∂ν, x ∈ B)
    (hac : volume.restrict B ≪ ν) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hwB : ¬ ∃ C, ∀ᵐ z, z ∈ B - B → w z = C)
    (hfin : ∫⁻ p, w (p.1 - p.2) ∂(ν.prod ν) ≠ ∞)
    (hω : interactionMoment ν w ≠ ∞) :
    ∃ (t : Tests (ν.real univ) N) (ψ χ : X d → ℝ), Realizes t B w γ ψ χ := by
  obtain ⟨ψ,χ,⟨⟨g,hg⟩,C,hC⟩,hcψ,hsψ,hmψ,hD,⟨⟨b,hb⟩,_⟩,hcχ,hsχ,hχ,hc⟩ :=
    exists_linear_tests hB hne hνB hac hw hwe hwB hfin
  have hbd : BddAbove (range fun x => |ψ x|) := ⟨C,forall_mem_range.mpr hC⟩
  have hp : 0 < ⨆ x, |ψ x| := by
    by_contra! h
    have hz : ∀ x, ψ x = 0 := fun x => abs_nonpos_iff.mp ((le_ciSup hbd x).trans h)
    exact hD (by simp [signedInteraction,hz])
  have hcm : (∫ x, χ x ∂ν) ≤ ν.real univ := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => (hχ x).1)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun x => (hχ x).2)).trans_eq ?_
    simp
  have hω' := Real.sqrt_pos.mpr (ENNReal.toReal_pos (interactionMoment_ne_zero hw hwe hD) hω)
  let t : Tests (ν.real univ) N := ⟨γ, ⨆ x, |ψ x|, g, b, ∫ x, χ x ∂ν, signedInteraction ν w ψ ψ,
    √(interactionMoment ν w).toReal, hN, hγ, hp, g.coe_nonneg, b.coe_nonneg, hc, hcm, hD, hω'⟩
  refine ⟨t,ψ,χ,?_,hcψ,hsψ,hmψ,rfl,le_ciSup hbd,?_,hcχ,hsχ,hχ,rfl,rfl,rfl,rfl⟩
  · simpa [t] using hg
  · simpa [t] using hb

variable {t : Tests (ν.real univ) N} {γ : ℝ}

/-- A single interaction row has squared norm at most ω_ρ². -/
theorem Realizes.single_row_estimate (ht : Realizes t B w γ ψ χ) (hw : Measurable w)
    (z : X d) : MemLp (fun x => (w (x-z)).toReal) 2 ν ∧
    (∫ x, (w (x-z)).toReal ^ 2 ∂ν) ≤ t.ω ^ 2 := by
  have hω : interactionMoment ν w ≠ ∞ := by
    intro h
    have he := ht.moment
    rw [h, ENNReal.toReal_top,Real.sqrt_zero] at he
    exact t.hω.ne' he
  have hl : (∫⁻ x, w (x-z) ^ 2 ∂ν) ≤ interactionMoment ν w :=
    le_iSup (fun y => ∫⁻ x, w (x-y) ^ 2 ∂ν) z
  have hfin := ne_top_of_le_ne_top hω hl
  have hm : Measurable (fun x => w (x-z)) :=
    hw.comp (measurable_id.sub measurable_const)
  constructor
  · apply Flow.memLp_two hm.ennreal_toReal
    refine ne_top_of_le_ne_top hfin (lintegral_mono fun x => ?_)
    simp only [Flow.enorm_real_sq, ← ENNReal.toReal_pow]
    exact ENNReal.ofReal_toReal_le
  · simp only [← ENNReal.toReal_pow]
    rw [integral_toReal (hm.pow_const 2).aemeasurable
      (ae_lt_top (hm.pow_const 2) hfin), ht.moment, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hω hl

/-- The convolution bound in Step 4, before normalizing the test ψ. -/
theorem Realizes.convolution_bound (ht : Realizes t B w γ ψ χ) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (x : X d) :
    |∫ y, ψ y * (w (x-y)).toReal ∂ν| ≤ t.p * t.ω * √(ν.real univ) := by
  obtain ⟨hrow,hsq⟩ := ht.single_row_estimate hw x
  have hcs : (∫ y, (w (y-x)).toReal ∂ν) ≤
      √(∫ y, (w (y-x)).toReal ^ 2 ∂ν) * √(ν.real univ) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
      (f := fun y => (w (y-x)).toReal) (g := fun _ => 1)
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg) (ae_of_all _ fun _ => zero_le_one)
      (by norm_num; exact hrow) (memLp_const _)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
    simpa using h
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((hrow.integrable (by norm_num)).const_mul t.p) ?_).trans ?_
  · refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← neg_sub y x, hwe]
    exact mul_le_mul_of_nonneg_right (ht.ψ_bound y) ENNReal.toReal_nonneg
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨t.hω.le,hsq⟩) (Real.sqrt_nonneg _))) t.hp.le

/-- Write the signed interaction as the integral of ψ times its potential. -/
theorem Realizes.interaction_eq (ht : Realizes t B w γ ψ χ) :
    t.D = ∫ x, ψ x * (∫ y, ψ y * (w (x-y)).toReal ∂ν) ∂ν := by
  have hi : Integrable (fun p => ψ p.1 * ψ p.2 * (w (p.1-p.2)).toReal) (ν.prod ν) :=
    Integrable.of_integral_ne_zero (ht.interaction.symm.trans_ne t.hD)
  rw [ht.interaction, signedInteraction, integral_prod _ hi]
  simp only [mul_assoc, integral_const_mul]

/-- The full signed interaction 𝒟 = 2 D_w(ψρ) in the projected term of Step 4. -/
theorem Realizes.interaction_bound (ht : Realizes t B w γ ψ χ) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) :
    |t.D| ≤ t.p ^ 2 * t.ω * √(ν.real univ) * ν.real univ := by
  rw [ht.interaction_eq, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (integrable_const (t.p ^ 2 * t.ω * √(ν.real univ))) ?_).trans_eq ?_
  · refine ae_of_all _ fun x => ?_
    simp only [mul_assoc, Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (ht.ψ_bound x) (by simpa [mul_assoc] using ht.convolution_bound hw hwe x)
      (abs_nonneg _) t.hp.le
  rw [integral_const, smul_eq_mul, mul_comm]

/-- The factor ξ(x,y) (w ∗ (ψρ))(x) in the projected interaction. -/
def projectedWeight (ν : Measure (X d)) (w : X d → ℝ≥0∞) (ψ χ : X d → ℝ)
    (z : X d × X d) : ℝ :=
  (ψ z.1 * χ z.2 - χ z.1 * ψ z.2) * (∫ y, ψ y * (w (z.1 - y)).toReal ∂ν)

/-- In Step 4 the projected weight is uniformly bounded, and integrating out
the second position kills the term proportional to the mean of ψ. -/
theorem Realizes.projected_weight (ht : Realizes t B w γ ψ χ) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) :
    AEStronglyMeasurable (projectedWeight ν w ψ χ) (ν.prod ν) ∧
    (∀ᵐ z ∂ν.prod ν, |projectedWeight ν w ψ χ z| ≤
      2 * (t.p ^ 2 * t.ω * √(ν.real univ))) ∧
    (∫ z, projectedWeight ν w ψ χ z ∂ν.prod ν) = t.c * t.D := by
  have hψ := ht.ψ_lip.continuous.measurable
  have hχ := ht.χ_lip.continuous.measurable
  have hm : AEStronglyMeasurable (projectedWeight ν w ψ χ) (ν.prod ν) := by
    have hk : Measurable (fun z : X d × X d => ψ z.2 * (w (z.1 - z.2)).toReal) :=
      (hψ.comp measurable_snd).mul (hw.comp (measurable_fst.sub measurable_snd)).ennreal_toReal
    have hV : Measurable (fun x => ∫ y, ψ y * (w (x-y)).toReal ∂ν) :=
      hk.stronglyMeasurable.integral_prod_right'.measurable
    exact ((((hψ.comp measurable_fst).mul (hχ.comp measurable_snd)).sub
      ((hχ.comp measurable_fst).mul (hψ.comp measurable_snd))).mul
        (hV.comp measurable_fst)).aestronglyMeasurable
  have hχ' (x : X d) : |χ x| ≤ 1 := (abs_of_nonneg (ht.χ_bound x).1).le.trans (ht.χ_bound x).2
  have hb (z : X d × X d) : |projectedWeight ν w ψ χ z| ≤
      2 * (t.p ^ 2 * t.ω * √(ν.real univ)) := by
    have hξ : |ψ z.1 * χ z.2 - χ z.1 * ψ z.2| ≤ 2 * t.p := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, two_mul]
      exact add_le_add
        ((mul_le_of_le_one_right (abs_nonneg _) (hχ' _)).trans (ht.ψ_bound _))
        ((mul_le_of_le_one_left (abs_nonneg _) (hχ' _)).trans (ht.ψ_bound _))
    rw [projectedWeight, abs_mul]
    refine (mul_le_mul hξ (ht.convolution_bound hw hwe z.1)
      (abs_nonneg _) ((abs_nonneg _).trans hξ)).trans_eq ?_
    ring
  refine ⟨hm, ae_of_all _ hb, ?_⟩
  have hi : Integrable (projectedWeight ν w ψ χ) (ν.prod ν) :=
    Integrable.of_bound hm _ (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hiψ : Integrable ψ ν := Integrable.of_bound hψ.aestronglyMeasurable t.p
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact ht.ψ_bound y)
  have hiχ : Integrable χ ν := Integrable.of_bound hχ.aestronglyMeasurable 1
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hχ' y)
  rw [integral_prod _ hi, ht.interaction_eq, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [projectedWeight]
  rw [integral_mul_const, integral_sub (hiχ.const_mul _) (hiψ.const_mul _),
    integral_const_mul, integral_const_mul, ht.ψ_mean, ← ht.mass]
  ring

/-- For fixed positions of at most N−1 companions, the potential satisfies
the uniform row estimate needed by `kernel_bound`. -/
theorem Realizes.row_estimate (ht : Realizes t B w γ ψ χ) (hw : Measurable w)
    {n : ℕ} (hn : n + 1 ≤ N) (z : Fin n → X d) :
    MemLp (fun x => ∑ i, (w (x - z i)).toReal) 2 ν ∧
    √(∫ x, (∑ i, (w (x - z i)).toReal) ^ 2 ∂ν) ≤ M N * t.ω := by
  let f := fun (i : Fin n) (x : X d) => (w (x - z i)).toReal
  have hs (i : Fin n) : MemLp (f i) 2 ν ∧ (∫ x, f i x ^ 2 ∂ν) ≤ t.ω ^ 2 :=
    ht.single_row_estimate hw (z i)
  have hh : MemLp (fun x => ∑ i, f i x) 2 ν :=
    memLp_finsetSum _ fun i _ => (hs i).1
  refine ⟨hh,?_⟩
  have hN : (n : ℝ) ≤ M N := by
    rw [M,le_sub_iff_add_le]
    exact_mod_cast hn
  have hω' := t.hω
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := (hs i).1.integrable_sq
  refine le_trans (b := (n : ℝ) * t.ω) ?_ (mul_le_mul_of_nonneg_right hN hω'.le)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∫ x, (n : ℝ) * ∑ i, f i x ^ 2 ∂ν := by
      apply integral_mono hh.integrable_sq ((integrable_finsetSum _ hi).const_mul _)
      intro x
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => f i x))
    _ = (n : ℝ) * ∑ i, (∫ x, f i x ^ 2 ∂ν) := by
      rw [integral_const_mul, integral_finsetSum _ hi]
    _ ≤ (n : ℝ) * ∑ _i : Fin n, t.ω ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hs i).2) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end GCOT.Linear
end
