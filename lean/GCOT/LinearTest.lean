import GCOT.ExcVanish

/-!
# A signed test for the linear lower bound on the excess

Center each squared Lipschitz test against a fixed normalized square.
If every such mean-zero test had zero interaction with itself,
polarization would give the correlation identity of `func_eq`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise

noncomputable section

namespace GCOT

variable {d : ℕ}

/-- The signed interaction of two real weights against ν. In the application,
ν is the restriction of the density measure to the open set. -/
def signedInteraction (ν : Measure (X d)) (w : X d → ℝ≥0∞) (f g : X d → ℝ) : ℝ :=
  ∫ p, f p.1 * g p.2 * (w (p.1-p.2)).toReal ∂ν.prod ν

namespace LinearTest

variable {ν : Measure (X d)} [IsFiniteMeasure ν] {B : Set (X d)} {w : X d → ℝ≥0∞}
  {f g k h₀ : X d → ℝ}

private lemma intBL (hf : BL f) : Integrable f ν :=
  Integrable.of_bound hf.continuous.aestronglyMeasurable hf.2.choose
    (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hf.2.choose_spec x))

private lemma ofReal_mass (hf : BL f) :
    (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν) = ENNReal.ofReal (∫ x, f x ^ 2 ∂ν) :=
  (ofReal_integral_eq_lintegral_ofReal (intBL (hf.pow 2))
    (Eventually.of_forall (fun _ => sq_nonneg _))).symm

private lemma symm (hwe : ∀ x, w (-x) = w x) (f g : X d → ℝ) :
    signedInteraction ν w f g = signedInteraction ν w g f := by
  unfold signedInteraction
  rw [← Measure.measurePreserving_swap.integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [← hwe,neg_sub,mul_comm (f p.2)]

variable (hw : Measurable w) (hfin : ∫⁻ p, w (p.1 - p.2) ∂(ν.prod ν) ≠ ∞)

include hw hfin

omit [IsFiniteMeasure ν] in
private lemma intPair (hf : BL f) (hg : BL g) :
    Integrable (fun p => f p.1 * g p.2 * (w (p.1 - p.2)).toReal) (ν.prod ν) := by
  have hm : Measurable fun p : X d × X d => w (p.1-p.2) :=
    hw.comp (measurable_fst.sub measurable_snd)
  have hint := (integrable_toReal_iff hm.aemeasurable
    ((ae_lt_top hm hfin).mono fun _ h => h.ne)).mpr hfin
  refine hint.bdd_mul (c := |hf.2.choose| * |hg.2.choose|)
    (((hf.continuous.comp continuous_fst).mul (hg.continuous.comp continuous_snd)).aestronglyMeasurable)
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul ((hf.2.choose_spec _).trans (le_abs_self _))
    ((hg.2.choose_spec _).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)

omit [IsFiniteMeasure ν] in
private lemma add_left (hf : BL f) (hg : BL g) (hk : BL k) :
    signedInteraction ν w (fun x => f x + g x) k =
      signedInteraction ν w f k + signedInteraction ν w g k := by
  unfold signedInteraction
  simp only [add_mul]
  exact integral_add (intPair hw hfin hf hk) (intPair hw hfin hg hk)

omit hw hfin [IsFiniteMeasure ν] in
private lemma mul_left (t : ℝ) (f k : X d → ℝ) :
    signedInteraction ν w (fun x => t * f x) k = t * signedInteraction ν w f k := by
  unfold signedInteraction
  simp only [mul_assoc]
  exact integral_const_mul _ _

private lemma EE_signed (hf : BL f) (hg : BL g) :
    EE ν w (fun x => ENNReal.ofReal (f x ^ 2)) (fun x => ENNReal.ofReal (g x ^ 2)) =
      ENNReal.ofReal (signedInteraction ν w (fun x => f x ^ 2) (fun x => g x ^ 2)) := by
  rw [EE_eq_prod hw (hf.pow 2).continuous.measurable.ennreal_ofReal
    (hg.pow 2).continuous.measurable.ennreal_ofReal, signedInteraction,
    ofReal_integral_eq_lintegral_ofReal (intPair hw hfin (hf.pow 2) (hg.pow 2))
      (Eventually.of_forall (fun p => by simp only [Pi.zero_apply]; positivity))]
  have hm : Measurable fun p : X d × X d => w (p.1-p.2) :=
    hw.comp (measurable_fst.sub measurable_snd)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top hm hfin] with p hp
  rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hp.ne]

omit hw hfin [IsFiniteMeasure ν] in
private lemma sq_pair_nonneg (f g : X d → ℝ) :
    0 ≤ signedInteraction ν w (fun x => f x ^ 2) (fun x => g x ^ 2) :=
  integral_nonneg fun _ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ENNReal.toReal_nonneg

def centered (ν : Measure (X d)) (h₀ f : X d → ℝ) (x : X d) : ℝ :=
  f x ^ 2 + (-(∫ y, f y ^ 2 ∂ν)) * h₀ x ^ 2

omit hw hfin [IsFiniteMeasure ν] in
private lemma centered_bl (hf : BL f) (hb : BL h₀) : BL (centered ν h₀ f) :=
  (hf.pow 2).add ((hb.pow 2).const_mul _)

omit hw hfin in
private lemma centered_zero (hf : BL f) (hb : BL h₀)
    (hm0 : ∫⁻ x, ENNReal.ofReal (h₀ x ^ 2) ∂ν = 1) :
    ∫ x, centered ν h₀ f x ∂ν = 0 := by
  have he := congrArg ENNReal.toReal hm0
  rw [ofReal_mass hb, ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _),
    ENNReal.toReal_one] at he
  unfold centered
  rw [integral_add (intBL (hf.pow 2)) ((intBL (hb.pow 2)).const_mul _),
    integral_const_mul, he,mul_one,add_neg_cancel]

variable (hwe : ∀ x, w (-x) = w x)
include hwe

omit hwe [IsFiniteMeasure ν] in
private lemma centered_left (hf : BL f) (hb : BL h₀) (hk : BL k) :
    signedInteraction ν w (centered ν h₀ f) k =
      signedInteraction ν w (fun x => f x ^ 2) k +
      (-(∫ x, f x ^ 2 ∂ν)) * signedInteraction ν w (fun x => h₀ x ^ 2) k := by
  unfold centered
  rw [add_left hw hfin (hf.pow 2) ((hb.pow 2).const_mul _) hk, mul_left]

private lemma polar
    (hvan : ∀ ψ : X d → ℝ, BL ψ → (∀ x, x ∉ B → ψ x = 0) →
      (∫ x, ψ x ∂ν) = 0 → signedInteraction ν w ψ ψ = 0)
    (hf : BL f) (hg : BL g) (hf0 : ∀ x, x ∉ B → f x = 0) (hg0 : ∀ x, x ∉ B → g x = 0)
    (hfz : ∫ x, f x ∂ν = 0) (hgz : ∫ x, g x ∂ν = 0) :
    signedInteraction ν w f g = 0 := by
  have h := hvan _ (hf.add hg) (fun x hx => by rw [hf0 x hx,hg0 x hx,add_zero])
    (by rw [integral_add (intBL hf) (intBL hg),hfz,hgz,add_zero])
  rw [add_left hw hfin hf hg (hf.add hg), symm hwe f, symm hwe g,
    add_left hw hfin hf hg hf, add_left hw hfin hf hg hg,
    symm hwe g f,hvan f hf hf0 hfz,hvan g hg hg0 hgz] at h
  linarith

private lemma correlation
    (hvan : ∀ ψ : X d → ℝ, BL ψ → (∀ x, x ∉ B → ψ x = 0) →
      (∫ x, ψ x ∂ν) = 0 → signedInteraction ν w ψ ψ = 0)
    (hb : BL h₀) (hb0 : ∀ x, x ∉ B → h₀ x = 0)
    (hm0 : ∫⁻ x, ENNReal.ofReal (h₀ x ^ 2) ∂ν = 1)
    (f g : X d → ℝ) (hf : BL f) (hg : BL g)
    (hf0 : ∀ x, x ∉ B → f x = 0) (hg0 : ∀ x, x ∉ B → g x = 0) :
    EE ν w (fun x => ENNReal.ofReal (f x ^ 2)) (fun x => ENNReal.ofReal (g x ^ 2))
      + (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν) * (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂ν)
        * EE ν w (fun x => ENNReal.ofReal (h₀ x ^ 2)) (fun x => ENNReal.ofReal (h₀ x ^ 2))
    = (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂ν) * EE ν w (fun x => ENNReal.ofReal (f x ^ 2)) (fun x => ENNReal.ofReal (h₀ x ^ 2))
      + (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν) * EE ν w (fun x => ENNReal.ofReal (h₀ x ^ 2)) (fun x => ENNReal.ofReal (g x ^ 2)) := by
  have h := polar hw hfin hwe hvan (centered_bl hf hb) (centered_bl hg hb)
    (fun x hx => by simp [centered,hf0 x hx,hb0 x hx])
    (fun x hx => by simp [centered,hg0 x hx,hb0 x hx])
    (centered_zero hf hb hm0) (centered_zero hg hb hm0)
  rw [centered_left hw hfin hf hb (centered_bl hg hb),
    symm hwe (fun x => f x ^ 2),symm hwe (fun x => h₀ x ^ 2),
    centered_left hw hfin hg hb (hf.pow 2),centered_left hw hfin hg hb (hb.pow 2),
    symm hwe (fun x => g x ^ 2) (fun x => f x ^ 2),
    symm hwe (fun x => g x ^ 2) (fun x => h₀ x ^ 2),
    symm hwe (fun x => h₀ x ^ 2) (fun x => f x ^ 2)] at h
  have hf' : 0 ≤ ∫ x, f x ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hg' : 0 ≤ ∫ x, g x ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  rw [EE_signed hw hfin hf hg,EE_signed hw hfin hb hb, EE_signed hw hfin hf hb,
    EE_signed hw hfin hb hg,ofReal_mass hf,ofReal_mass hg,
    ← ENNReal.ofReal_mul hf',← ENNReal.ofReal_mul (mul_nonneg hf' hg'),
    ← ENNReal.ofReal_mul hg',← ENNReal.ofReal_mul hf',
    ← ENNReal.ofReal_add (sq_pair_nonneg f g)
      (mul_nonneg (mul_nonneg hf' hg') (sq_pair_nonneg h₀ h₀)),
    ← ENNReal.ofReal_add (mul_nonneg hg' (sq_pair_nonneg f h₀))
      (mul_nonneg hf' (sq_pair_nonneg h₀ g))]
  congr 1
  linarith only [h]

end LinearTest

/-- Nonconstant even interactions admit a bounded Lipschitz test with
zero mean and nonzero signed interaction, as used in `thm:exc_linear`.
The test vanishes outside B. -/
theorem exists_linear_test {ν : Measure (X d)} [IsFiniteMeasure ν] {B : Set (X d)}
    {w : X d → ℝ≥0∞} {h₀ : X d → ℝ}
    (hB : IsOpen B) (hne : B.Nonempty) (hνB : ∀ᵐ x ∂ν, x ∈ B)
    (hac : volume.restrict B ≪ ν) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hwB : ¬ ∃ C, ∀ᵐ z, z ∈ B - B → w z = C)
    (hb : BL h₀) (hb0 : ∀ x, x ∉ B → h₀ x = 0)
    (hm0 : ∫⁻ x, ENNReal.ofReal (h₀ x ^ 2) ∂ν = 1)
    (hfin : ∫⁻ p, w (p.1 - p.2) ∂(ν.prod ν) ≠ ∞) :
    ∃ ψ : X d → ℝ, BL ψ ∧ (∀ x, x ∉ B → ψ x = 0) ∧
      (∫ x, ψ x ∂ν) = 0 ∧ signedInteraction ν w ψ ψ ≠ 0 := by
  by_contra! hvan
  obtain ⟨a, D, ha, hD, hafin, hfe⟩ := func_eq hB hνB hw hwe hb hb0 hm0 hfin
    (LinearTest.correlation hw hfin hwe hvan hb hb0 hm0)
  have hBm := hB.measurableSet
  -- transfer to the Lebesgue measure
  have hac2 : (volume.restrict B).prod (volume.restrict B) ≪ ν.prod ν := hac.prod hac
  have hae : ∀ {P : X d × X d → Prop}, (∀ᵐ p ∂(ν.prod ν), P p) →
      ∀ᵐ p ∂((volume : Measure (X d)).prod volume), p.1 ∈ B → p.2 ∈ B → P p := by
    intro P hPp
    have h1 := hac2.ae_le hPp
    rw [Measure.prod_restrict] at h1
    have h2 := (ae_restrict_iff' (hBm.prod hBm)).1 h1
    filter_upwards [h2] with p hp h3 h4 using hp ⟨h3, h4⟩
  have h1 : ∀ᵐ p ∂(ν.prod ν), w (p.1 - p.2) ≠ ∞ ∧
      (w (p.1 - p.2)).toReal = ((a p.1).toReal - D.toReal / 2) + ((a p.2).toReal - D.toReal / 2) := by
    filter_upwards [hfe, Measure.quasiMeasurePreserving_fst.ae hafin, Measure.quasiMeasurePreserving_snd.ae hafin] with p hp h1 h2
    have h3 : w (p.1 - p.2) ≠ ∞ := by
      intro h4; rw [h4, top_add] at hp
      exact ENNReal.add_ne_top.2 ⟨h1, h2⟩ hp.symm
    refine ⟨h3, ?_⟩
    have h4 := congrArg ENNReal.toReal hp
    rw [ENNReal.toReal_add h3 hD, ENNReal.toReal_add h1 h2] at h4
    linarith
  obtain ⟨c, hc⟩ := ae_const_of_add hB hne (W := fun z => (w z).toReal) (u := fun x => (a x).toReal - D.toReal / 2)
    (ha.ennreal_toReal.sub_const _) (by filter_upwards [hae h1] with p hp h2 h3 using (hp h2 h3).2)
  have hc' := ae_diff_of_ae_prod hB (P := fun z => w z ≠ ∞) (by filter_upwards [hae h1] with p hp h2 h3 using (hp h2 h3).1)
  refine hwB ⟨ENNReal.ofReal c, ?_⟩
  filter_upwards [hc, hc'] with z h2 h3 h4
  rw [← h2 h4, ENNReal.ofReal_toReal (h3 h4)]

end GCOT
