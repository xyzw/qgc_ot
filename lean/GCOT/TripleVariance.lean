import GCOT.TripleOverlap

/-!
# Variance of the normalized overlap

The overlap uses the same position x in both factors. The one-particle
marginal bounds let us estimate its square and its changes in z and x by
integrating out one factor at a time. All quantities are nonnegative, so
the estimates also apply before finiteness of the variance is known.
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section
namespace GCOT.Triple

variable {A D Y : Type} [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace Y]
    {μA : Measure A} {μB : Measure D} [SFinite μA] [SFinite μB] {σ : Measure Y} [SFinite σ]
    {ν : Measure (X 3)} [IsFiniteMeasure ν]

private lemma drop_right {F : A → Y → ℝ≥0∞} {G : D → Y → ℝ≥0∞}
    (hf : Measurable fun p : A × Y => F p.1 p.2)
    (hg : Measurable fun p : D × Y => G p.1 p.2)
    (h : ∀ᵐ v ∂σ, (∫⁻ b, G b v ∂μB) ≤ 1) :
    (∫⁻ p, ∫⁻ v, F p.1 v * G p.2 v ∂σ ∂μA.prod μB) ≤ ∫⁻ a, ∫⁻ v, F a v ∂σ ∂μA := by
  have hm : Measurable (fun p : (A × D) × Y => F p.1.1 p.2 * G p.1.2 p.2) :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hg.comp (measurable_fst.snd.prodMk measurable_snd))
  rw [lintegral_lintegral_swap hm.aemeasurable, lintegral_lintegral_swap hf.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with v hv
  have ha : Measurable (fun a => F a v) := hf.comp measurable_prodMk_right
  have hb : Measurable (fun b => G b v) := hg.comp measurable_prodMk_right
  rw [lintegral_prod_mul ha.aemeasurable hb.aemeasurable]
  exact mul_le_of_le_one_right bot_le hv

private lemma drop_left {F : A → X 3 → Y → ℝ≥0∞} {G : D → Y → ℝ≥0∞}
    (hf : Measurable fun p : A × X 3 × Y => F p.1 p.2.1 p.2.2)
    (hg : Measurable fun p : D × Y => G p.1 p.2)
    (h : ∀ᵐ v ∂σ, (∫⁻ a, ∫⁻ z, F a z v ∂ν ∂μA) ≤ 1) :
    (∫⁻ p, ∫⁻ v, F p.1 v.1 v.2 * G p.2 v.2 ∂ν.prod σ ∂μA.prod μB) ≤
      ∫⁻ b, ∫⁻ v, G b v ∂σ ∂μB := by
  have hm : Measurable (fun p : (A × D) × X 3 × Y =>
      F p.1.1 p.2.1 p.2.2 * G p.1.2 p.2.2) :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hg.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  rw [lintegral_lintegral_swap hm.aemeasurable, lintegral_lintegral_swap hg.aemeasurable,
    lintegral_prod_symm' _ hm.lintegral_prod_left']
  refine lintegral_mono_ae ?_
  filter_upwards [h] with v hv
  have ha : Measurable (fun p : A × X 3 => F p.1 p.2 v) :=
    hf.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hb : Measurable (fun b => G b v) := hg.comp measurable_prodMk_right
  have he (z : X 3) := lintegral_prod_mul (μ := μA) (ν := μB)
    (show Measurable (fun a => F a z v) from ha.comp measurable_prodMk_right).aemeasurable
    hb.aemeasurable
  simp_rw [he]
  rw [lintegral_mul_const _ ha.lintegral_prod_left']
  rw [lintegral_lintegral_swap ha.aemeasurable] at hv
  exact mul_le_of_le_one_left bot_le hv

local notation "Y₂" => X 3 × X 3
local notation "Y₃" => X 3 × X 3 × X 3

private lemma triple_expand {F : Y₃ → ℝ≥0∞} (h : Measurable F) :
    (∫⁻ v, F v ∂ν.prod (ν.prod ν)) =
      ∫⁻ z, ∫⁻ x, ∫⁻ y, F (z,x,y) ∂ν ∂ν ∂ν := by
  rw [lintegral_prod _ h.aemeasurable]
  exact lintegral_congr fun z => lintegral_prod _ (h.comp measurable_prodMk_left).aemeasurable

private lemma variance_split (ν : Measure (X 3)) [IsFiniteMeasure ν] {h : Y₂ → ℂ}
    (hh : Measurable h) :
    (∫⁻ v, ‖h v.1 - h v.2‖ₑ ^ 2 ∂(ν.prod ν).prod (ν.prod ν)) ≤ 2 * ν univ *
      ((∫⁻ v, ‖h (v.2.1,v.1) - h (v.2.2,v.1)‖ₑ ^ 2 ∂ν.prod (ν.prod ν)) +
       (∫⁻ v, ‖h (v.1,v.2.1) - h (v.1,v.2.2)‖ₑ ^ 2 ∂ν.prod (ν.prod ν))) := by
  let U := fun v : Y₂ × Y₂ => ‖h v.1 - h (v.2.1,v.1.2)‖ₑ ^ 2
  let V := fun v : Y₂ × Y₂ => ‖h (v.2.1,v.1.2) - h v.2‖ₑ ^ 2
  have hu : Measurable U := by unfold U; fun_prop
  have hv : Measurable V := by unfold V; fun_prop
  have e₁ : (∫⁻ v, U v ∂(ν.prod ν).prod (ν.prod ν)) =
      ν univ * ∫⁻ v, ‖h (v.2.1,v.1) - h (v.2.2,v.1)‖ₑ ^ 2 ∂ν.prod (ν.prod ν) := by
    rw [lintegral_prod _ hu.aemeasurable, lintegral_prod_symm' _ hu.lintegral_prod_right',
      triple_expand (by fun_prop)]
    simp_rw [← lintegral_const_mul' _ _ (measure_ne_top ν univ)]
    refine lintegral_congr fun x => lintegral_congr fun z => ?_
    have hm : Measurable (fun v : Y₂ => U ((z,x),v)) := hu.comp measurable_prodMk_left
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun t => ?_
    simp only [U, lintegral_const, mul_comm]
  have e₂ : (∫⁻ v, V v ∂(ν.prod ν).prod (ν.prod ν)) =
      ν univ * ∫⁻ v, ‖h (v.1,v.2.1) - h (v.1,v.2.2)‖ₑ ^ 2 ∂ν.prod (ν.prod ν) := by
    rw [lintegral_prod_symm' _ hv, lintegral_prod _ hv.lintegral_prod_left'.aemeasurable,
      triple_expand (by fun_prop)]
    simp_rw [← lintegral_const_mul' _ _ (measure_ne_top ν univ)]
    refine lintegral_congr fun t => lintegral_congr fun y => ?_
    have hm : Measurable (fun v : Y₂ => V (v,(t,y))) := hv.comp measurable_prodMk_right
    rw [lintegral_prod_symm' _ hm]
    refine lintegral_congr fun x => ?_
    simp only [V, lintegral_const, mul_comm, eNorm_sub_rev (h (t,x))]
  refine le_trans (b := ∫⁻ v, 2 * (U v + V v) ∂(ν.prod ν).prod (ν.prod ν)) ?_ ?_
  · refine lintegral_mono fun v => ?_
    simpa only [U,V,sub_add_sub_cancel] using
      Flow.enorm_add_sq_le (h v.1 - h (v.2.1,v.1.2)) (h (v.2.1,v.1.2) - h v.2)
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hu, e₁, e₂, ← mul_add, mul_assoc]

omit [SFinite μA] in
private lemma add_bound {U V W : A → Y → ℝ≥0∞}
    (hu : Measurable (fun p : A × Y => U p.1 p.2))
    (h : ∀ p v, W p v ≤ 2 * (U p v + V p v)) :
    (∫⁻ p, ∫⁻ v, W p v ∂σ ∂μA) ≤
      2 * ((∫⁻ p, ∫⁻ v, U p v ∂σ ∂μA) + (∫⁻ p, ∫⁻ v, V p v ∂σ ∂μA)) := by
  rw [← lintegral_add_left hu.lintegral_prod_right', ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun p => ?_
  have hm : Measurable (U p) := hu.comp measurable_prodMk_left
  rw [← lintegral_add_left hm, ← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_mono (h p)

private lemma pair_diff (a b c d : ℂ) :
    ‖a * conj c - b * conj d‖ₑ ^ 2 ≤
      2 * (‖a - b‖ₑ ^ 2 * ‖d‖ₑ ^ 2 + ‖a‖ₑ ^ 2 * ‖c - d‖ₑ ^ 2) := by
  have h := Flow.enorm_add_sq_le ((a - b) * conj d) (a * conj (c - d))
  rw [show (a - b) * conj d + a * conj (c - d) = a * conj c - b * conj d by
    rw [map_sub]; ring] at h
  simpa only [eNorm_mul, RCLike.eNorm_conj, mul_pow] using h

omit [SFinite μA] in
private lemma triple_lift {U : A → Y₂ → ℝ≥0∞}
    (hu : Measurable fun p : A × Y₂ => U p.1 p.2) :
    (∫⁻ p, ∫⁻ v, U p (v.1,v.2.1) ∂ν.prod (ν.prod ν) ∂μA) =
      ν univ * ∫⁻ p, ∫⁻ v, U p v ∂ν.prod ν ∂μA := by
  rw [← lintegral_const_mul' _ _ (measure_ne_top ν univ)]
  refine lintegral_congr fun p => ?_
  have h : Measurable (U p) := hu.comp measurable_prodMk_left
  rw [triple_expand (by fun_prop), lintegral_prod _ h.aemeasurable]
  simp_rw [← lintegral_const_mul' _ _ (measure_ne_top ν univ)]
  simp [lintegral_const, mul_comm]

variable {f : A → X 3 → X 3 → ℂ} {g : D → X 3 → ℂ} {E : ℝ≥0∞}

lemma measurable_overlap (hf : Measurable fun p : A × Y₂ => f p.1 p.2.1 p.2.2)
    (hg : Measurable fun p : D × X 3 => g p.1 p.2) :
    Measurable (fun p : (A × D) × Y₂ => overlap f g p.1 p.2) :=
  (hf.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (Complex.continuous_conj.measurable.comp (hg.comp (measurable_fst.snd.prodMk measurable_snd.snd)))

private lemma error_g (hf : Measurable fun p : A × Y₂ => f p.1 p.2.1 p.2.2)
    (hg : Measurable fun p : D × X 3 => g p.1 p.2)
    (hf₁ : ∀ᵐ x ∂ν, (∫⁻ a, ∫⁻ z, ‖f a z x‖ₑ ^ 2 ∂ν ∂μA) ≤ 1)
    (hgy : (∫⁻ b, ∫⁻ x, ∫⁻ y, ‖g b x - g b y‖ₑ ^ 2 ∂ν ∂ν ∂μB) ≤ E) :
    (∫⁻ p, ∫⁻ v, ‖f p.1 v.1 v.2.1‖ₑ ^ 2 * ‖g p.2 v.2.1 - g p.2 v.2.2‖ₑ ^ 2
      ∂ν.prod (ν.prod ν) ∂μA.prod μB) ≤ E := by
  have h₁ : Measurable (fun p : A × Y₃ => ‖f p.1 p.2.1 p.2.2.1‖ₑ ^ 2) :=
    (hf.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))).eNorm.pow_const 2
  have h₂ : Measurable (fun p : D × Y₂ => ‖g p.1 p.2.1 - g p.1 p.2.2‖ₑ ^ 2) :=
    ((hg.comp (measurable_fst.prodMk measurable_snd.fst)).sub
      (hg.comp (measurable_fst.prodMk measurable_snd.snd))).eNorm.pow_const 2
  refine (drop_left (σ := ν.prod ν) (ν := ν) (μA := μA) (μB := μB)
    (F := fun a z v => ‖f a z v.1‖ₑ ^ 2)
    (G := fun b v => ‖g b v.1 - g b v.2‖ₑ ^ 2) h₁ h₂
    (Measure.quasiMeasurePreserving_fst.ae hf₁)).trans (le_trans ?_ hgy)
  refine le_of_eq (lintegral_congr fun b => lintegral_prod _ ?_)
  exact (h₂.comp measurable_prodMk_left).aemeasurable

private lemma drop_right₃ {F : A → Y₃ → ℝ≥0∞} {G : D → Y₃ → ℝ≥0∞}
    (hf : Measurable fun p : A × Y₃ => F p.1 p.2)
    (hg : Measurable fun p : D × Y₃ => G p.1 p.2)
    (h : ∀ᵐ v ∂ν.prod (ν.prod ν), (∫⁻ b, G b v ∂μB) ≤ 1)
    (he : (∫⁻ a, ∫⁻ z, ∫⁻ x, ∫⁻ y, F a (z,x,y) ∂ν ∂ν ∂ν ∂μA) ≤ E) :
    (∫⁻ p, ∫⁻ v, F p.1 v * G p.2 v ∂ν.prod (ν.prod ν) ∂μA.prod μB) ≤ E := by
  have h' := drop_right (μA := μA) (F := F) (G := G) hf hg h
  refine h'.trans (le_trans (le_of_eq ?_) he)
  exact lintegral_congr fun a => triple_expand (F := F a) (hf.comp measurable_prodMk_left)

private lemma error_f_x (hf : Measurable fun p : A × Y₂ => f p.1 p.2.1 p.2.2)
    (hg : Measurable fun p : D × X 3 => g p.1 p.2)
    (hg₁ : ∀ᵐ x ∂ν, (∫⁻ b, ‖g b x‖ₑ ^ 2 ∂μB) ≤ 1)
    (hfx : (∫⁻ a, ∫⁻ z, ∫⁻ x, ∫⁻ y, ‖f a z x - f a z y‖ₑ ^ 2 ∂ν ∂ν ∂ν ∂μA) ≤ E) :
    (∫⁻ p, ∫⁻ v, ‖f p.1 v.1 v.2.1 - f p.1 v.1 v.2.2‖ₑ ^ 2 * ‖g p.2 v.2.2‖ₑ ^ 2
      ∂ν.prod (ν.prod ν) ∂μA.prod μB) ≤ E := by
  have h₁ : Measurable (fun p : A × Y₃ => ‖f p.1 p.2.1 p.2.2.1 - f p.1 p.2.1 p.2.2.2‖ₑ ^ 2) :=
    ((hf.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))).sub
      (hf.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)))).eNorm.pow_const 2
  have h₂ : Measurable (fun p : D × Y₃ => ‖g p.1 p.2.2.2‖ₑ ^ 2) :=
    (hg.comp (measurable_fst.prodMk measurable_snd.snd.snd)).eNorm.pow_const 2
  have h₃ : ∀ᵐ v ∂ν.prod ν, (∫⁻ b, ‖g b v.2‖ₑ ^ 2 ∂μB) ≤ 1 :=
    Measure.quasiMeasurePreserving_snd.ae hg₁
  have h₄ : ∀ᵐ v ∂ν.prod (ν.prod ν), (∫⁻ b, ‖g b v.2.2‖ₑ ^ 2 ∂μB) ≤ 1 :=
    Measure.quasiMeasurePreserving_snd.ae h₃
  exact drop_right₃ (ν := ν) (μA := μA) (μB := μB)
    (F := fun a v => ‖f a v.1 v.2.1 - f a v.1 v.2.2‖ₑ ^ 2)
    (G := fun b v => ‖g b v.2.2‖ₑ ^ 2) h₁ h₂ h₄ hfx

private lemma error_f_z (hf : Measurable fun p : A × Y₂ => f p.1 p.2.1 p.2.2)
    (hg : Measurable fun p : D × X 3 => g p.1 p.2)
    (hg₁ : ∀ᵐ x ∂ν, (∫⁻ b, ‖g b x‖ₑ ^ 2 ∂μB) ≤ 1)
    (hfz : (∫⁻ a, ∫⁻ x, ∫⁻ z, ∫⁻ t, ‖f a z x - f a t x‖ₑ ^ 2 ∂ν ∂ν ∂ν ∂μA) ≤ E) :
    (∫⁻ p, ∫⁻ v, ‖overlap f g p (v.2.1,v.1) - overlap f g p (v.2.2,v.1)‖ₑ ^ 2
      ∂ν.prod (ν.prod ν) ∂μA.prod μB) ≤ E := by
  have h₁ : Measurable (fun p : A × Y₃ => ‖f p.1 p.2.2.1 p.2.1 - f p.1 p.2.2.2 p.2.1‖ₑ ^ 2) :=
    ((hf.comp (measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.fst))).sub
      (hf.comp (measurable_fst.prodMk (measurable_snd.snd.snd.prodMk measurable_snd.fst)))).eNorm.pow_const 2
  have h₂ : Measurable (fun p : D × Y₃ => ‖g p.1 p.2.1‖ₑ ^ 2) :=
    (hg.comp (measurable_fst.prodMk measurable_snd.fst)).eNorm.pow_const 2
  simp only [overlap, ← sub_mul, eNorm_mul, RCLike.eNorm_conj, mul_pow]
  have h₃ : ∀ᵐ v ∂ν.prod (ν.prod ν), (∫⁻ b, ‖g b v.1‖ₑ ^ 2 ∂μB) ≤ 1 :=
    Measure.quasiMeasurePreserving_fst.ae hg₁
  exact drop_right₃ (ν := ν) (μA := μA) (μB := μB)
    (F := fun a v => ‖f a v.2.1 v.1 - f a v.2.2 v.1‖ₑ ^ 2)
    (G := fun b v => ‖g b v.1‖ₑ ^ 2) h₁ h₂ h₃ hfz

private lemma pair_add (a b c : ℂ) :
    ‖a * c‖ₑ ^ 2 ≤ 2 * (‖a * conj b‖ₑ ^ 2 + ‖a‖ₑ ^ 2 * ‖b - c‖ₑ ^ 2) := by
  have h := Flow.enorm_add_sq_le (a * b) (a * (c - b))
  rw [show a*b + a*(c - b) = a*c by ring] at h
  simpa only [eNorm_mul, RCLike.eNorm_conj, mul_pow, eNorm_sub_rev c b] using h

private lemma S_ne_top (hf : Measurable fun p : A × Y₂ => f p.1 p.2.1 p.2.2)
    (hg : Measurable fun p : D × X 3 => g p.1 p.2)
    (hf₁ : ∀ᵐ x ∂ν, (∫⁻ a, ∫⁻ z, ‖f a z x‖ₑ ^ 2 ∂ν ∂μA) ≤ 1)
    (hg₁ : ∀ᵐ x ∂ν, (∫⁻ b, ‖g b x‖ₑ ^ 2 ∂μB) ≤ 1) :
    (∫⁻ p, ∫⁻ v, ‖overlap f g p v‖ₑ ^ 2 ∂ν.prod ν ∂μA.prod μB) ≠ ∞ := by
  simp only [overlap, eNorm_mul, RCLike.eNorm_conj, mul_pow]
  have hs := drop_left (σ := ν) (ν := ν) (μA := μA) (μB := μB)
    (F := fun a z x => ‖f a z x‖ₑ ^ 2) (G := fun b x => ‖g b x‖ₑ ^ 2)
    (hf.eNorm.pow_const 2) (hg.eNorm.pow_const 2) hf₁
  refine ne_top_of_le_ne_top (measure_ne_top ν univ) (hs.trans ?_)
  rw [lintegral_lintegral_swap (hg.eNorm.pow_const 2).aemeasurable]
  exact (lintegral_mono_ae hg₁).trans_eq (by simp)

omit [SFinite μA] [SFinite μB] in
private lemma H_bound (hf : Measurable fun p : A × Y₂ => f p.1 p.2.1 p.2.2)
    (hg : Measurable fun p : D × X 3 => g p.1 p.2)
    (eg : (∫⁻ p, ∫⁻ v, ‖f p.1 v.1 v.2.1‖ₑ ^ 2 * ‖g p.2 v.2.1 - g p.2 v.2.2‖ₑ ^ 2
      ∂ν.prod (ν.prod ν) ∂μA.prod μB) ≤ E) :
    (∫⁻ p, ∫⁻ v, ‖f p.1 v.1 v.2.1 * g p.2 v.2.2‖ₑ ^ 2 ∂ν.prod (ν.prod ν) ∂μA.prod μB) ≤
      2 * ν univ * (∫⁻ p, ∫⁻ v, ‖overlap f g p v‖ₑ ^ 2 ∂ν.prod ν ∂μA.prod μB) + 2 * E := by
  have ho := measurable_overlap (f := f) (g := g) hf hg
  have hu : Measurable (fun p : (A × D) × Y₃ => ‖overlap f g p.1 (p.2.1,p.2.2.1)‖ₑ^2) :=
    (ho.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))).eNorm.pow_const 2
  have ha := add_bound (μA := μA.prod μB) (σ := ν.prod (ν.prod ν))
    (W := fun p v => ‖f p.1 v.1 v.2.1 * g p.2 v.2.2‖ₑ ^ 2)
    (U := fun p v => ‖overlap f g p (v.1,v.2.1)‖ₑ ^ 2)
    (V := fun p v => ‖f p.1 v.1 v.2.1‖ₑ ^ 2 * ‖g p.2 v.2.1 - g p.2 v.2.2‖ₑ ^ 2)
    hu (fun p v => pair_add (f p.1 v.1 v.2.1) (g p.2 v.2.1) (g p.2 v.2.2))
  have ht := triple_lift (ν := ν) (μA := μA.prod μB) (U := fun p v => ‖overlap f g p v‖ₑ ^2)
    (ho.eNorm.pow_const 2)
  rw [ht] at ha
  exact (ha.trans (mul_le_mul_right (add_le_add le_rfl eg) _)).trans_eq (by ring)

omit [SFinite μA] [SFinite μB] in
private lemma error_x_bound (hf : Measurable fun p : A × Y₂ => f p.1 p.2.1 p.2.2)
    (hg : Measurable fun p : D × X 3 => g p.1 p.2)
    (ex : (∫⁻ p, ∫⁻ v, ‖f p.1 v.1 v.2.1 - f p.1 v.1 v.2.2‖ₑ ^ 2 * ‖g p.2 v.2.2‖ₑ ^ 2
      ∂ν.prod (ν.prod ν) ∂μA.prod μB) ≤ E)
    (eg : (∫⁻ p, ∫⁻ v, ‖f p.1 v.1 v.2.1‖ₑ ^ 2 * ‖g p.2 v.2.1 - g p.2 v.2.2‖ₑ ^ 2
      ∂ν.prod (ν.prod ν) ∂μA.prod μB) ≤ E) :
    (∫⁻ p, ∫⁻ v, ‖overlap f g p (v.1,v.2.1) - overlap f g p (v.1,v.2.2)‖ₑ ^ 2
      ∂ν.prod (ν.prod ν) ∂μA.prod μB) ≤ 2 * (E + E) := by
  have hu : Measurable (fun p : (A × D) × Y₃ =>
      ‖f p.1.1 p.2.1 p.2.2.1 - f p.1.1 p.2.1 p.2.2.2‖ₑ ^ 2 * ‖g p.1.2 p.2.2.2‖ₑ ^ 2) :=
    (((hf.comp (measurable_fst.fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))).sub
      (hf.comp (measurable_fst.fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)))).eNorm.pow_const 2).mul
      ((hg.comp (measurable_fst.snd.prodMk measurable_snd.snd.snd)).eNorm.pow_const 2)
  have hx := add_bound (μA := μA.prod μB) (σ := ν.prod (ν.prod ν))
    (W := fun p v => ‖overlap f g p (v.1,v.2.1)-overlap f g p (v.1,v.2.2)‖ₑ ^ 2)
    (U := fun p v => ‖f p.1 v.1 v.2.1 - f p.1 v.1 v.2.2‖ₑ ^ 2 * ‖g p.2 v.2.2‖ₑ ^ 2)
    (V := fun p v => ‖f p.1 v.1 v.2.1‖ₑ ^ 2 * ‖g p.2 v.2.1 - g p.2 v.2.2‖ₑ ^ 2)
    hu (fun p v => pair_diff (f p.1 v.1 v.2.1) (f p.1 v.1 v.2.2) (g p.2 v.2.1) (g p.2 v.2.2))
  exact hx.trans (mul_le_mul_right (add_le_add ex eg) _)

omit [SFinite μA] in
private lemma variance_bound {h : A → Y₂ → ℂ} (ho : Measurable fun p : A × Y₂ => h p.1 p.2)
    (ez : (∫⁻ p, ∫⁻ v, ‖h p (v.2.1,v.1) - h p (v.2.2,v.1)‖ₑ ^ 2
      ∂ν.prod (ν.prod ν) ∂μA) ≤ E)
    (hx : (∫⁻ p, ∫⁻ v, ‖h p (v.1,v.2.1) - h p (v.1,v.2.2)‖ₑ ^ 2
      ∂ν.prod (ν.prod ν) ∂μA) ≤ 2 * (E + E)) :
    (∫⁻ p, ∫⁻ v, ‖h p v.1 - h p v.2‖ₑ ^ 2
      ∂(ν.prod ν).prod (ν.prod ν) ∂μA) ≤ 12 * ν univ * E := by
  have hz : Measurable (fun p : A × Y₃ =>
      ‖h p.1 (p.2.2.1,p.2.1) - h p.1 (p.2.2.2,p.2.1)‖ₑ ^ 2) :=
    ((ho.comp (measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.fst))).sub
      (ho.comp (measurable_fst.prodMk (measurable_snd.snd.snd.prodMk measurable_snd.fst)))).eNorm.pow_const 2
  have hv := lintegral_mono (μ := μA) (fun p : A =>
    variance_split ν (h := h p) (ho.comp measurable_prodMk_left))
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left hz.lintegral_prod_right'] at hv
  refine (hv.trans (mul_le_mul_right (add_le_add ez hx) _)).trans ?_
  calc
    _ = 10 * ν univ * E := by ring
    _ ≤ 12 * ν univ * E := mul_le_mul_left (mul_le_mul_left (by norm_num) _) _

/-- Control of the three-body mass by the overlap and of the overlap variance
by the three single-coordinate oscillations. -/
theorem overlap_bounds (hf : Measurable fun p : A × Y₂ => f p.1 p.2.1 p.2.2)
    (hg : Measurable fun p : D × X 3 => g p.1 p.2)
    (hf₁ : ∀ᵐ x ∂ν, (∫⁻ a, ∫⁻ z, ‖f a z x‖ₑ ^ 2 ∂ν ∂μA) ≤ 1)
    (hg₁ : ∀ᵐ x ∂ν, (∫⁻ b, ‖g b x‖ₑ ^ 2 ∂μB) ≤ 1)
    (hfx : (∫⁻ a, ∫⁻ z, ∫⁻ x, ∫⁻ y, ‖f a z x - f a z y‖ₑ ^ 2 ∂ν ∂ν ∂ν ∂μA) ≤ E)
    (hfz : (∫⁻ a, ∫⁻ x, ∫⁻ z, ∫⁻ t, ‖f a z x - f a t x‖ₑ ^ 2 ∂ν ∂ν ∂ν ∂μA) ≤ E)
    (hgy : (∫⁻ b, ∫⁻ x, ∫⁻ y, ‖g b x - g b y‖ₑ ^ 2 ∂ν ∂ν ∂μB) ≤ E) :
    (∫⁻ p, ∫⁻ v, ‖overlap f g p v‖ₑ ^ 2 ∂ν.prod ν ∂μA.prod μB) ≠ ∞ ∧
    (∫⁻ p, ∫⁻ v, ‖f p.1 v.1 v.2.1 * g p.2 v.2.2‖ₑ ^ 2 ∂ν.prod (ν.prod ν) ∂μA.prod μB) ≤
      2 * ν univ * (∫⁻ p, ∫⁻ v, ‖overlap f g p v‖ₑ ^ 2 ∂ν.prod ν ∂μA.prod μB) + 2 * E ∧
    (∫⁻ p, ∫⁻ v, ‖overlap f g p v.1 - overlap f g p v.2‖ₑ ^ 2
      ∂(ν.prod ν).prod (ν.prod ν) ∂μA.prod μB) ≤ 12 * ν univ * E := by
  have eg := error_g (f := f) (g := g) hf hg hf₁ hgy
  have ex := error_f_x (f := f) (g := g) hf hg hg₁ hfx
  have ez := error_f_z (f := f) (g := g) hf hg hg₁ hfz
  have hx := error_x_bound (f := f) (g := g) hf hg ex eg
  exact ⟨S_ne_top (f := f) (g := g) hf hg hf₁ hg₁, H_bound (f := f) (g := g) hf hg eg,
    variance_bound (h := overlap f g) (measurable_overlap hf hg) ez hx⟩

end GCOT.Triple
end
