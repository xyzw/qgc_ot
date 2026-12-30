import GCOT.Conf

/-!
# Interactions of positive type

`PosType w` is the property `∬ w(x-y) (g-h)(x) (g-h)(y) ≥ 0`, written without subtractions for
functions with values in `[0,∞]`. The Coulomb potential is of positive type in all dimensions
(`posType_coul`, in `GCOT.CoulombPos`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ}

/-- The mutual interaction `∬ w(x-y) g(x) h(y) dx dy`. -/
noncomputable def mutD (w : X d → ℝ≥0∞) (g h : X d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, w (x - y) * (g x * h y)

/-- The interaction `w` is of positive type. -/
def PosType (w : X d → ℝ≥0∞) : Prop :=
  ∀ g h : X d → ℝ≥0∞, Measurable g → Measurable h → 2 * mutD w g h ≤ mutD w g g + mutD w h h

/-- The mutual interaction for particles with spin. -/
noncomputable def mutS (w : X d → ℝ≥0∞) (g h : Pt d q → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * (g x * h y) ∂(ptMeas d q) ∂(ptMeas d q)

lemma lintegral_ptMeas {F : Pt d q → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(ptMeas d q) = ∫⁻ x, ∑ s, F (x, s) := by
  unfold ptMeas
  rw [lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_count, tsum_fintype]

lemma lintegral₂_add {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {F G : α → α → ℝ≥0∞} (hF : Measurable fun p : α × α => F p.1 p.2) :
    ∫⁻ x, ∫⁻ y, (F x y + G x y) ∂μ ∂μ
      = ∫⁻ x, ∫⁻ y, F x y ∂μ ∂μ + ∫⁻ x, ∫⁻ y, G x y ∂μ ∂μ := by
  have h1 : Measurable fun x => ∫⁻ y, F x y ∂μ := hF.lintegral_prod_right'
  rw [← lintegral_add_left h1]
  refine lintegral_congr fun x => ?_
  have h2 : Measurable fun y => F x y := hF.comp measurable_prodMk_left
  rw [← lintegral_add_left h2]

lemma mutS_eq {w : X d → ℝ≥0∞} (hw : Measurable w) {g h : Pt d q → ℝ≥0∞} (hg : Measurable g)
    (hh : Measurable h) :
    mutS w g h = mutD w (fun x => ∑ s, g (x, s)) (fun x => ∑ s, h (x, s)) := by
  unfold mutS mutD
  have hm : Measurable fun p : Pt d q × Pt d q => w (p.1.1 - p.2.1) * (g p.1 * h p.2) :=
    (hw.comp (by fun_prop)).mul ((hg.comp measurable_fst).mul (hh.comp measurable_snd))
  have hm1 : Measurable fun x : Pt d q => ∫⁻ y, w (x.1 - y.1) * (g x * h y) ∂(ptMeas d q) :=
    hm.lintegral_prod_right'
  rw [lintegral_ptMeas hm1]
  refine lintegral_congr fun x => ?_
  have hms : ∀ s : Fin q, Measurable fun y : Pt d q => w (x - y.1) * (g (x, s) * h y) := fun s =>
    (hw.comp (by fun_prop)).mul (hh.const_mul _)
  have e1 : ∀ s : Fin q, ∫⁻ y : Pt d q, w (x - y.1) * (g (x, s) * h y) ∂(ptMeas d q)
      = ∫⁻ y : X d, ∑ s', w (x - y) * (g (x, s) * h (y, s')) := fun s => lintegral_ptMeas (hms s)
  have hms2 : ∀ s : Fin q, Measurable fun y : X d => ∑ s', w (x - y) * (g (x, s) * h (y, s')) := by
    intro s
    refine Finset.measurable_fun_sum _ fun s' _ => ?_
    have h1 : Measurable fun y : X d => w (x - y) := hw.comp (measurable_const.sub measurable_id)
    have h2 : Measurable fun y : X d => h (y, s') := hh.comp measurable_prodMk_right
    exact h1.mul (h2.const_mul _)
  show ∑ s, ∫⁻ y : Pt d q, w (x - y.1) * (g (x, s) * h y) ∂(ptMeas d q) = _
  simp_rw [e1]
  rw [← lintegral_finsetSum _ fun s _ => hms2 s]
  refine lintegral_congr fun y => ?_
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul]

lemma PosType.spin {w : X d → ℝ≥0∞} (hw : Measurable w) (hp : PosType w) {g h : Pt d q → ℝ≥0∞}
    (hg : Measurable g) (hh : Measurable h) : 2 * mutS w g h ≤ mutS w g g + mutS w h h := by
  rw [mutS_eq hw hg hh, mutS_eq hw hg hg, mutS_eq hw hh hh]
  exact hp _ _ (Finset.measurable_fun_sum _ fun s _ => hg.comp (by fun_prop))
    (Finset.measurable_fun_sum _ fun s _ => hh.comp (by fun_prop))

lemma mutS_comm {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {g h : Pt d q → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h) : mutS w g h = mutS w h g := by
  unfold mutS
  have hm : Measurable fun p : Pt d q × Pt d q => w (p.1.1 - p.2.1) * (g p.1 * h p.2) :=
    (hw.comp (by fun_prop)).mul ((hg.comp measurable_fst).mul (hh.comp measurable_snd))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  rw [← hwe, neg_sub, mul_comm (g y)]

/-- The key inequality: the exchange term `Re h(x) conj h(y)`, `h = h₁ + i h₂`, has a non-negative
interaction energy. -/
theorem PosType.exchange_le {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hp : PosType w) {h₁ h₂ : Pt d q → ℝ} (h1m : Measurable h₁) (h2m : Measurable h₂)
    {A : Pt d q → Pt d q → ℝ} (hAm : Measurable fun p : Pt d q × Pt d q => A p.1 p.2)
    (hA : ∀ x y, |h₁ x| * |h₁ y| + |h₂ x| * |h₂ y| ≤ A x y) :
    ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * ENNReal.ofReal (A x y - (h₁ x * h₁ y + h₂ x * h₂ y))
        ∂(ptMeas d q) ∂(ptMeas d q)
      ≤ ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * ENNReal.ofReal (A x y) ∂(ptMeas d q) ∂(ptMeas d q) := by
  set p₁ : Pt d q → ℝ≥0∞ := fun x => ENNReal.ofReal (h₁ x)
  set n₁ : Pt d q → ℝ≥0∞ := fun x => ENNReal.ofReal (-h₁ x)
  set p₂ : Pt d q → ℝ≥0∞ := fun x => ENNReal.ofReal (h₂ x)
  set n₂ : Pt d q → ℝ≥0∞ := fun x => ENNReal.ofReal (-h₂ x)
  have mp1 : Measurable p₁ := h1m.ennreal_ofReal
  have mn1 : Measurable n₁ := h1m.neg.ennreal_ofReal
  have mp2 : Measurable p₂ := h2m.ennreal_ofReal
  have mn2 : Measurable n₂ := h2m.neg.ennreal_ofReal
  have hwp : Measurable fun p : Pt d q × Pt d q => w (p.1.1 - p.2.1) := hw.comp (by fun_prop)
  -- real and imaginary parts
  have hpt : ∀ a b : ℝ, ∃ P N : ℝ, 0 ≤ P ∧ 0 ≤ N ∧ P + N = |a| * |b| ∧ P - N = a * b ∧
      ENNReal.ofReal a * ENNReal.ofReal b + ENNReal.ofReal (-a) * ENNReal.ofReal (-b)
        = ENNReal.ofReal P ∧
      ENNReal.ofReal a * ENNReal.ofReal (-b) + ENNReal.ofReal (-a) * ENNReal.ofReal b
        = ENNReal.ofReal N := by
    intro a b
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · refine ⟨a * b, 0, by positivity, le_rfl, ?_, by ring, ?_, ?_⟩
      · rw [abs_of_nonneg ha, abs_of_nonneg hb, add_zero]
      · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 ha), zero_mul, add_zero, ENNReal.ofReal_mul ha]
      · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 ha), ENNReal.ofReal_of_nonpos (neg_nonpos.2 hb)]
        simp
    · refine ⟨0, -(a * b), le_rfl, by nlinarith, ?_, by ring, ?_, ?_⟩
      · rw [abs_of_nonneg ha, abs_of_nonpos hb]; ring
      · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 ha), ENNReal.ofReal_of_nonpos hb]; simp
      · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 ha), zero_mul, add_zero, ← ENNReal.ofReal_mul ha]
        congr 1; ring
    · refine ⟨0, -(a * b), le_rfl, by nlinarith, ?_, by ring, ?_, ?_⟩
      · rw [abs_of_nonpos ha, abs_of_nonneg hb]; ring
      · rw [ENNReal.ofReal_of_nonpos ha, ENNReal.ofReal_of_nonpos (neg_nonpos.2 hb)]; simp
      · rw [ENNReal.ofReal_of_nonpos ha, zero_mul, zero_add, ← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring
    · refine ⟨a * b, 0, by nlinarith, le_rfl, ?_, by ring, ?_, ?_⟩
      · rw [abs_of_nonpos ha, abs_of_nonpos hb]; ring
      · rw [ENNReal.ofReal_of_nonpos ha, zero_mul, zero_add, ← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring
      · rw [ENNReal.ofReal_of_nonpos ha, ENNReal.ofReal_of_nonpos hb]; simp
  let Rp : Pt d q → Pt d q → ℝ≥0∞ := fun x y =>
    (p₁ x * p₁ y + n₁ x * n₁ y) + (p₂ x * p₂ y + n₂ x * n₂ y)
  let Rn : Pt d q → Pt d q → ℝ≥0∞ := fun x y =>
    (p₁ x * n₁ y + n₁ x * p₁ y) + (p₂ x * n₂ y + n₂ x * p₂ y)
  have key : ∀ x y, ENNReal.ofReal (A x y - (h₁ x * h₁ y + h₂ x * h₂ y)) + Rp x y
      = ENNReal.ofReal (A x y) + Rn x y ∧ Rp x y ≤ ENNReal.ofReal (A x y) := by
    intro x y
    obtain ⟨P, N, hP, hN, e1, e2, e3, e4⟩ := hpt (h₁ x) (h₁ y)
    obtain ⟨P', N', hP', hN', e1', e2', e3', e4'⟩ := hpt (h₂ x) (h₂ y)
    have hAxy := hA x y
    have r1 : Rp x y = ENNReal.ofReal (P + P') := by
      rw [ENNReal.ofReal_add hP hP', ← e3, ← e3']
    have r2 : Rn x y = ENNReal.ofReal (N + N') := by
      rw [ENNReal.ofReal_add hN hN', ← e4, ← e4']
    rw [r1, r2, ← ENNReal.ofReal_add (by linarith) (by positivity),
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
    exact ⟨by congr 1; linarith, ENNReal.ofReal_le_ofReal (by linarith)⟩
  have mpp : ∀ {a b : Pt d q → ℝ≥0∞}, Measurable a → Measurable b →
      Measurable fun p : Pt d q × Pt d q => w (p.1.1 - p.2.1) * (a p.1 * b p.2) := fun ha hb =>
    hwp.mul ((ha.comp measurable_fst).mul (hb.comp measurable_snd))
  have split : ∀ {a b a' b' : Pt d q → ℝ≥0∞}, Measurable a → Measurable b → Measurable a' →
      Measurable b' → ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * (a x * b y + a' x * b' y)
        ∂(ptMeas d q) ∂(ptMeas d q) = mutS w a b + mutS w a' b' := by
    intro a b a' b' ha hb ha' hb'
    unfold mutS
    simp_rw [mul_add]
    exact lintegral₂_add (F := fun x y => w (x.1 - y.1) * (a x * b y)) (mpp ha hb)
  have mR : ∀ {a b a' b' : Pt d q → ℝ≥0∞}, Measurable a → Measurable b → Measurable a' →
      Measurable b' → Measurable fun p : Pt d q × Pt d q =>
        w (p.1.1 - p.2.1) * (a p.1 * b p.2 + a' p.1 * b' p.2) := fun ha hb ha' hb' =>
    hwp.mul (((ha.comp measurable_fst).mul (hb.comp measurable_snd)).add
      ((ha'.comp measurable_fst).mul (hb'.comp measurable_snd)))
  have split2 : ∀ {F G : Pt d q → Pt d q → ℝ≥0∞},
      Measurable (fun p : Pt d q × Pt d q => w (p.1.1 - p.2.1) * F p.1 p.2) →
      ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * (F x y + G x y) ∂(ptMeas d q) ∂(ptMeas d q)
        = ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * F x y ∂(ptMeas d q) ∂(ptMeas d q)
          + ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * G x y ∂(ptMeas d q) ∂(ptMeas d q) := by
    intro F G hF
    simp_rw [mul_add]
    exact lintegral₂_add (F := fun x y => w (x.1 - y.1) * F x y) hF
  have iP : ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * Rp x y ∂(ptMeas d q) ∂(ptMeas d q)
      = (mutS w p₁ p₁ + mutS w n₁ n₁) + (mutS w p₂ p₂ + mutS w n₂ n₂) := by
    rw [split2 (mR mp1 mp1 mn1 mn1), split mp1 mp1 mn1 mn1, split mp2 mp2 mn2 mn2]
  have iN : ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * Rn x y ∂(ptMeas d q) ∂(ptMeas d q)
      = 2 * mutS w p₁ n₁ + 2 * mutS w p₂ n₂ := by
    rw [split2 (mR mp1 mn1 mn1 mp1), split mp1 mn1 mn1 mp1, split mp2 mn2 mn2 mp2,
      mutS_comm hw hwe mn1 mp1, mutS_comm hw hwe mn2 mp2, two_mul, two_mul]
  have iPN : ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * Rn x y ∂(ptMeas d q) ∂(ptMeas d q)
      ≤ ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * Rp x y ∂(ptMeas d q) ∂(ptMeas d q) := by
    rw [iP, iN]
    exact add_le_add (hp.spin hw mp1 mn1) (hp.spin hw mp2 mn2)
  have iA : ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * Rp x y ∂(ptMeas d q) ∂(ptMeas d q)
      ≤ ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * ENNReal.ofReal (A x y) ∂(ptMeas d q) ∂(ptMeas d q) := by
    gcongr with x y
    exact (key x y).2
  set IA := ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * ENNReal.ofReal (A x y) ∂(ptMeas d q) ∂(ptMeas d q) with hIA
  by_cases hfin : IA = ∞
  · rw [hfin]; exact le_top
  have hPfin : ∫⁻ x, ∫⁻ y, w (x.1 - y.1) * Rp x y ∂(ptMeas d q) ∂(ptMeas d q) ≠ ∞ :=
    ne_top_of_le_ne_top hfin iA
  refine (ENNReal.add_le_add_iff_right hPfin).1 ?_
  have mA : Measurable fun p : Pt d q × Pt d q => w (p.1.1 - p.2.1)
      * ENNReal.ofReal (A p.1 p.2) := hwp.mul hAm.ennreal_ofReal
  have mAr : Measurable fun p : Pt d q × Pt d q => w (p.1.1 - p.2.1)
      * ENNReal.ofReal (A p.1 p.2 - (h₁ p.1 * h₁ p.2 + h₂ p.1 * h₂ p.2)) :=
    hwp.mul (hAm.sub (((h1m.comp measurable_fst).mul (h1m.comp measurable_snd)).add
      ((h2m.comp measurable_fst).mul (h2m.comp measurable_snd)))).ennreal_ofReal
  rw [← split2 (F := fun x y => ENNReal.ofReal (A x y - (h₁ x * h₁ y + h₂ x * h₂ y))) mAr]
  simp_rw [(key _ _).1]
  rw [split2 (F := fun x y => ENNReal.ofReal (A x y)) mA]
  gcongr

end GCOT
