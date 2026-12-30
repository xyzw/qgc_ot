import GCOT.TransferCore

/-! # Partition of unity shared by insertion and exchange at fixed N -/
open MeasureTheory
open scoped ENNReal NNReal

namespace GCOT

variable {d q N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
  {f : P × (ι → Pt d q) → ℂ} {u : Fin N → (ι → X d) → ℝ} {t M : ℝ} {L : ℝ≥0}

/-- A host with N possible outgoing marks. The option `none` keeps the host intact. -/
noncomputable def canBranch (f : P × (ι → Pt d q) → ℂ) (u : Fin N → (ι → X d) → ℝ)
    (t : ℝ) (o : Option (Fin N)) (z : P × (ι → Pt d q)) : ℂ :=
  (smallG u t o (pos z.2) : ℂ) * f z

lemma measurable_canBranch (hf : Measurable f) (hL : ∀ i, LipschitzWith L (u i)) (o : Option (Fin N)) :
    Measurable (canBranch f u t o) :=
  (Complex.measurable_ofReal.comp ((measurable_smallG (fun i => (hL i).continuous) o).comp
    (measurable_pos.comp measurable_snd))).mul hf

lemma sum_canBranch (hf : Measurable f) (hL : ∀ i, LipschitzWith L (u i)) (hM : ∀ i x, |u i x| ≤ M)
    (ht : 0 ≤ t) (htM : t * (N * M ^ 2) ≤ 1 / 2)
    {H : (ι → Pt d q) → ℝ≥0∞} (hH : Measurable H) :
    ∑ o, expect μ (canBranch f u t o) H = expect μ f H := by
  have htM' : t * (Fintype.card (Fin N) * M ^ 2) ≤ 1 / 2 := by simpa using htM
  have he (o) : expect μ (canBranch f u t o) H =
      expect μ f (fun z => ENNReal.ofReal (smallG u t o (pos z) ^ 2) * H z) :=
    expect_mul_left μ f (fun z => smallG u t o (pos z)) H
  have hm (o) : Measurable fun z : ι → Pt d q => ENNReal.ofReal (smallG u t o (pos z) ^ 2) * H z :=
    ((((measurable_smallG (fun i => (hL i).continuous) o).comp measurable_pos).pow_const 2).ennreal_ofReal).mul hH
  simp_rw [he]
  rw [← expect_sum μ hf hm]
  congr 1
  ext1 z
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    sum_smallG_sq hM ht htM', ENNReal.ofReal_one, one_mul]

lemma expect_canBranch_some (ht : 0 ≤ t) (j : Fin N) (H : (ι → Pt d q) → ℝ≥0∞) :
    expect μ (canBranch f u t (some j)) H = ENNReal.ofReal t *
      expect μ f (fun z => ENNReal.ofReal (u j (pos z) ^ 2) * H z) := by
  unfold canBranch
  rw [expect_mul_left μ f (fun z => smallG u t (some j) (pos z)) H, ← expect_const_mul μ ENNReal.ofReal_ne_top]
  congr 1
  ext1 z
  simp only [smallG]
  rw [mul_pow, Real.sq_sqrt ht, ENNReal.ofReal_mul ht, mul_assoc]

end GCOT
