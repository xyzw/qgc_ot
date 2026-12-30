import GCOT.CanCut
import GCOT.CanSwap
import GCOT.CanConst

/-!
# Canonical weighted diagonal estimates

We use the normalized cutoff on each branch of the fixed-cardinality
exchange. Integrating the second copy removes that cutoff from the
interaction term and controls the kinetic error by the conditional bound.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GCOT

variable {d q N : ℕ} {s : Stat} {ħ r R p : ℝ} {w : X d → ℝ≥0∞} {C : Comp d q s N}

namespace CanScale

/-- The paper's concentration parameter gives an admissible scale. We write
the strict half-mass condition without division, in the extended nonnegative
reals used for measures. -/
theorem of_concentration (hN : 2 ≤ N) (ht : C.trace = 1) (hr : 0 < r) (hrR : r < R)
    (hp : 2 * ((N - 1 : ℕ) : ℝ≥0∞) * (⨆ z, C.dens (Metric.ball z R)) < (N : ℝ≥0∞)) :
    CanScale C r R (((N - 1 : ℕ) : ℝ≥0∞) * (⨆ z, C.dens (Metric.ball z R)) / N).toReal := by
  have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  let m := ⨆ z, C.dens (Metric.ball z R)
  let a := ((N - 1 : ℕ) : ℝ≥0∞) * m / N
  have h : 2 * a < 1 := by
    unfold a
    rw [ENNReal.div_eq_inv_mul, mul_left_comm, ← ENNReal.div_eq_inv_mul, ← mul_assoc,
      ENNReal.div_lt_iff (Or.inl hn) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact hp
  have hf : a ≠ ∞ := by
    intro e
    rw [e, ENNReal.mul_top (by norm_num)] at h
    exact (not_lt_of_ge le_top) h
  change CanScale C r R a.toReal
  refine ⟨ht, hr, hrR, ENNReal.toReal_nonneg, ?_, fun z => ?_⟩
  · simpa [ENNReal.toReal_mul] using
      (ENNReal.toReal_lt_toReal (ne_top_of_lt h) ENNReal.one_ne_top).2 h
  · rw [ENNReal.ofReal_toReal hf, show a = ((N - 1 : ℕ) : ℝ≥0∞) * m / N from rfl,
      ENNReal.mul_div_cancel hn (ENNReal.natCast_ne_top N)]
    exact mul_le_mul_right (le_iSup (fun y => C.dens (Metric.ball y R)) z) _

noncomputable def amp (C : Comp d q s N) (r R : ℝ) (G : Fin N → (Fin N → X d) → ℝ)
    (ij : Fin N × Fin N) (z : Fin N ⊕ Fin N → X d) :=
  G ij.1 (z ∘ Sum.inl) * canL C r R ij z

variable {G : Fin N → (Fin N → X d) → ℝ}

lemma bl_amp (hs : CanScale C r R p) (hG : ∀ i, BL (G i)) (ij : Fin N × Fin N) :
    BL (amp C r R G ij) :=
  ((hG ij.1).comp GC.Scale.lip_inl).mul (hs.bl ij)

lemma amp_equiv (C : Comp d q s N) (r R : ℝ) (he : EquivG G) :
    SwapEquivar (amp C r R G) := by
  intro π σ ij z
  have e : (z ∘ Equiv.Perm.sumCongr π σ) ∘ Sum.inl = (z ∘ Sum.inl) ∘ π := by ext1 k; simp
  unfold amp
  rw [canL_perm, e, he]

lemma amp_sep (hs : CanScale C r R p) (G : Fin N → (Fin N → X d) → ℝ) :
    SwapSep r (amp C r R G) := by
  intro ij z hz
  have hn : canL C r R ij z ≠ 0 := right_ne_zero_of_mul hz
  constructor <;> intro k hk <;> rw [dist_eq_norm]
  · exact hs.left hn hk
  · exact hs.right hn hk

lemma amp_weight (hs : CanScale C r R p) (G : Fin N → (Fin N → X d) → ℝ)
    (i j : Fin N) (x : Fin N → X d) (F : ℝ≥0∞) :
    ∫⁻ y, ENNReal.ofReal (amp C r R G (i,j) (joinP (x,y)) ^ 2) * F ∂C.plaw =
      ENNReal.ofReal (G i x ^ 2) * F := by
  change ∫⁻ y, ENNReal.ofReal ((G i x * canL C r R (i,j) (joinP (x,y))) ^ 2) * F ∂C.plaw = _
  have hm := ((CanCut.meas_join (hs.bl (i,j)) x).pow_const 2).ennreal_ofReal
  simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_mul_const _ (hm.const_mul _), lintegral_const_mul _ hm, hs.normL, mul_one]

lemma amp_self (hs : CanScale C r R p) (hw : Measurable w)
    (hG : ∀ i, BL (G i)) (i j : Fin N) :
    ∫⁻ z, ENNReal.ofReal (amp C r R G (i,j) z ^ 2) * selfP w i (z ∘ Sum.inl) ∂C.swapLaw =
      ∫⁻ x, ENNReal.ofReal (G i x ^ 2) * selfP w i x ∂C.plaw := by
  have hm := ((hs.bl_amp hG (i,j)).continuous.measurable.pow_const 2).ennreal_ofReal
  have hms : Measurable fun z => ENNReal.ofReal (amp C r R G (i,j) z ^ 2) *
      selfP w i (z ∘ Sum.inl) := hm.mul ((measurable_selfP hw i).comp (by fun_prop))
  rw [C.lintegral_swapLaw hms]
  exact lintegral_congr fun x => hs.amp_weight G i j x (selfP w i x)

lemma amp_cost (hs : CanScale C r R p) (hG : ∀ i, BL (G i)) (i j : Fin N) (B : ℝ≥0∞) (ħ : ℝ) :
    ∫⁻ z, ENNReal.ofReal (amp C r R G (i,j) z ^ 2) * B +
        ENNReal.ofReal (ħ ^ 2) * gradSqP (amp C r R G (i,j)) z ∂C.swapLaw ≤
      ∫⁻ x, ENNReal.ofReal (G i x ^ 2) *
        (B + ENNReal.ofReal (ħ ^ 2) * ENNReal.ofReal (4*p/((1-2*p)*(R-r)^2))) +
          ENNReal.ofReal (ħ ^ 2) * gradSqP (G i) x ∂C.plaw := by
  have hu := hs.bl_amp hG (i,j)
  have hm := (hu.continuous.measurable.pow_const 2).ennreal_ofReal
  have hm' := measurable_gradSqP hu.continuous
  have hms : Measurable fun z => ENNReal.ofReal (amp C r R G (i,j) z ^ 2) * B +
      ENNReal.ofReal (ħ ^ 2) * gradSqP (amp C r R G (i,j)) z :=
    (hm.mul_const _).add (hm'.const_mul _)
  rw [C.lintegral_swapLaw hms]
  refine lintegral_mono_ae ?_
  filter_upwards [C.plaw_ac.ae_le (hs.gradL (hG i) i j)] with x hx
  have hm1 := ((CanCut.meas_join hu x).pow_const 2).ennreal_ofReal
  rw [lintegral_add_left (hm1.mul_const B), hs.amp_weight,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (add_le_add le_rfl (mul_le_mul_right hx _)).trans (le_of_eq (by ring))

end CanScale

/-- The canonical weighted estimate, embedded in the single occupied sector. -/
theorem canonical_diagBound (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {C : Comp d q s N} (h : C.IsCanonical ħ w) (hs : CanScale C r R p) :
    (GC.single N C).DiagBound ħ w (canB N s ħ w r R p) := by
  intro M G hG he
  by_cases hMN : M = N
  · subst M
    rw [GC.single_same]
    by_cases hN : N = 0
    · subst N; simp
    have hx := canonical_exchange hw hwe h hs.pos (hs.bl_amp hG)
      (CanScale.amp_equiv C r R he) (hs.amp_sep G)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hx
    simp only [hs.amp_self hw hG, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hx
    refine (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hN : (N : ℝ≥0∞) ≠ 0)
      (ENNReal.natCast_ne_top N)).1 ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine hx.trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.sum_le_sum fun j _ => hs.amp_cost hG i j _ ħ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  · rw [GC.single_ne hMN]
    have h0 : (Comp.zero d q s M).plaw = 0 := by
      rw [← Measure.measure_univ_eq_zero, Comp.plaw_univ]; simp
    simp [h0]

/-- The estimate with one marked particle, for every bounded Lipschitz function `G`. -/
theorem canonical_diagonal (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {C : Comp d q s N} (h : C.IsCanonical ħ w) (hs : CanScale C r R p)
    (i : Fin N) {G : (Fin N → X d) → ℝ} (hG : BL G) :
    ∫⁻ x, ENNReal.ofReal (G x ^ 2) * selfP w i x ∂C.plaw ≤
      ∫⁻ x, ENNReal.ofReal (G x ^ 2) * canB N s ħ w r R p +
        ENNReal.ofReal (ħ ^ 2) * gradSqP G x ∂C.plaw := by
  simpa only [GC.single_same] using (canonical_diagBound hw hwe h hs).marked hw i hG

theorem canonical_pair_le (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {C : Comp d q s N} (h : C.IsCanonical ħ w) (hs : CanScale C r R p) :
    ∫⁻ z, w (z.1 - z.2) ∂C.pair ≤ (N : ℝ≥0∞) * canB N s ħ w r R p := by
  simpa only [GC.single_same, h.trace_eq, mul_one] using
    (canonical_diagBound hw hwe h hs).pair_le hw N

/-- Canonical interaction bound per particle. -/
theorem canonical_pair (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {C : Comp d q s N} (h : C.IsCanonical ħ w) (hs : CanScale C r R p) (hN : 1 ≤ N) :
    (N : ℝ≥0∞)⁻¹ * ∫⁻ z, w (z.1 - z.2) ∂C.pair ≤ canB N s ħ w r R p :=
  norm_aux (by exact_mod_cast (show N ≠ 0 by omega)) (ENNReal.natCast_ne_top N)
    ((canonical_pair_le hw hwe h hs).trans (mul_comm _ _).le)

end GCOT

