import GCOT.IBP
import GCOT.Exclusion

/-!
# The weak form of the gradient on a cube

For `v = r f` and a cube `Q` on which `r` is bounded from below we show `∫_Q s (∂_c f) = - ∫_Q (∂_c s) f` for the products `s` of sines and cosines
which vanish on the two faces orthogonal to `e_c`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

/-! ### The function `t ↦ 1/t` made Lipschitz -/

/-- `1/t` for `t ≥ δ` and `t/δ²` for `t ≤ δ`. -/
noncomputable def invG (δ t : ℝ) : ℝ := t / max t δ ^ 2

lemma invG_of_ge {δ t : ℝ} (hδ : 0 < δ) (h : δ ≤ t) : invG δ t = t⁻¹ := by
  unfold invG; rw [max_eq_left h]; have : t ≠ 0 := (hδ.trans_le h).ne'; field_simp

lemma invG_of_le {δ t : ℝ} (h : t ≤ δ) : invG δ t = t / δ ^ 2 := by unfold invG; rw [max_eq_right h]

lemma measurable_invG (δ : ℝ) : Measurable (invG δ) := by unfold invG; fun_prop

lemma invG_lip {δ : ℝ} (hδ : 0 < δ) : LipschitzOnWith (Real.toNNReal (δ ^ 2)⁻¹) (invG δ) (Ici 0) := by
  have hK : ((Real.toNNReal (δ ^ 2)⁻¹ : ℝ≥0) : ℝ) = (δ ^ 2)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t → |invG δ t - invG δ s| ≤ (δ ^ 2)⁻¹ * (t - s) := by
    have a1 : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ δ → |invG δ t - invG δ s| ≤ (δ ^ 2)⁻¹ * (t - s) := fun s t hs hst ht => by
      rw [invG_of_le ht, invG_of_le (hst.trans ht), ← sub_div, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_eq_mul_inv, mul_comm]
    have a2 : ∀ s t : ℝ, δ ≤ s → s ≤ t → |invG δ t - invG δ s| ≤ (δ ^ 2)⁻¹ * (t - s) := fun s t hs hst => by
      have hs0 := hδ.trans_le hs
      have ht0 := hs0.trans_le hst
      rw [invG_of_ge hδ (hs.trans hst), invG_of_ge hδ hs, abs_sub_comm, inv_sub_inv hs0.ne' ht0.ne', abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
        div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (by linarith)
      nlinarith
    intro s t hs hst
    rcases le_total t δ with ht | ht
    · exact a1 s t hs hst ht
    rcases le_total δ s with hs' | hs'
    · exact a2 s t hs' hst
    have b1 := a1 s δ hs hs' le_rfl
    have b2 := a2 δ t le_rfl ht
    calc |invG δ t - invG δ s| ≤ |invG δ t - invG δ δ| + |invG δ δ - invG δ s| := abs_sub_le _ _ _
      _ ≤ (δ ^ 2)⁻¹ * (t - δ) + (δ ^ 2)⁻¹ * (δ - s) := add_le_add b2 b1
      _ = _ := by ring
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [hK, Real.dist_eq, Real.dist_eq]
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 h)]; exact key s t hs h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact key t s ht h

lemma hasDerivAt_invG {δ t : ℝ} (hδ : 0 < δ) (h : δ < t) : HasDerivAt (invG δ) (-(t ^ 2)⁻¹) t := by
  have h0 : t ≠ 0 := (hδ.trans h).ne'
  refine (hasDerivAt_inv h0).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds h] with s hs
  exact invG_of_ge hδ hs.le

/-! ### The test functions -/

/-- `sin(κ (u - a))` on `(a, a + ℓ)`, extended by zero. -/
noncomputable def sinT (κ a ℓ u : ℝ) : ℝ := Real.sin (κ * (max a (min u (a + ℓ)) - a))

lemma sinT_zero {κ a ℓ : ℝ} (hℓ : 0 < ℓ) (hκ : Real.sin (κ * ℓ) = 0) {u : ℝ} (hu : u ∉ Ioo a (a + ℓ)) : sinT κ a ℓ u = 0 := by
  unfold sinT
  rcases le_or_gt u a with h | h
  · rw [min_eq_left (by linarith), max_eq_left h]; simp
  · have h2 : a + ℓ ≤ u := by by_contra hc; exact hu ⟨h, not_le.1 hc⟩
    rw [min_eq_right h2, max_eq_right (by linarith)]; simpa using hκ

lemma sinT_of_mem {κ a ℓ u : ℝ} (hu : u ∈ Ioo a (a + ℓ)) : sinT κ a ℓ u = Real.sin (κ * (u - a)) := by
  unfold sinT; rw [min_eq_left hu.2.le, max_eq_right hu.1.le]

lemma sinT_lip (κ a ℓ u v : ℝ) : |sinT κ a ℓ u - sinT κ a ℓ v| ≤ |κ| * |u - v| := by
  unfold sinT
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  rw [← mul_sub, abs_mul, sub_sub_sub_cancel_right]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h := ((LipschitzWith.id (α := ℝ)).min_const (a + ℓ)).const_max a
  have := h.dist_le_mul u v
  simpa [Real.dist_eq] using this

lemma abs_sinT_le (κ a ℓ u : ℝ) : |sinT κ a ℓ u| ≤ 1 := Real.abs_sin_le_one _

lemma measurable_sinT (κ a ℓ : ℝ) : Measurable (sinT κ a ℓ) := by unfold sinT; fun_prop

lemma hasDerivAt_sinT {κ a ℓ : ℝ} (hℓ : 0 < ℓ) (hκ : Real.sin (κ * ℓ) = 0) {u : ℝ} (h1 : u ≠ a) (h2 : u ≠ a + ℓ) :
    HasDerivAt (sinT κ a ℓ) ((Ioo a (a + ℓ)).indicator (fun u => κ * Real.cos (κ * (u - a))) u) u := by
  by_cases hu : u ∈ Ioo a (a + ℓ)
  · rw [indicator_of_mem hu]
    have h : HasDerivAt (fun u => Real.sin (κ * (u - a))) (κ * Real.cos (κ * (u - a))) u := by
      have := ((((hasDerivAt_id u).sub_const a).const_mul κ)).sin
      simpa [mul_comm] using this
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
    exact sinT_of_mem hs
  · rw [indicator_of_notMem hu]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    have : u ∈ (Icc a (a + ℓ))ᶜ := fun h => hu ⟨lt_of_le_of_ne h.1 (Ne.symm h1), lt_of_le_of_ne h.2 h2⟩
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds this] with s hs
    exact sinT_zero hℓ hκ fun h => hs (Ioo_subset_Icc_self h)

/-! ### The cube -/

section cube

variable {d : ℕ}

/-- The open cube with the corner `a` and the side `ℓ`. -/
def cube (a : X d) (ℓ : ℝ) : Set (X d) := {x | ∀ c, x c ∈ Ioo (a c) (a c + ℓ)}

lemma measurableSet_cube (a : X d) (ℓ : ℝ) : MeasurableSet (cube a ℓ) := by
  have : cube a ℓ = ⋂ c, (fun x : X d => x c) ⁻¹' Ioo (a c) (a c + ℓ) := by ext x; simp [cube]
  rw [this]
  exact MeasurableSet.iInter fun c => (by fun_prop : Measurable fun x : X d => x c) measurableSet_Ioo

variable (κ : Fin d → ℝ) (a : X d) (ℓ : ℝ)

/-- The product of cosines. -/
noncomputable def cosP (x : X d) : ℝ := ∏ c, Real.cos (κ c * (x c - a c))

/-- The same product with a sine in the direction `c`. -/
noncomputable def sinP (c : Fin d) (x : X d) : ℝ := Real.sin (κ c * (x c - a c)) * ∏ c' ∈ Finset.univ.erase c, Real.cos (κ c' * (x c' - a c'))

/-- The factor which does not depend on `x_c`, cut off outside of the cube. -/
noncomputable def cutP (c : Fin d) (x : X d) : ℝ :=
  ∏ c' ∈ Finset.univ.erase c, (Ioo (a c') (a c' + ℓ)).indicator (fun u => Real.cos (κ c' * (u - a c'))) (x c')

/-- The test function. -/
noncomputable def tesT (c : Fin d) (x : X d) : ℝ := cutP κ a ℓ c x * sinT (κ c) (a c) ℓ (x c)

variable {κ a ℓ}

lemma measurable_cutP (c : Fin d) : Measurable (cutP κ a ℓ c) := by
  unfold cutP
  refine Finset.measurable_fun_prod _ fun c' _ => ?_
  exact (Measurable.indicator (by fun_prop) measurableSet_Ioo).comp (by fun_prop : Measurable fun x : X d => x c')

lemma measurable_tesT (c : Fin d) : Measurable (tesT κ a ℓ c) :=
  (measurable_cutP c).mul ((measurable_sinT _ _ _).comp (by fun_prop))

lemma abs_cutP_le (c : Fin d) (x : X d) : |cutP κ a ℓ c x| ≤ 1 := by
  unfold cutP
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun c' _ => ?_
  by_cases h : x c' ∈ Ioo (a c') (a c' + ℓ)
  · rw [indicator_of_mem h]; exact Real.abs_cos_le_one _
  · rw [indicator_of_notMem h]; simp

lemma cutP_shift (c : Fin d) (x : X d) (t : ℝ) : cutP κ a ℓ c (x + t • coord c) = cutP κ a ℓ c x := by
  unfold cutP
  refine Finset.prod_congr rfl fun c' hc' => ?_
  have : (x + t • (coord c : X d)) c' = x c' := by
    have h : c' ≠ c := Finset.ne_of_mem_erase hc'
    simp [coord, h]
  rw [this]

lemma coord_shift (c : Fin d) (x : X d) (t : ℝ) : (x + t • (coord c : X d)) c = x c + t := by simp [coord]

lemma tesT_of_mem {x : X d} (hx : x ∈ cube a ℓ) (c : Fin d) : tesT κ a ℓ c x = sinP κ a c x := by
  unfold tesT sinP cutP
  rw [sinT_of_mem (hx c), mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun c' _ => indicator_of_mem (hx c') _

lemma tesT_of_notMem (hℓ : 0 < ℓ) {c : Fin d} (hκ : Real.sin (κ c * ℓ) = 0) {x : X d} (hx : x ∉ cube a ℓ) : tesT κ a ℓ c x = 0 := by
  unfold tesT
  by_cases h : x c ∈ Ioo (a c) (a c + ℓ)
  · have : ∃ c', x c' ∉ Ioo (a c') (a c' + ℓ) := by
      by_contra hc; push Not at hc; exact hx hc
    obtain ⟨c', hc'⟩ := this
    have hne : c' ≠ c := fun e => hc' (e ▸ h)
    unfold cutP
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩) (indicator_of_notMem hc' _), zero_mul]
  · rw [sinT_zero hℓ hκ h, mul_zero]

/-- The derivative of the test function. -/
lemma hasDerivAt_tesT (hℓ : 0 < ℓ) {c : Fin d} (hκ : Real.sin (κ c * ℓ) = 0) {x : X d} (h1 : x c ≠ a c) (h2 : x c ≠ a c + ℓ) :
    HasDerivAt (fun t => tesT κ a ℓ c ((trFlow d (coord c)).act t x)) ((cube a ℓ).indicator (fun x => κ c * cosP κ a x) x) 0 := by
  have e : ∀ t, tesT κ a ℓ c ((trFlow d (coord c)).act t x) = cutP κ a ℓ c x * sinT (κ c) (a c) ℓ (x c + t) := fun t => by
    show tesT κ a ℓ c (x + t • coord c) = _
    unfold tesT
    rw [cutP_shift, coord_shift]
  simp_rw [e]
  have h3 := hasDerivAt_sinT (κ := κ c) hℓ hκ h1 h2
  have h4 : HasDerivAt (fun t => sinT (κ c) (a c) ℓ (x c + t)) ((Ioo (a c) (a c + ℓ)).indicator (fun u => κ c * Real.cos (κ c * (u - a c))) (x c)) 0 := by
    have h5 : HasDerivAt (fun t : ℝ => x c + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    have h6 : HasDerivAt (sinT (κ c) (a c) ℓ) ((Ioo (a c) (a c + ℓ)).indicator (fun u => κ c * Real.cos (κ c * (u - a c))) (x c)) (x c + 0) := by rw [add_zero]; exact h3
    have h7 := h6.comp (0 : ℝ) h5
    rw [mul_one] at h7; exact h7
  refine (h4.const_mul (cutP κ a ℓ c x)).congr_deriv ?_
  by_cases hx : x ∈ cube a ℓ
  · rw [indicator_of_mem hx, indicator_of_mem (hx c)]
    unfold cosP cutP
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c), Finset.prod_congr rfl fun c' _ => indicator_of_mem (hx c') _]; ring
  · rw [indicator_of_notMem hx]
    by_cases h : x c ∈ Ioo (a c) (a c + ℓ)
    · have : ∃ c', x c' ∉ Ioo (a c') (a c' + ℓ) := by
        by_contra hc; push Not at hc; exact hx hc
      obtain ⟨c', hc'⟩ := this
      have hne : c' ≠ c := fun e => hc' (e ▸ h)
      unfold cutP
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩) (indicator_of_notMem hc' _), zero_mul]
    · rw [indicator_of_notMem h, mul_zero]

lemma tesT_dq (c : Fin d) (k : ℕ) (x : X d) : ‖(trFlow d (coord c)).dq k (tesT κ a ℓ c) x‖ₑ ≤ (Real.toNNReal |κ c| : ℝ≥0) := by
  unfold Flow.dq
  have h1 : |tesT κ a ℓ c ((trFlow d (coord c)).act (step k) x) - tesT κ a ℓ c x| ≤ |κ c| * step k := by
    show |tesT κ a ℓ c (x + step k • coord c) - tesT κ a ℓ c x| ≤ _
    unfold tesT
    rw [cutP_shift, coord_shift, ← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_cutP_le c x)).trans ((sinT_lip _ _ _ _ _).trans ?_)
    rw [add_sub_cancel_left, abs_of_pos (step_pos k)]
  rw [smul_eq_mul, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (2 : ℝ) ^ k * |tesT κ a ℓ c ((trFlow d (coord c)).act (step k) x) - tesT κ a ℓ c x| ≤ 2 ^ k * (|κ c| * step k) := by gcongr
    _ = |κ c| * (2 ^ k * step k) := by ring
    _ = _ := by rw [Flow.two_pow_mul_step, mul_one]

lemma ae_coord_ne (c : Fin d) (b : ℝ) : ∀ᵐ x : X d, x c ≠ b := by
  have h := PiLp.volume_preserving_ofLp (Fin d)
  have h2 : ∀ᵐ y : Fin d → ℝ, y c ≠ b := by
    have := (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin d => (volume : Measure ℝ)) c).ae (show ∀ᵐ u : ℝ, u ≠ b from by
      rw [ae_iff]; simp)
    exact this
  exact h.quasiMeasurePreserving.ae h2

/-- **The weak form of the gradient** of `f = v/r` on the cube. -/
theorem cube_ibp (hℓ : 0 < ℓ) (c : Fin d) (hκ : Real.sin (κ c * ℓ) = 0) {v : X d → ℂ} {r : X d → ℝ} (hv : (trFlow d (coord c)).Reg v)
    (hr : (trFlow d (coord c)).Reg r) (hr0 : ∀ x, 0 ≤ r x) {δ : ℝ} (hδ : 0 < δ) (hrδ : ∀ᵐ x ∂(volume.restrict (cube a ℓ)), δ < r x) :
    ∫ x in cube a ℓ, (sinP κ a c x : ℂ) * (((r x)⁻¹ : ℝ) * ((trFlow d (coord c)).deriv v x - ((trFlow d (coord c)).deriv r x / r x) • v x))
      = - (κ c : ℂ) * ∫ x in cube a ℓ, (cosP κ a x : ℂ) * (((r x)⁻¹ : ℝ) * v x) := by
  set τ := trFlow d (coord c) with hτ
  set Q := cube a ℓ with hQ
  have hQm : MeasurableSet Q := measurableSet_cube a ℓ
  set g : X d → ℝ := invG δ ∘ r with hg
  have hgr : τ.Reg g := hr.comp (S := Ici 0) (measurable_invG δ) hr0 (mem_Ici.2 le_rfl) (by unfold invG; simp) (invG_lip hδ)
  set G : X d → ℝ := tesT κ a ℓ c with hG
  have hw : τ.Reg fun x => G x • g x := hgr.smul_lip (C := 1) (K := Real.toNNReal |κ c|) (measurable_tesT c) (fun x => by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.coe_one, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hG]; unfold tesT; rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cutP_le c x)).trans (abs_sinT_le _ _ _ _)) (tesT_dq c)
  have hibp := hv.ibp hw
  rw [ae_restrict_iff' hQm] at hrδ
  -- the derivative of the test function
  have hD : ∀ᵐ x : X d, τ.deriv (fun x => G x • g x) x = Q.indicator (fun x => κ c * cosP κ a x * (r x)⁻¹ - sinP κ a c x * ((r x ^ 2)⁻¹ * τ.deriv r x)) x := by
    filter_upwards [hgr.deriv_smul hw, Flow.deriv_comp (S := Ici 0) hr hr0 hgr, hrδ, ae_coord_ne c (a c), ae_coord_ne c (a c + ℓ)] with x h1 h2 h3 h4 h5
    rw [h1 _ (hasDerivAt_tesT hℓ hκ h4 h5)]
    by_cases hx : x ∈ Q
    · have h6 := h2 _ ((hasDerivAt_invG hδ (h3 hx)).hasFDerivAt.hasFDerivWithinAt)
      rw [indicator_of_mem hx, indicator_of_mem hx, h6, hG, tesT_of_mem hx, hg]
      simp only [Function.comp_apply, smul_eq_mul, invG_of_ge hδ (h3 hx).le, ContinuousLinearMap.toSpanSingleton_apply]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, hG, tesT_of_notMem hℓ hκ hx]; simp
  -- integrability
  have Lv : MemLp v 2 (volume : Measure (X d)) := Flow.memLp_two hv.meas hv.sq
  have Ldv : MemLp (τ.deriv v) 2 (volume : Measure (X d)) := Flow.memLp_two (Flow.measurable_deriv v) (by rw [hv.lintegral_deriv]; exact hv.en)
  have Lw : MemLp (fun x => ((G x • g x : ℝ) : ℂ)) 2 (volume : Measure (X d)) := Flow.memLp_two (Complex.measurable_ofReal.comp hw.meas) (by
    simp_rw [enorm_ofReal']; exact hw.sq)
  have Ldw : MemLp (fun x => ((τ.deriv (fun x => G x • g x) x : ℝ) : ℂ)) 2 (volume : Measure (X d)) :=
    Flow.memLp_two (Complex.measurable_ofReal.comp (Flow.measurable_deriv _)) (by simp_rw [enorm_ofReal']; rw [hw.lintegral_deriv]; exact hw.en)
  have Ldr : MemLp (fun x => ((τ.deriv r x : ℝ) : ℂ)) 2 (volume : Measure (X d)) :=
    Flow.memLp_two (Complex.measurable_ofReal.comp (Flow.measurable_deriv _)) (by simp_rw [enorm_ofReal']; rw [hr.lintegral_deriv]; exact hr.en)
  have iA : Integrable fun x => ((G x • g x : ℝ) : ℂ) * τ.deriv v x := Lw.integrable_mul Ldv
  have iD : Integrable fun x => ((τ.deriv (fun x => G x • g x) x : ℝ) : ℂ) * v x := Ldw.integrable_mul Lv
  have iE : Integrable fun x => ((τ.deriv r x : ℝ) : ℂ) * v x := Ldr.integrable_mul Lv
  have hsm : Measurable fun x : X d => sinP κ a c x := by unfold sinP; fun_prop
  have iC : Integrable fun x => ((Q.indicator (fun x => sinP κ a c x * (r x ^ 2)⁻¹) x : ℝ) : ℂ) * (((τ.deriv r x : ℝ) : ℂ) * v x) := by
    refine iE.bdd_mul (c := (δ ^ 2)⁻¹) (Complex.measurable_ofReal.comp ((hsm.mul (hr.meas.pow_const 2).inv).indicator hQm)).aestronglyMeasurable ?_
    filter_upwards [hrδ] with x hx
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases h : x ∈ Q
    · rw [indicator_of_mem h, abs_mul, abs_inv, abs_of_nonneg (by positivity : 0 ≤ r x ^ 2)]
      have h1 : |sinP κ a c x| ≤ 1 := by
        rw [← tesT_of_mem h]; unfold tesT; rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cutP_le c x)).trans (abs_sinT_le _ _ _ _)
      have h2 : (r x ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le (hx h).le 2)
      exact (mul_le_of_le_one_left (by positivity) h1).trans h2
    · rw [indicator_of_notMem h, abs_zero]; positivity
  have iB := iD.add iC
  have e1 : ∫ x in Q, (sinP κ a c x : ℂ) * (((r x)⁻¹ : ℝ) * (τ.deriv v x - (τ.deriv r x / r x) • v x))
      = ∫ x, ((G x • g x : ℝ) : ℂ) * τ.deriv v x - ((Q.indicator (fun x => sinP κ a c x * (r x ^ 2)⁻¹) x : ℝ) : ℂ) * (((τ.deriv r x : ℝ) : ℂ) * v x) := by
    rw [← integral_indicator hQm]
    refine integral_congr_ae ?_
    filter_upwards [hrδ] with x hx
    by_cases h : x ∈ Q
    · simp only [indicator_of_mem h]
      have h0 : (r x : ℂ) ≠ 0 := by exact_mod_cast (hδ.trans (hx h)).ne'
      rw [hG, tesT_of_mem h, hg]
      simp only [Function.comp_apply, smul_eq_mul, invG_of_ge hδ (hx h).le, Complex.real_smul]
      push_cast
      field_simp
    · simp only [indicator_of_notMem h]
      rw [hG, tesT_of_notMem hℓ hκ h]; simp
  have e2 : (κ c : ℂ) * ∫ x in Q, (cosP κ a x : ℂ) * (((r x)⁻¹ : ℝ) * v x)
      = ∫ x, ((τ.deriv (fun x => G x • g x) x : ℝ) : ℂ) * v x + ((Q.indicator (fun x => sinP κ a c x * (r x ^ 2)⁻¹) x : ℝ) : ℂ) * (((τ.deriv r x : ℝ) : ℂ) * v x) := by
    rw [← integral_const_mul, ← integral_indicator hQm]
    refine integral_congr_ae ?_
    filter_upwards [hD] with x hx
    rw [hx]
    by_cases h : x ∈ Q
    · simp only [indicator_of_mem h]
      push_cast; ring
    · simp only [indicator_of_notMem h]; simp
  rw [e1, neg_mul, e2, integral_sub iA iC, integral_add iD iC, hibp]; ring

end cube

end GCOT
