import GCOT.CanSuppress
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Support

/-! The canonical part of `rmk:classical_diagonal` for weak limits of position measures. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GCOT

variable {d q N : ℕ} {s : Stat} {r R p : ℝ} {w : X d → ℝ≥0∞}

/-- The position law equipped with the topology of weak convergence of finite measures. -/
noncomputable def Comp.fplaw (C : Comp d q s N) : FiniteMeasure (Fin N → X d) :=
  ⟨C.plaw, inferInstance⟩

namespace CanClassical

lemma lsc_selfP (hw : LowerSemicontinuous w) (i : Fin N) :
    LowerSemicontinuous (selfP w i) := by
  unfold selfP
  refine lowerSemicontinuous_sum (f := fun j (x : Fin N → X d) => w (x i - x j)) fun j _ => ?_
  exact hw.comp (g := fun x : Fin N → X d => x i - x j) (by fun_prop)

/-- A cutoff nonzero precisely where the interaction of the marked particle exceeds `b`. -/
lemma test (hw : LowerSemicontinuous w) (i : Fin N) (b : ℝ≥0∞) :
    ∃ G : (Fin N → X d) → ℝ, LipschitzWith 1 G ∧ (∀ x, |G x| ≤ 1) ∧
      (∀ π : Equiv.Perm (Fin N), π i = i → ∀ x, G (x ∘ π) = G x) ∧
      (∀ x, G x = 0 ↔ selfP w i x ≤ b) := by
  let S := selfP w i ⁻¹' Set.Iic b
  have hclosed : IsClosed S := (lsc_selfP hw i).isClosed_preimage b
  by_cases hS : S.Nonempty
  · refine ⟨fun x => min (Metric.infDist x S) 1, (Metric.lipschitz_infDist_pt S).min_const _,
      fun x => ?_, fun π hπ x => ?_, fun x => ?_⟩
    · rw [abs_of_nonneg (le_min Metric.infDist_nonneg zero_le_one)]
      exact min_le_right _ _
    · let Φ : (Fin N → X d) → (Fin N → X d) := fun y => y ∘ π
      have hΦ : Isometry Φ := by
        intro y z
        simp only [Φ, edist_pi_def, Finset.sup_univ_eq_iSup, Function.comp_apply]
        exact π.iSup_comp (g := fun j => edist (y j) (z j))
      have he : Φ '' S = S := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          change selfP w i (z ∘ π) ≤ b
          rw [selfP_perm, hπ]
          exact hz
        · intro hy
          refine ⟨y ∘ π.symm, ?_, by ext1 j; simp [Φ]⟩
          change selfP w i (y ∘ π.symm) ≤ b
          rw [selfP_perm, π.symm_apply_eq.mpr hπ.symm]
          exact hy
      have hdist := Metric.infDist_image (t := S) (x := x) hΦ
      rw [he] at hdist
      exact congrArg (fun a => min a 1) hdist
    · change min (Metric.infDist x S) 1 = 0 ↔ x ∈ S
      constructor
      · intro hx
        by_contra hn
        exact (lt_min ((hclosed.notMem_iff_infDist_pos hS).1 hn) zero_lt_one).ne' hx
      · intro hx
        rw [Metric.infDist_zero_of_mem hx, min_eq_left zero_le_one]
  · refine ⟨fun _ => 1, (LipschitzWith.const _).weaken zero_le_one, by simp, fun _ _ _ => rfl,
      fun x => ⟨fun h => by norm_num at h, fun hx => (hS ⟨x, hx⟩).elim⟩⟩

lemma grad_le {G : (Fin N → X d) → ℝ} (hG : LipschitzWith 1 G) (x : Fin N → X d) :
    gradSqP G x ≤ (N : ℝ≥0∞) * d := by
  calc gradSqP G x ≤ ∑ _i : Fin N, ∑ _c : Fin d, (1 : ℝ≥0∞) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => pow_le_pow_left₀
          bot_le ?_ 2
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        exact (norm_lineDeriv_le_of_lipschitz ℝ hG).trans (by simpa using norm_dirP i c)
    _ = _ := by simp

variable {G : (Fin N → X d) → ℝ} {μ : FiniteMeasure (Fin N → X d)}
  {C : ℕ → Comp d q s N} {ħ : ℕ → ℝ}

noncomputable def moment (G : (Fin N → X d) → ℝ) (ν : FiniteMeasure (Fin N → X d)) :=
  ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂(ν : Measure (Fin N → X d))

lemma sq_le_one_of_abs {a : ℝ} (ha : |a| ≤ 1) : a ^ 2 ≤ 1 := by
  simpa using (pow_le_one₀ (n := 2) (abs_nonneg _) ha)

lemma moment_ne_top (h1 : ∀ x, |G x| ≤ 1) : moment G μ ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _x, (1 : ℝ≥0∞) ∂(μ : Measure (Fin N → X d)))
    (by simp) (lintegral_mono fun x => ?_)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (sq_le_one_of_abs (h1 x))

lemma weak_moment (hμ : Tendsto (fun n => (C n).fplaw) atTop (𝓝 μ))
    (hG : LipschitzWith 1 G) (h1 : ∀ x, |G x| ≤ 1) :
    Tendsto (fun n => moment G (C n).fplaw) atTop (𝓝 (moment G μ)) := by
  let F : C((Fin N → X d), ℝ≥0) :=
    ⟨fun x => (G x ^ 2).toNNReal, continuous_real_toNNReal.comp (hG.continuous.pow 2)⟩
  have hF : ∀ x y, dist (F x) (F y) ≤ 1 := by
    intro x y
    rw [NNReal.dist_eq]
    change |(↑(G x ^ 2).toNNReal : ℝ) - ↑(G y ^ 2).toNNReal| ≤ 1
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _)]
    exact abs_sub_le_iff.2 ⟨(sub_le_self _ (sq_nonneg _)).trans
      (sq_le_one_of_abs (h1 x)), (sub_le_self _ (sq_nonneg _)).trans
      (sq_le_one_of_abs (h1 y))⟩
  exact FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 hμ
    (BoundedContinuousFunction.mkOfBound F 1 hF)

/-- On the set where the cutoff is nonzero, replace the interaction by its lower bound. -/
lemma bound_moment (hw : LowerSemicontinuous w) (hwe : ∀ x, w (-x) = w x)
    {C : Comp d q s N} {ħ : ℝ} (h : C.IsCanonical ħ w) (hs : CanScale C r R p)
    (i : Fin N) (b : ℝ≥0∞) (hG : LipschitzWith 1 G) (h1 : ∀ x, |G x| ≤ 1)
    (hz : ∀ x, G x = 0 ↔ selfP w i x ≤ b) :
    moment G C.fplaw * b ≤ moment G C.fplaw * canB N s ħ w r R p +
      ENNReal.ofReal (ħ ^ 2) * ((N : ℝ≥0∞) * d) := by
  have hbl : BL G := ⟨⟨1, hG⟩, 1, h1⟩
  have hm := ((hG.continuous.measurable.pow_const 2).ennreal_ofReal)
  have key := canonical_diagonal hw.measurable hwe h hs i hbl
  unfold moment
  change (∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂C.plaw) * _ ≤
    (∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂C.plaw) * _ + _
  rw [← lintegral_mul_const b hm]
  refine le_trans (lintegral_mono fun x => ?_) (key.trans ?_)
  · by_cases hx : selfP w i x ≤ b
    · simp [(hz x).2 hx]
    · exact mul_le_mul_right (le_of_not_ge hx) _
  · rw [lintegral_add_left (hm.mul_const _), lintegral_mul_const _ hm]
    refine add_le_add le_rfl ((lintegral_mono fun x => mul_le_mul_right (grad_le hG x) _).trans ?_)
    rw [lintegral_const, C.plaw_univ, h.trace_eq, mul_one]

lemma canB_limit (hħ : Tendsto ħ atTop (𝓝 0)) (N : ℕ) (s : Stat) (w : X d → ℝ≥0∞)
    (r R p : ℝ) :
    Tendsto (fun n => canB N s (ħ n) w r R p) atTop
      (𝓝 (2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r)) := by
  have hsq : Tendsto (fun n => ħ n ^ 2) atTop (𝓝 0) := by simpa using hħ.pow 2
  have h₁ := ENNReal.Tendsto.const_mul (a := 2 * s.bC d)
    (ENNReal.tendsto_ofReal (hsq.div_const (r ^ 2)))
    (Or.inr (ENNReal.mul_ne_top (by norm_num) s.bC_ne_top))
  have h₂ := ENNReal.Tendsto.mul_const
    (b := ENNReal.ofReal (4 * p / ((1 - 2 * p) * (R - r) ^ 2)))
    (ENNReal.tendsto_ofReal hsq) (Or.inr ENNReal.ofReal_ne_top)
  have h₀ : Tendsto (fun _ : ℕ => 2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r) atTop
      (𝓝 (2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r)) := tendsto_const_nhds
  simpa [canB] using (h₀.add h₁).add h₂

end CanClassical

open CanClassical

variable {μ : FiniteMeasure (Fin N → X d)} {C : ℕ → Comp d q s N} {ħ : ℕ → ℝ}

/-- The classical support inequality for sequences satisfying a uniform concentration
bound at a fixed radius `R > r`. The densities may vary with the sequence. -/
theorem canonical_classical_of_scale (hw : LowerSemicontinuous w) (hwe : ∀ x, w (-x) = w x)
    (hħ : Tendsto ħ atTop (𝓝 0)) (h : ∀ n, (C n).IsCanonical (ħ n) w)
    (hs : ∀ n, CanScale (C n) r R p) (hM : supW w r ≠ ∞)
    (hμ : Tendsto (fun n => (C n).fplaw) atTop (𝓝 μ))
    {x : Fin N → X d} (hx : x ∈ (μ : Measure (Fin N → X d)).support) (i : Fin N) :
    selfP w i x ≤ 2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r := by
  by_contra! hx'
  obtain ⟨b, hb, hbx⟩ := exists_between hx'
  obtain ⟨G, hG, h1, -, hz⟩ := test hw i b
  have hpos : moment G μ ≠ 0 := by
    intro h0
    have ha := (lintegral_eq_zero_iff ((hG.continuous.measurable.pow_const 2).ennreal_ofReal)).1 h0
    have hfull : selfP w i ⁻¹' Set.Iic b ∈ ae (μ : Measure (Fin N → X d)) := by
      filter_upwards [ha] with y hy
      apply (hz y).1
      exact sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hy) (sq_nonneg _))
    exact hbx.not_ge (Measure.support_subset_of_isClosed
      ((lsc_selfP hw i).isClosed_preimage b) hfull hx)
  have hfin : moment G μ ≠ ∞ := moment_ne_top h1
  have hB : 2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)) hM
  have hmom := weak_moment hμ hG h1
  have hleft := ENNReal.Tendsto.mul_const (b := b) hmom (Or.inl hpos)
  have hright := ENNReal.Tendsto.mul hmom (Or.inr hB) (canB_limit hħ N s w r R p) (Or.inr hfin)
  have hsq : Tendsto (fun n => ħ n ^ 2) atTop (𝓝 0) := by simpa using hħ.pow 2
  have hgrad := ENNReal.Tendsto.mul_const (b := (N : ℝ≥0∞) * d) (ENNReal.tendsto_ofReal hsq)
    (Or.inr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)))
  have hlim := le_of_tendsto_of_tendsto' hleft (hright.add hgrad) fun n =>
    bound_moment hw hwe (h n) (hs n) i b hG h1 hz
  rw [ENNReal.ofReal_zero, zero_mul, add_zero] at hlim
  exact hb.not_ge ((ENNReal.mul_le_mul_iff_right hpos hfin).1 hlim)

namespace CanClassical

/-- A small increase of the radius costs uniformly little mass in every ball. -/
lemma widen_radius {ρ : Measure (X d)} [IsFiniteMeasure ρ] (hac : ρ ≪ volume)
    (hr : 0 < r) {b : ℝ≥0∞} (hb : (⨆ z, ρ (Metric.ball z r)) < b) :
    ∃ R > r, ∀ z, ρ (Metric.ball z R) ≤ b := by
  rcases subsingleton_or_nontrivial (X d) with h | h
  · refine ⟨r + 1, by linarith, fun z => ?_⟩
    refine (measure_mono (t := Metric.ball z r) ?_).trans ((le_iSup _ z).trans hb.le)
    intro x _
    rw [Metric.mem_ball, Subsingleton.elim x z, dist_self]
    exact hr
  have hfin : ∫⁻ x, ρ.rnDeriv volume x ≠ ∞ := (Measure.lintegral_rnDeriv_lt_top ρ volume).ne
  obtain ⟨δ, hδ, hsmall⟩ :=
    exists_pos_setLIntegral_lt_of_measure_lt hfin (tsub_pos_iff_lt.2 hb).ne'
  have hlim : Tendsto (fun R : ℝ => volume (Metric.ball (0 : X d) R)) (𝓝[>] r)
      (𝓝 (volume (Metric.ball (0 : X d) r))) := by
    have hid : Tendsto (fun R : ℝ => R) (𝓝[>] r) (𝓝 r) := nhdsWithin_le_nhds
    rw [Measure.addHaar_ball volume (0 : X d) hr.le]
    refine (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (hid.pow _))
      (Or.inr measure_ball_lt_top.ne)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R hR
    exact (Measure.addHaar_ball volume (0 : X d) (hr.trans hR).le).symm
  have hev := hlim.eventually (gt_mem_nhds (ENNReal.lt_add_right measure_ball_lt_top.ne hδ.ne'))
  obtain ⟨R, hR, hrR⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨R, hrR, fun z => ?_⟩
  have hsub : Metric.ball z r ⊆ Metric.ball z R := Metric.ball_subset_ball (le_of_lt hrR)
  have hdecomp (ν : Measure (X d)) :
      ν (Metric.ball z r) + ν (Metric.ball z R \ Metric.ball z r) = ν (Metric.ball z R) := by
    rw [add_comm, ← measure_union Set.disjoint_sdiff_right.symm measurableSet_ball,
      Set.sdiff_union_of_subset hsub]
  have hvol : volume (Metric.ball z R \ Metric.ball z r) < δ := by
    refine (ENNReal.add_lt_add_iff_left (a := volume (Metric.ball z r))
      measure_ball_lt_top.ne).1 ?_
    rw [hdecomp, Measure.addHaar_ball_center volume z R, Measure.addHaar_ball_center volume z r]
    exact hR
  have hann := (hsmall _ hvol).le
  rw [← withDensity_apply _ (measurableSet_ball.diff measurableSet_ball),
    Measure.withDensity_rnDeriv_eq _ _ hac] at hann
  rw [← hdecomp ρ]
  refine (add_le_add (le_iSup (fun x => ρ (Metric.ball x r)) z) hann).trans ?_
  rw [add_tsub_cancel_of_le hb.le]

/-- A strict concentration bound at `r` yields a common canonical scale at some `R > r`. -/
lemma exists_scale {ρ : Measure (X d)} (hN : 2 ≤ N) (hr : 0 < r)
    (hρ : 2 * ((N - 1 : ℕ) : ℝ≥0∞) * (⨆ z, ρ (Metric.ball z r)) < (N : ℝ≥0∞))
    (ht : ∀ n, (C n).trace = 1) (hd : ∀ n, (C n).dens = ρ) :
    ∃ R p, ∀ n, CanScale (C n) r R p := by
  have hac : ρ ≪ volume := by rw [← hd 0]; exact (C 0).dens_ac
  have : IsFiniteMeasure ρ := ⟨by
    rw [← hd 0, Comp.dens_univ, ht 0, mul_one]; exact ENNReal.natCast_lt_top _⟩
  have h₁ : ((N - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
  have h₂ (c : ℝ≥0∞) := ENNReal.lt_div_iff_mul_lt (c := c) (b := 2 * ((N - 1 : ℕ) : ℝ≥0∞))
    (Or.inl (mul_ne_zero (by norm_num) h₁))
    (Or.inl (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)))
    (a := (N : ℝ≥0∞))
  rw [mul_comm] at hρ
  obtain ⟨m, hm, hm'⟩ := exists_between ((h₂ _).mpr hρ)
  obtain ⟨R, hrR, hR⟩ := widen_radius hac hr hm
  refine ⟨R, (((N - 1 : ℕ) : ℝ≥0∞) * (⨆ z, ρ (Metric.ball z R)) / N).toReal, fun n => ?_⟩
  rw [← hd n]
  refine CanScale.of_concentration hN (ht n) hr hrR ?_
  rw [hd n, mul_comm]
  exact (h₂ _).mp ((iSup_le hR).trans_lt hm')

end CanClassical
variable {ρ : Measure (X d)}

/-- The canonical part of `rmk:classical_diagonal`. Each marked interaction on the
support of the weak limit is bounded by `2 (N - 1) M(r)` at every admissible radius. -/
theorem canonical_classical (hw : LowerSemicontinuous w) (hwe : ∀ x, w (-x) = w x)
    (hN : 2 ≤ N) (hr : 0 < r)
    (hρ : 2 * ((N - 1 : ℕ) : ℝ≥0∞) * (⨆ z, ρ (Metric.ball z r)) < (N : ℝ≥0∞))
    (hM : supW w r ≠ ∞) (hħ : Tendsto ħ atTop (𝓝 0))
    (h : ∀ n, (C n).IsCanonical (ħ n) w) (hd : ∀ n, (C n).dens = ρ)
    (hμ : Tendsto (fun n => (C n).fplaw) atTop (𝓝 μ))
    {x : Fin N → X d} (hx : x ∈ (μ : Measure (Fin N → X d)).support) (i : Fin N) :
    selfP w i x ≤ 2 * ((N - 1 : ℕ) : ℝ≥0∞) * supW w r := by
  obtain ⟨R, p, hs⟩ := exists_scale hN hr hρ (fun n => (h n).trace_eq) hd
  exact canonical_classical_of_scale hw hwe hħ h hs hM hμ hx i

/-- The Coulomb exclusion distance in the support of a canonical weak limit. -/
theorem canonical_classical_coulomb (hN : 2 ≤ N) (hr : 0 < r)
    (hρ : 2 * ((N - 1 : ℕ) : ℝ≥0∞) * (⨆ z, ρ (Metric.ball z r)) < (N : ℝ≥0∞))
    (hħ : Tendsto ħ atTop (𝓝 0)) (h : ∀ n, (C n).IsCanonical (ħ n) coul)
    (hd : ∀ n, (C n).dens = ρ) (hμ : Tendsto (fun n => (C n).fplaw) atTop (𝓝 μ))
    {x : Fin N → X d} (hx : x ∈ (μ : Measure (Fin N → X d)).support)
    {i j : Fin N} (hij : i ≠ j) :
    r / (2 * ((N - 1 : ℕ) : ℝ)) ≤ ‖x i - x j‖ := by
  have hn : 0 < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  have hcont : Continuous (coul (d := d)) := continuous_eNorm.inv
  have key := canonical_classical hcont.lowerSemicontinuous coul_neg hN hr hρ
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (supW_coul_le hr)) hħ h hd hμ hx i
  have hbound : ‖x i - x j‖ₑ⁻¹ ≤ ENNReal.ofReal (2 * ((N - 1 : ℕ) : ℝ) * (1 / r)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, show ENNReal.ofReal 2 = 2 by norm_num]
    refine le_trans (b := selfP coul i x) ?_ (key.trans (mul_le_mul_right (supW_coul_le hr) _))
    exact Finset.single_le_sum (f := fun k => coul (x i - x k)) (fun _ _ => bot_le)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  have hdist := ENNReal.inv_le_inv.2 hbound
  rw [inv_inv, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ← mul_div_assoc, mul_one, inv_div] at hdist
  exact hdist

end GCOT
