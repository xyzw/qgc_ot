import GCOT.UnbGeom
import GCOT.DisjProd
import GCOT.ExcVanish

/-!
# Optimizers with an unbounded number of particles (`thm:unb_example`)
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q m : ℕ} {s : Stat}

/-! ### No pairs of particles in two regions which interact -/

/-- If the cost vanishes and if the points of `U ⊂ B` interact with the points of `V ⊂ B'`, there is never a particle in
`B` and another one in `B'`. -/
lemma no_pairs (C : Comp d q s (m + 1)) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (h0 : C.cost w = 0)
    {r : X d → ℝ} (hr : Measurable r) {B B' : Set (X d)} (hB : IsOpen B) (hB' : IsOpen B') (hBr : ∀ᵐ x, x ∈ B → r x ≠ 0)
    (hBr' : ∀ᵐ x, x ∈ B' → r x ≠ 0) (hP : ∀ i, PS C.μ i r B C.ψ) (hP' : ∀ i, PS C.μ i r B' C.ψ)
    {U V : Set (X d)} (hU : IsOpen U) (hV : IsOpen V) (hUn : U.Nonempty) (hVn : V.Nonempty) (hUB : U ⊆ B) (hVB : V ⊆ B')
    (hUV : ∀ x ∈ U, ∀ y ∈ V, w (x - y) ≠ 0) {i k : Fin (m + 1)} (hik : i ≠ k) :
    ∀ᵐ z ∂C.law, ¬ ((z i).1 ∈ B ∧ (z k).1 ∈ B') := by
  have hBm := hB.measurableSet
  have hBm' := hB'.measurableSet
  have m1 : Measurable (B.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hBm
  have m2 : Measurable (B'.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hBm'
  have z1 : ∀ x, x ∉ B → B.indicator (1 : X d → ℝ≥0∞) x = 0 := fun x hx => indicator_of_notMem hx _
  have z2 : ∀ x, x ∉ B' → B'.indicator (1 : X d → ℝ≥0∞) x = 0 := fun x hx => indicator_of_notMem hx _
  have hr2 : Measurable fun x => ‖r x‖ₑ ^ 2 := hr.eNorm.pow_const 2
  have hf := (hP i).pair_formula₂ hr C.meas (Ne.symm hik) (hP' k) hBm hBm' hw m1 z1 m2 z2
  have hp : ∀ l, Measurable fun z : Fin (m + 1) → Pt d q => (z l).1 := fun l => measurable_fst.comp (measurable_pi_apply l)
  -- the left side vanishes
  have hL : ∫⁻ z, B.indicator (1 : X d → ℝ≥0∞) (z.2 i).1 * B'.indicator (1 : X d → ℝ≥0∞) (z.2 k).1 * w ((z.2 i).1 - (z.2 k).1)
      * ‖C.ψ z‖ₑ ^ 2 ∂(C.μ.prod (confMeas d q (Fin (m + 1)))) = 0 := by
    refine le_antisymm (le_trans ?_ h0.le) zero_le
    unfold Comp.cost Comp.ex expect
    refine lintegral_mono fun z => ?_
    have h3 : ∀ (A : Set (X d)) x, A.indicator (1 : X d → ℝ≥0∞) x ≤ 1 := fun A x => indicator_le_self' (fun _ _ => zero_le) x
    have h4 : w ((z.2 i).1 - (z.2 k).1) ≤ costF w z.2 := by
      rw [costF_split hwe hik]; exact le_self_add
    calc _ ≤ 1 * 1 * costF w z.2 * ‖C.ψ z‖ₑ ^ 2 :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' (h3 _ _) (h3 _ _)) h4) le_rfl
      _ = _ := by rw [one_mul, one_mul]; rfl
  rw [hL, mul_zero, mul_zero] at hf
  -- the factor does not vanish
  have hJ : massR r (fun y => B'.indicator (1 : X d → ℝ≥0∞) y * massR r fun x => B.indicator (1 : X d → ℝ≥0∞) x * w (x - y)) ≠ 0 := by
    intro hJ
    unfold massR at hJ
    have hin : Measurable fun y => ∫⁻ x, B.indicator (1 : X d → ℝ≥0∞) x * w (x - y) * ‖r x‖ₑ ^ 2 :=
      Measurable.lintegral_prod_right' (f := fun p : X d × X d => B.indicator (1 : X d → ℝ≥0∞) p.2 * w (p.2 - p.1) * ‖r p.2‖ₑ ^ 2)
        (((m1.comp measurable_snd).mul (hw.comp (measurable_snd.sub measurable_fst))).mul (hr2.comp measurable_snd))
    have a1 := (lintegral_eq_zero_iff ((m2.mul hin).mul hr2)).1 hJ
    have hfr : ∀ {A : Set (X d)}, IsOpen A → A.Nonempty → ∃ᶠ x in ae (volume : Measure (X d)), x ∈ A := by
      intro A hA hne
      rw [Filter.Frequently]; intro h
      exact (hA.measure_pos volume hne).ne' (by simpa [ae_iff] using h)
    obtain ⟨y, hyV, hy1, hy2⟩ := ((hfr hV hVn).and_eventually (a1.and hBr')).exists
    simp only [Pi.mul_apply, Pi.zero_apply] at hy1
    rw [indicator_of_mem (hVB hyV), Pi.one_apply, one_mul] at hy1
    have hry : ‖r y‖ₑ ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using hy2 (hVB hyV))
    have a2 := (mul_eq_zero.1 hy1).resolve_right hry
    have hin2 : Measurable fun x => B.indicator (1 : X d → ℝ≥0∞) x * w (x - y) * ‖r x‖ₑ ^ 2 :=
      (m1.mul (hw.comp (measurable_id.sub measurable_const))).mul hr2
    have a3 := (lintegral_eq_zero_iff hin2).1 a2
    obtain ⟨x, hxU, hx1, hx2⟩ := ((hfr hU hUn).and_eventually (a3.and hBr)).exists
    simp only [Pi.zero_apply] at hx1
    rw [indicator_of_mem (hUB hxU), Pi.one_apply, one_mul] at hx1
    have hrx : ‖r x‖ₑ ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using hx2 (hUB hxU))
    exact hUV x hxU y hyV ((mul_eq_zero.1 hx1).resolve_right hrx)
  have hE := (mul_eq_zero.1 hf.symm).resolve_left hJ
  have hm : Measurable fun z : Fin (m + 1) → Pt d q => B.indicator (1 : X d → ℝ≥0∞) (z i).1 * B'.indicator (1 : X d → ℝ≥0∞) (z k).1 :=
    (m1.comp (hp i)).fun_mul (m2.comp (hp k))
  have hE' : ∫⁻ z, B.indicator (1 : X d → ℝ≥0∞) (z i).1 * B'.indicator (1 : X d → ℝ≥0∞) (z k).1 ∂C.law = 0 := by
    rw [C.lintegral_law hm]; exact hE
  filter_upwards [(lintegral_eq_zero_iff hm).1 hE'] with z hz ⟨h1, h2⟩
  simp only [Pi.zero_apply] at hz
  rw [indicator_of_mem h1, indicator_of_mem h2] at hz
  simp at hz

/-! ### The density -/

/-- The data of the example. -/
structure UnbData (d : ℕ) (c₀ c₁ : Fin d) where
  b : BIx → X d → ℝ
  a : ℕ → ℝ
  hc : c₀ ≠ c₁
  smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)
  nonneg : ∀ i x, 0 ≤ b i x
  supp : ∀ i x, b i x ≠ 0 ↔ x ∈ bal c₀ c₁ i
  cs : ∀ i, HasCompactSupport (b i)
  norm : ∀ i, ∫⁻ x, ‖b i x‖ₑ ^ 2 = 1
  apos : ∀ k, 0 < a k
  asum : HasSum (fun k => a k ^ 2) 1
  hR : ContDiff ℝ (⊤ : ℕ∞) fun x => ∑' k, a k * ∑ j, b ⟨k, j⟩ x

lemma exists_unbData {c₀ c₁ : Fin d} (hc : c₀ ≠ c₁) : Nonempty (UnbData d c₀ c₁) := by
  choose b h1 h2 h3 h4 h5 using fun i : BIx => exists_bump (cen c₀ c₁ i) (rad_pos i.1)
  have hf : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) fun x => ∑ j, b ⟨k, j⟩ x := fun k => ContDiff.sum fun j _ => h1 _
  have hcs : ∀ k : ℕ, HasCompactSupport fun x => ∑ j, b ⟨k, j⟩ x := fun k => by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : X d) 3) fun x hx => Finset.sum_eq_zero fun j _ => ?_
    by_contra h
    exact hx (bal_subset _ ((h3 _ x).1 h))
  obtain ⟨a, a1, a2, a3⟩ := exists_coef hf hcs
  exact ⟨⟨b, a, hc, h1, h2, h3, h4, h5, a1, a2, a3⟩⟩

namespace UnbData

variable {c₀ c₁ : Fin d} (D : UnbData d c₀ c₁)

/-- The function `√ρ`. -/
noncomputable def R (x : X d) : ℝ := ∑' k, D.a k * ∑ j, D.b ⟨k, j⟩ x

lemma b_zero {i : BIx} {x : X d} (hx : x ∉ bal c₀ c₁ i) : D.b i x = 0 := by
  by_contra h; exact hx ((D.supp i x).1 h)

lemma b_other {i i' : BIx} (hi : i' ≠ i) {x : X d} (hx : x ∈ bal c₀ c₁ i) : D.b i' x = 0 :=
  D.b_zero fun h => Set.disjoint_left.1 (bal_disjoint D.hc hi) h hx

lemma R_in {i : BIx} {x : X d} (hx : x ∈ bal c₀ c₁ i) : D.R x = D.a i.1 * D.b i x := by
  unfold R
  obtain ⟨k, j⟩ := i
  rw [tsum_eq_single k, Finset.sum_eq_single j]
  · intro j' _ hj'
    exact D.b_other (fun h => hj' (by simpa using h)) hx
  · simp
  · intro k' hk'
    rw [Finset.sum_eq_zero, mul_zero]
    intro j' _
    exact D.b_other (fun h => hk' (congrArg Sigma.fst h)) hx

lemma R_out {x : X d} (hx : ∀ i, x ∉ bal c₀ c₁ i) : D.R x = 0 := by
  unfold R
  simp [D.b_zero (hx _)]

lemma R_nonneg (x : X d) : 0 ≤ D.R x :=
  tsum_nonneg fun k => mul_nonneg (D.apos k).le (Finset.sum_nonneg fun _ _ => D.nonneg _ _)

lemma R_pos {i : BIx} {x : X d} (hx : x ∈ bal c₀ c₁ i) : 0 < D.R x := by
  rw [D.R_in hx]
  exact mul_pos (D.apos _) (lt_of_le_of_ne (D.nonneg _ _) (Ne.symm ((D.supp i x).2 hx)))

lemma R_cs : HasCompactSupport D.R :=
  HasCompactSupport.intro (isCompact_closedBall (0 : X d) 3) fun _ hx => D.R_out fun i hi => hx (bal_subset i hi)

lemma R_smooth : ContDiff ℝ (⊤ : ℕ∞) D.R := D.hR

lemma R_lip : ∃ L, LipschitzWith L D.R := D.R_smooth.lipschitzWith_of_hasCompactSupport D.R_cs (by simp)

lemma R_sq (x : X d) : ‖D.R x‖ₑ ^ 2 = ∑' k, ENNReal.ofReal (D.a k ^ 2) * ∑ j, ‖D.b ⟨k, j⟩ x‖ₑ ^ 2 := by
  by_cases hx : ∃ i, x ∈ bal c₀ c₁ i
  · obtain ⟨⟨k, j⟩, hi⟩ := hx
    rw [D.R_in hi, tsum_eq_single k, Finset.sum_eq_single j]
    · rw [eNorm_mul, mul_pow, Flow.enorm_real_sq (D.a k)]
    · intro j' _ hj'
      rw [D.b_other (fun h => hj' (by simpa using h)) hi]; simp
    · simp
    · intro k' hk'
      rw [Finset.sum_eq_zero, mul_zero]
      intro j' _
      rw [D.b_other (fun h => hk' (congrArg Sigma.fst h)) hi]; simp
  · push Not at hx
    rw [D.R_out hx]
    simp [D.b_zero (hx _)]

/-- The density. -/
noncomputable def rho : Measure (X d) := volume.withDensity fun x => ENNReal.ofReal (D.R x ^ 2)

lemma b_lip (i : BIx) : ∃ L, LipschitzWith L (D.b i) := (D.smooth i).lipschitzWith_of_hasCompactSupport (D.cs i) (by simp)

lemma b_meas (i : BIx) : Measurable (D.b i) := (D.smooth i).continuous.measurable

lemma lintegral_rho {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂D.rho = ∑' k, ENNReal.ofReal (D.a k ^ 2) * ∑ j, ∫⁻ x, φ x * ‖D.b ⟨k, j⟩ x‖ₑ ^ 2 := by
  have hRm : Measurable D.R := D.R_smooth.continuous.measurable
  have hm : ∀ i, Measurable fun x => φ x * ‖D.b i x‖ₑ ^ 2 := fun i => hφ.mul ((D.b_meas i).eNorm.pow_const 2)
  unfold rho
  rw [lintegral_withDensity_eq_lintegral_mul _ (hRm.pow_const 2).ennreal_ofReal hφ]
  have e : ∀ x, ((fun x => ENNReal.ofReal (D.R x ^ 2)) * φ) x
      = ∑' k, ENNReal.ofReal (D.a k ^ 2) * ∑ j, φ x * ‖D.b ⟨k, j⟩ x‖ₑ ^ 2 := by
    intro x
    rw [Pi.mul_apply, ← Flow.enorm_real_sq, D.R_sq, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [mul_assoc, Finset.sum_mul]
    simp only [mul_comm]
  simp only [e]
  rw [lintegral_tsum fun k => ((Finset.measurable_fun_sum _ fun j _ => hm _).const_mul _).aemeasurable]
  refine tsum_congr fun k => ?_
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun j _ => hm _), lintegral_finsetSum _ fun j _ => hm _]

lemma gradSq_b_zero {i : BIx} {x : X d} (hx : x ∉ bal c₀ c₁ i) : gradSq (D.b i) x = 0 := by
  unfold gradSq
  refine Finset.sum_eq_zero fun c _ => ?_
  have h1 : lineDeriv ℝ (D.b i) x (coord c) = 0 := by
    unfold lineDeriv
    refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => ?_)
    simp only [zero_smul, add_zero]
    rw [D.b_zero hx]; exact D.nonneg _ _
  rw [h1]; simp

lemma gradSq_R {i : BIx} {x : X d} (hx : x ∈ bal c₀ c₁ i) : gradSq D.R x = ENNReal.ofReal (D.a i.1 ^ 2) * gradSq (D.b i) x := by
  unfold gradSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : lineDeriv ℝ D.R x (coord c) = lineDeriv ℝ (D.b i) x (coord c) * D.a i.1 := by
    rw [← lineDeriv_mul_constR]
    unfold lineDeriv
    refine Filter.EventuallyEq.deriv_eq ?_
    have hcont : Continuous fun t : ℝ => x + t • (coord c : X d) := by fun_prop
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • (coord c : X d) ∈ bal c₀ c₁ i :=
      hcont.continuousAt.eventually_mem (by rw [zero_smul, add_zero]; exact Metric.isOpen_ball.mem_nhds hx)
    filter_upwards [h2] with t ht
    rw [D.R_in ht, mul_comm]
  rw [h1, eNorm_mul, mul_pow, Flow.enorm_real_sq (D.a i.1), mul_comm]

/-- The kinetic energy of `√ρ` is at least the sum of the ones of the bumps. -/
lemma weiz_R : ∑' k, ENNReal.ofReal (D.a k ^ 2) * ∑ j, weiz (D.b ⟨k, j⟩) ≤ weiz D.R := by
  obtain ⟨L, hL⟩ := D.R_lip
  rw [weiz_eq_gradSq hL D.R_cs]
  have h1 : ∀ i : BIx, ENNReal.ofReal (D.a i.1 ^ 2) * weiz (D.b i) = ∫⁻ x in bal c₀ c₁ i, gradSq D.R x := by
    intro i
    obtain ⟨L', hL'⟩ := D.b_lip i
    have hBm : MeasurableSet (bal c₀ c₁ i) := Metric.isOpen_ball.measurableSet
    rw [weiz_eq_gradSq hL' (D.cs i), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hBm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ bal c₀ c₁ i
    · rw [indicator_of_mem hx, D.gradSq_R hx]
    · rw [indicator_of_notMem hx, D.gradSq_b_zero hx, mul_zero]
  calc ∑' k, ENNReal.ofReal (D.a k ^ 2) * ∑ j, weiz (D.b ⟨k, j⟩)
      = ∑' i : BIx, ENNReal.ofReal (D.a i.1 ^ 2) * weiz (D.b i) := by
        rw [show (∑' i : BIx, ENNReal.ofReal (D.a i.1 ^ 2) * weiz (D.b i))
          = ∑' k, ∑' j : Fin (k + 1), ENNReal.ofReal (D.a k ^ 2) * weiz (D.b ⟨k, j⟩) from tsum_sigma (f := fun k (j : Fin (k + 1)) => ENNReal.ofReal (D.a k ^ 2) * weiz (D.b ⟨k, j⟩))]
        refine tsum_congr fun k => ?_
        rw [tsum_fintype, Finset.mul_sum]
    _ = ∑' i : BIx, ∫⁻ x in bal c₀ c₁ i, gradSq D.R x := tsum_congr h1
    _ = ∫⁻ x in ⋃ i, bal c₀ c₁ i, gradSq D.R x :=
        (lintegral_iUnion (fun i => Metric.isOpen_ball.measurableSet) (fun i i' hi => bal_disjoint D.hc hi) _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

lemma weiz_R_ne_top : weiz D.R ≠ ∞ := by
  obtain ⟨L, hL⟩ := D.R_lip
  exact ENNReal.sum_ne_top.2 fun c _ => (reg_of_lip hL D.R_cs c).en

lemma sqrtDens : SqrtDens D.R D.rho where
  nonneg := D.R_nonneg
  reg := fun c => by
    obtain ⟨L, hL⟩ := D.R_lip
    exact reg_of_lip hL D.R_cs c
  dens := rfl
  meas := D.R_smooth.continuous.measurable
  sq := by
    obtain ⟨L, hL⟩ := D.R_lip
    exact (reg_of_lip hL D.R_cs c₀).sq

lemma rho_fin : D.rho univ ≠ ∞ := by
  rw [← setLIntegral_one, Measure.restrict_univ, D.lintegral_rho measurable_const]
  have h := D.sqrtDens.sq
  have h2 := D.lintegral_rho (φ := fun _ => 1) measurable_const
  rw [← h2]
  unfold rho
  rw [MeasureTheory.lintegral_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simpa only [Flow.enorm_real_sq] using h

lemma asum' : ∑' k, ENNReal.ofReal (D.a k ^ 2) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) D.asum.summable, D.asum.tsum_eq, ENNReal.ofReal_one]

/-- The cost. -/
noncomputable def w (_ : UnbData d c₀ c₁) (x : X d) : ℝ≥0∞ := ENNReal.ofReal (coneW c₀ c₁ x)

lemma w_meas : Measurable D.w := (continuous_coneW c₀ c₁).measurable.ennreal_ofReal

lemma w_even (x : X d) : D.w (-x) = D.w x := by unfold w; rw [coneW_even]

/-- The trial state. -/
theorem exists_trial [NeZero q] (s : Stat) : ∃ Γ : GC d q s, Γ.tot = 1 ∧ Γ.dens = D.rho ∧ Γ.cost D.w = 0 ∧ Γ.kinetic ≤ weiz D.R := by
  choose Ψ p1 p2 p3 p4 using fun k : ℕ => exists_disjProd (d := d) (q := q) s (0 : Fin q) (k + 1) (fun j => D.b ⟨k, j⟩)
    (fun j => bal c₀ c₁ ⟨k, j⟩) (fun j => D.b_meas _) (fun j => D.norm _) (fun j => Metric.isOpen_ball.measurableSet)
    (fun j x hx => D.b_zero hx) (fun i j hij => bal_disjoint D.hc fun h => hij (by simpa using h))
  set e : ℕ → ℝ≥0 := fun k => (D.a k ^ 2).toNNReal with he
  have hee : ∀ k, (e k : ℝ≥0∞) = ENNReal.ofReal (D.a k ^ 2) := fun k => rfl
  let Γ : GC d q s := fun n => match n with
    | 0 => Comp.zero d q s 0
    | k + 1 => (Ψ k).smul (e k)
  have hsum : ∀ g : (n : ℕ) → Comp d q s n → ℝ≥0∞, g 0 (Comp.zero d q s 0) = 0 → ∑' n, g n (Γ n) = ∑' k, g (k + 1) ((Ψ k).smul (e k)) := by
    intro g h0
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    show g 0 (Comp.zero d q s 0) + _ = _
    rw [h0, zero_add]
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · refine (hsum (fun n C => C.trace) (by simp)).trans ?_
    simp only [Comp.trace_smul, p1, mul_one, hee]
    exact D.asum'
  · refine Comp.measure_ext_lintegral fun φ hφ => ?_
    rw [GC.lintegral_dens, hsum (fun n C => ∫⁻ x, φ x ∂C.dens) (by simp), D.lintegral_rho hφ]
    refine tsum_congr fun k => ?_
    rw [Comp.dens_smul, lintegral_smul_measure, p2 k φ hφ]; rfl
  · refine (hsum (fun n C => C.cost D.w) (by simp)).trans ?_
    refine tsum_eq_zero_iff.2 fun k => ?_
    rw [Comp.cost_smul, p3 k _ D.w_meas D.w_even]
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    refine Finset.sum_eq_zero fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_Ioi.1 hj).ne
    rw [lintegral_congr (g := fun _ => 0) fun x => ?_, lintegral_zero]
    by_cases hx : x ∈ bal c₀ c₁ ⟨k, i⟩
    · rw [lintegral_congr (g := fun _ => 0) fun y => ?_, lintegral_zero, zero_mul]
      by_cases hy : y ∈ bal c₀ c₁ ⟨k, j⟩
      · have : D.w (x - y) = 0 := by
          unfold w; rw [coneW_eq_zero _ _ (geo_same D.hc hij hx hy).le, ENNReal.ofReal_zero]
        rw [this, zero_mul]
      · rw [D.b_zero hy]; simp
    · rw [D.b_zero hx]; simp
  · refine le_trans (le_of_eq (hsum (fun n C => C.kinetic) (by simp))) (le_trans ?_ D.weiz_R)
    refine tsum_le_tsum fun k => ?_
    rw [Comp.kinetic_smul, hee]
    gcongr; exact p4 k

/-! ### The minimizers -/

lemma weiz_le {s : Stat} {Γ : GC d q s} (hk : Γ.kinetic ≠ ∞) (hdens : Γ.dens = D.rho) : weiz D.R = weiz Γ.sqrtD := by
  have hd : Γ.dens univ ≠ ∞ := by rw [hdens]; exact D.rho_fin
  exact weiz_congr (sqrtDens_unique D.sqrtDens (by rw [← hdens]; exact Γ.sqrtDens hk hd))

lemma measurableSet_sigma' {A : ℕ → Type} [∀ a, MeasurableSpace (A a)] {t : Set (Σ a, A a)} :
    MeasurableSet t ↔ ∀ a, MeasurableSet (Sigma.mk a ⁻¹' t) := MeasurableSpace.measurableSet_iInf

lemma ae_sigmaMeas {A : ℕ → Type} [∀ a, MeasurableSpace (A a)] (m : ∀ a, Measure (A a)) {p : (Σ a, A a) → Prop}
    (h : ∀ a, ∀ᵐ y ∂(m a), p ⟨a, y⟩) : ∀ᵐ ω ∂(sigmaMeas m), p ω := by
  unfold sigmaMeas
  rw [Measure.ae_sum_iff]
  intro a
  have he : MeasurableEmbedding (Sigma.mk a : A a → Σ a, A a) :=
    ⟨sigma_mk_injective, measurable_sigma_mk a, fun {t} ht => measurableSet_sigma'.2 fun b => by
      by_cases hb : b = a
      · subst hb; rwa [preimage_image_eq _ sigma_mk_injective]
      · convert MeasurableSet.empty
        ext y
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro z _ hz
        exact hb (congrArg Sigma.fst hz).symm⟩
  exact he.ae_map_iff.2 (h a)

end UnbData

lemma numIn_le_one_of {n : ℕ} {B : Set (X d)} {z : Fin n → Pt d q} (h : ∀ i k, i ≠ k → ¬ ((z i).1 ∈ B ∧ (z k).1 ∈ B)) :
    numIn B z ≤ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  unfold numIn at hcon
  obtain ⟨i, hi, k, hk, hik⟩ := Finset.one_lt_card.1 hcon
  exact h i k hik ⟨by simpa using hi, by simpa using hk⟩

lemma numIn_ne_zero {n : ℕ} {B : Set (X d)} {z : Fin n → Pt d q} (h : numIn B z ≠ 0) : ∃ i, (z i).1 ∈ B := by
  classical
  unfold numIn at h
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  exact ⟨i, by simpa using hi⟩

lemma numIn_pos_of {n : ℕ} {B : Set (X d)} {z : Fin n → Pt d q} {i : Fin n} (h : (z i).1 ∈ B) : numIn B z ≠ 0 := by
  classical
  unfold numIn
  exact (Finset.card_pos.2 ⟨i, by simpa using h⟩).ne'

namespace UnbData

variable {c₀ c₁ : Fin d} (D : UnbData d c₀ c₁)

lemma exists_isMinimizer [NeZero q] (s : Stat) {ħ : ℝ} (hħ : ħ ≠ 0) :
    ∃ Γ : GC d q s, Γ.IsMinimizer ħ D.w ∧ Γ.dens = D.rho ∧ Γ.energy ħ D.w ≤ ENNReal.ofReal (ħ ^ 2) * weiz D.R := by
  obtain ⟨Γ, h1, h2, h3, h4⟩ := D.exists_trial (q := q) s
  have hE : Γ.energy ħ D.w ≤ ENNReal.ofReal (ħ ^ 2) * weiz D.R := by
    unfold GC.energy
    rw [h3, add_zero]; gcongr
  have hħ2 : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hħ
  refine ⟨Γ, ⟨h1, by rw [h2]; exact D.rho_fin, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top D.weiz_R_ne_top) hE,
    fun Γ' _ hd' => hE.trans ?_⟩, h2, hE⟩
  by_cases hk : Γ'.kinetic = ∞
  · unfold GC.energy; rw [hk, ENNReal.mul_top hħ2]; simp
  · rw [D.weiz_le hk (hd'.trans h2)]
    refine le_trans ?_ (le_self_add (a := ENNReal.ofReal (ħ ^ 2) * Γ'.kinetic) (b := Γ'.cost D.w))
    gcongr
    exact Γ'.weiz_le hk (by rw [hd', h2]; exact D.rho_fin)

/-- The minimizers have no excess and no interaction. -/
lemma isMinimizer_zero [NeZero q] {s : Stat} {ħ : ℝ} (hħ : ħ ≠ 0) {Γ : GC d q s} (h : Γ.IsMinimizer ħ D.w) (hdens : Γ.dens = D.rho) :
    Γ.cost D.w = 0 ∧ ∀ᵐ x, Γ.theta x = 0 := by
  have hk := h.kinetic_ne_top hħ
  have hħ2 : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hħ
  obtain ⟨Γ₀, g1, g2, g3⟩ := D.exists_isMinimizer (q := q) s hħ
  have h1 := (h.min Γ₀ g1.tot_eq (g2.trans hdens.symm)).trans g3
  unfold GC.energy at h1
  rw [Γ.kinetic_eq_weiz_add hk h.dens_fin, ← D.weiz_le hk hdens, mul_add, add_assoc] at h1
  have hf : ENNReal.ofReal (ħ ^ 2) * weiz D.R ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top D.weiz_R_ne_top
  have h2 : ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, Γ.theta x) + Γ.cost D.w = 0 := by
    refine le_antisymm ((ENNReal.add_le_add_iff_left hf).1 ?_) zero_le
    rw [add_zero]; exact h1
  obtain ⟨h3, h4⟩ := add_eq_zero.1 h2
  refine ⟨h4, ?_⟩
  have h5 := (mul_eq_zero.1 h3).resolve_left hħ2
  exact (lintegral_eq_zero_iff Γ.measurable_theta).1 h5

/-- In the minimizers there are no two particles in the same ball, or in two balls of different groups. -/
lemma isMinimizer_pairs [NeZero q] {s : Stat} {ħ : ℝ} (hħ : ħ ≠ 0) {Γ : GC d q s} (h : Γ.IsMinimizer ħ D.w) (hdens : Γ.dens = D.rho)
    {i i' : BIx} (hi : i = i' ∨ i.1 ≠ i'.1) (n : ℕ) :
    ∀ᵐ z ∂(Γ n).law, ∀ l k, l ≠ k → ¬ ((z l).1 ∈ bal c₀ c₁ i ∧ (z k).1 ∈ bal c₀ c₁ i') := by
  cases n with
  | zero => exact Eventually.of_forall fun z l => l.elim0
  | succ m =>
    have hk := h.kinetic_ne_top hħ
    have hd := h.dens_fin
    obtain ⟨c0, cθ⟩ := D.isMinimizer_zero hħ h hdens
    have hB : ∀ i, IsOpen (bal c₀ c₁ i) := fun i => Metric.isOpen_ball
    have hBc : ∀ i, IsPreconnected (bal c₀ c₁ i) := fun i => (convex_ball _ _).isPreconnected
    have hlow : ∀ i, ∀ x ∈ bal c₀ c₁ i, ∃ r > 0, ∃ δ > 0, ∀ᵐ y, y ∈ Metric.ball x r → δ < Γ.sqrtD y := fun i =>
      GC.sqrtD_lower hd (hB i) (ρ := fun x => D.R x ^ 2) (D.R_smooth.continuous.pow 2).continuousOn
        (fun x hx => pow_pos (D.R_pos hx) 2) (by rw [hdens]; unfold rho; rw [restrict_withDensity (hB i).measurableSet])
    have hP := fun i l => Γ.prod_structure hk hd (hB i) (hBc i) (hlow i) (by filter_upwards [cθ] with x hx _ using hx) m l
    have hsq := sqrtDens_unique D.sqrtDens (by rw [← hdens]; exact Γ.sqrtDens hk hd)
    have hr0 : ∀ i, ∀ᵐ x, x ∈ bal c₀ c₁ i → Γ.sqrtD x ≠ 0 := fun i => by
      filter_upwards [hsq] with x hx hxi
      rw [← hx]; exact (D.R_pos hxi).ne'
    have hcost : (Γ (m + 1)).cost D.w = 0 := tsum_eq_zero_iff.1 c0 (m + 1)
    have hwc : Continuous (coneW c₀ c₁ : X d → ℝ) := continuous_coneW c₀ c₁
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ : ∃ x ∈ bal c₀ c₁ i, ∃ y ∈ bal c₀ c₁ i', 0 < coneW c₀ c₁ (x - y) := by
      rcases hi with rfl | hi
      · exact geo_self D.hc i
      · exact ⟨cen c₀ c₁ i, Metric.mem_ball_self (rad_pos _), cen c₀ c₁ i', Metric.mem_ball_self (rad_pos _),
          coneW_pos _ _ (geo_diff D.hc hi (Metric.mem_ball_self (rad_pos _)) (Metric.mem_ball_self (rad_pos _)))⟩
    have hO : IsOpen {p : X d × X d | p.1 ∈ bal c₀ c₁ i ∧ p.2 ∈ bal c₀ c₁ i' ∧ 0 < coneW c₀ c₁ (p.1 - p.2)} :=
      ((hB i).preimage continuous_fst).inter (((hB i').preimage continuous_snd).inter
        (isOpen_lt (f := fun _ : X d × X d => (0 : ℝ)) (g := fun p : X d × X d => coneW c₀ c₁ (p.1 - p.2)) continuous_const
          (hwc.comp (continuous_fst.sub continuous_snd))))
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.1 hO x₀ y₀ ⟨hx₀, hy₀, hxy⟩
    refine ae_all_iff.2 fun l => ae_all_iff.2 fun k => ?_
    by_cases hlk : l = k
    · exact Eventually.of_forall fun z h' => absurd hlk h'
    have := no_pairs (Γ (m + 1)) D.w_meas D.w_even hcost Γ.measurable_sqrtD (hB i) (hB i') (hr0 i) (hr0 i')
      (hP i) (hP i') hU hV ⟨x₀, hxU⟩ ⟨y₀, hyV⟩ (fun x hx => (hUV (mk_mem_prod hx hyV)).1) (fun y hy => (hUV (mk_mem_prod hxU hy)).2.1)
      (fun x hx y hy => by
        have := (hUV (mk_mem_prod hx hy)).2.2
        unfold w; simpa using this) hlk
    filter_upwards [this] with z hz _ using hz

lemma rho_ball (i : BIx) : D.rho (bal c₀ c₁ i) = ENNReal.ofReal (D.a i.1 ^ 2) := by
  have hBm : MeasurableSet (bal c₀ c₁ i) := Metric.isOpen_ball.measurableSet
  have hm : Measurable ((bal c₀ c₁ i).indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hBm
  rw [← lintegral_indicator_one hBm, D.lintegral_rho hm]
  have e : ∀ i', ∫⁻ x, (bal c₀ c₁ i).indicator (1 : X d → ℝ≥0∞) x * ‖D.b i' x‖ₑ ^ 2 = if i' = i then 1 else 0 := by
    intro i'
    split_ifs with h
    · subst h
      rw [← D.norm i']
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ bal c₀ c₁ i'
      · rw [indicator_of_mem hx, Pi.one_apply, one_mul]
      · rw [D.b_zero hx]; simp
    · rw [lintegral_congr (g := fun _ => 0) fun x => ?_, lintegral_zero]
      by_cases hx : x ∈ bal c₀ c₁ i
      · rw [D.b_other h hx]; simp
      · rw [indicator_of_notMem hx, zero_mul]
  simp only [e]
  obtain ⟨k, j⟩ := i
  rw [tsum_eq_single k, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    rw [ite_eq_right]; intro h; exact hj' (by simpa using h)
  · simp
  · intro k' hk'
    rw [Finset.sum_eq_zero, mul_zero]
    intro j' _
    rw [ite_eq_right]; intro h; exact hk' (congrArg Sigma.fst h)

lemma rho_compl : D.rho (⋃ i, bal c₀ c₁ i)ᶜ = 0 := by
  have hUm : MeasurableSet (⋃ i, bal c₀ c₁ i) := MeasurableSet.iUnion fun i => Metric.isOpen_ball.measurableSet
  unfold rho
  rw [withDensity_apply _ hUm.compl]
  rw [setLIntegral_congr_fun hUm.compl (g := fun _ => 0) fun x hx => ?_, lintegral_zero]
  have hx' : ∀ i, x ∉ bal c₀ c₁ i := by simpa using hx
  simp [D.R_out hx']

/-- The numbers of particles of the minimizers. -/
theorem isMinimizer_trace [NeZero q] {s : Stat} {ħ : ℝ} (hħ : ħ ≠ 0) {Γ : GC d q s} (h : Γ.IsMinimizer ħ D.w)
    (hdens : Γ.dens = D.rho) (k : ℕ) : (Γ (k + 1)).trace = ENNReal.ofReal (D.a k ^ 2) := by
  have hBm : ∀ i, MeasurableSet (bal c₀ c₁ i : Set (X d)) := fun i => Metric.isOpen_ball.measurableSet
  set P : Measure (Σ n : ℕ, (Fin n → Pt d q)) := sigmaMeas fun n => (Γ n).law with hPdef
  let N : (k : ℕ) → Fin (k + 1) → (Σ n : ℕ, (Fin n → Pt d q)) → ℕ := fun k j ω => numIn (bal c₀ c₁ ⟨k, j⟩) ω.2
  have hNm : ∀ k j, Measurable (N k j) := fun k j => by
    exact measurable_of_sigma fun n => measurable_numIn (hBm _)
  have hP : P univ = 1 := by
    rw [← h.tot_eq, ← MeasureTheory.lintegral_one, hPdef]
    refine (lintegral_sigmaMeas (fun n => (Γ n).law) measurable_const).trans ?_
    unfold GC.tot
    refine tsum_congr fun n => ?_
    rw [(Γ n).trace_eq_ex, ← (Γ n).lintegral_law measurable_one]; rfl
  have q1 : ∀ k j, ∀ᵐ ω ∂P, N k j ω ≤ 1 := fun k j => ae_sigmaMeas _ fun n => by
    filter_upwards [D.isMinimizer_pairs hħ h hdens (i := ⟨k, j⟩) (Or.inl rfl) n] with z hz
    exact numIn_le_one_of hz
  have q2 : ∀ k k', k ≠ k' → ∀ j j', ∀ᵐ ω ∂P, N k j ω = 0 ∨ N k' j' ω = 0 := fun k k' hkk j j' => ae_sigmaMeas _ fun n => by
    filter_upwards [D.isMinimizer_pairs hħ h hdens (i := ⟨k, j⟩) (i' := ⟨k', j'⟩) (Or.inr hkk) n] with z hz
    by_contra hcon
    push Not at hcon
    obtain ⟨l, hl⟩ := numIn_ne_zero hcon.1
    obtain ⟨l', hl'⟩ := numIn_ne_zero hcon.2
    refine hz l l' (fun hll => ?_) ⟨hl, hl'⟩
    subst hll
    exact Set.disjoint_left.1 (bal_disjoint D.hc fun hh => hkk (congrArg Sigma.fst hh)) hl hl'
  have q3 : ∀ k j, ∫⁻ ω, N k j ω ∂P = ENNReal.ofReal (D.a k ^ 2) := by
    intro k j
    rw [← D.rho_ball ⟨k, j⟩, ← hdens, ← Γ.exN_id (hBm _), hPdef]
    refine (lintegral_sigmaMeas (fun n => (Γ n).law) ((measurable_of_countable fun n : ℕ => (n : ℝ≥0∞)).comp (hNm k j))).trans ?_
    unfold GC.exN
    refine tsum_congr fun n => ?_
    exact (Γ n).lintegral_law ((measurable_of_countable fun n : ℕ => (n : ℝ≥0∞)).comp (measurable_numIn (hBm _)))
  obtain ⟨r1, r2⟩ := groups hP hNm D.asum' q1 q2 q3
  -- all the particles are in the balls
  have hall : ∀ᵐ ω ∂P, ∀ l, ∃ i, (ω.2 l).1 ∈ bal c₀ c₁ i := ae_sigmaMeas _ fun n => by
    have hUm : MeasurableSet (⋃ i, bal c₀ c₁ i : Set (X d))ᶜ := (MeasurableSet.iUnion fun i => hBm i).compl
    have h1 : Γ.exN (⋃ i, bal c₀ c₁ i)ᶜ (fun n => n) = 0 := by rw [Γ.exN_id hUm, hdens, D.rho_compl]
    have h2 := tsum_eq_zero_iff.1 h1 n
    have hm : Measurable fun z : Fin n → Pt d q => ((numIn (⋃ i, bal c₀ c₁ i)ᶜ z : ℕ) : ℝ≥0∞) :=
      (measurable_of_countable fun n : ℕ => (n : ℝ≥0∞)).comp (measurable_numIn hUm)
    rw [← (Γ n).lintegral_law hm] at h2
    filter_upwards [(lintegral_eq_zero_iff hm).1 h2] with z hz l
    by_contra hcon
    push Not at hcon
    refine numIn_pos_of (z := z) (i := l) (B := (⋃ i, bal c₀ c₁ i)ᶜ) (by simpa using hcon) ?_
    simpa using hz
  -- the number of particles
  have hnum : ∀ᵐ ω ∂P, (∀ j, N k j ω = 1) ↔ ω.1 = k + 1 := by
    filter_upwards [r1, hall] with ω ⟨k₀, hk1, hk2⟩ hω
    have hn : ω.1 = k₀ + 1 := by
      classical
      have g : ∀ l, ∃ j, (ω.2 l).1 ∈ bal c₀ c₁ ⟨k₀, j⟩ := by
        intro l
        obtain ⟨⟨k', j'⟩, hi⟩ := hω l
        by_cases hk' : k' = k₀
        · subst hk'; exact ⟨j', hi⟩
        · exact absurd (hk2 k' hk' j') (numIn_pos_of hi)
      choose f hf using g
      have h1 : ω.1 = (Finset.univ : Finset (Fin ω.1)).card := by simp
      rw [h1, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
      have h2 : ∀ j, (Finset.univ.filter fun l => f l = j).card = 1 := by
        intro j
        refine Eq.trans ?_ (hk1 j)
        show _ = numIn (bal c₀ c₁ ⟨k₀, j⟩) ω.2
        unfold numIn
        congr 1
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro rfl; exact hf l
        · intro hl
          by_contra hne
          exact Set.disjoint_left.1 (bal_disjoint D.hc fun hh => hne (by simpa using hh)) (hf l) hl
      rw [Finset.sum_congr rfl fun j _ => h2 j]; simp
    constructor
    · intro hj
      by_cases hk' : k = k₀
      · rw [hn, hk']
      · have := hk2 k hk' 0
        rw [hj 0] at this; exact absurd this one_ne_zero
    · intro hj
      have : k = k₀ := by omega
      subst this; exact hk1
  rw [← r2 k]
  have hset : MeasurableSet {ω : Σ n : ℕ, (Fin n → Pt d q) | ω.1 = k + 1} :=
    (measurable_of_sigma fun n => (measurable_const : Measurable fun _ : Fin n → Pt d q => n)) (measurableSet_singleton (k + 1))
  have e1 : P {ω | ∀ j, N k j ω = 1} = P {ω | ω.1 = k + 1} := by
    refine measure_congr ?_
    filter_upwards [hnum] with ω hω using hω
  rw [e1, ← lintegral_indicator_one hset, hPdef]
  refine ((lintegral_sigmaMeas (fun n => (Γ n).law) (measurable_one.indicator hset)).trans ?_).symm
  rw [tsum_eq_single (k + 1)]
  · rw [(Γ (k + 1)).trace_eq_ex, ← (Γ (k + 1)).lintegral_law measurable_one]
    refine lintegral_congr fun z => ?_
    rw [indicator_of_mem (by simp)]; rfl
  · intro n hn
    rw [lintegral_congr (g := fun _ => 0) fun z => indicator_of_notMem (by simpa using hn) _, lintegral_zero]

end UnbData

/-- **Optimizers with an unbounded number of particles** (`thm:unb_example`). In every dimension `d ≥ 2` there are an even,
continuous and bounded cost `w ≥ 0`, a density `ρ = R²` with `√ρ = R ∈ C_c^∞`, and numbers `t_n > 0` with `∑_{n ≥ 1} t_n = 1`, such
that for every `ħ ≠ 0`, for bosons and for fermions with any number `q ≥ 1` of spin states, there is a minimizer with density `ρ`, and
all the minimizers satisfy `tr Γ*_n = t_n` for all `n ≥ 1`. -/
theorem unb_example (hd : 2 ≤ d) :
    ∃ (w : X d → ℝ) (R : X d → ℝ) (t : ℕ → ℝ), (Continuous w ∧ (∀ x, w (-x) = w x) ∧ ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      ∧ (ContDiff ℝ (⊤ : ℕ∞) R ∧ HasCompactSupport R ∧ ∀ x, 0 ≤ R x)
      ∧ ((∀ n, 1 ≤ n → 0 < t n) ∧ HasSum (fun n => t (n + 1)) 1)
      ∧ ∀ (s : Stat) (q : ℕ) [NeZero q] (ħ : ℝ), ħ ≠ 0 →
        (∃ Γ : GC d q s, Γ.IsMinimizer ħ (fun x => ENNReal.ofReal (w x)) ∧
          Γ.dens = volume.withDensity fun x => ENNReal.ofReal (R x ^ 2)) ∧
        ∀ Γ : GC d q s, Γ.IsMinimizer ħ (fun x => ENNReal.ofReal (w x)) →
          Γ.dens = (volume.withDensity fun x => ENNReal.ofReal (R x ^ 2)) →
          (∀ n, 1 ≤ n → (Γ n).trace = ENNReal.ofReal (t n)) ∧ ∀ n, 1 ≤ n → n ∈ Γ.supp := by
  obtain ⟨c₀, c₁, hc⟩ : ∃ c₀ c₁ : Fin d, c₀ ≠ c₁ := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  obtain ⟨D⟩ := exists_unbData hc
  refine ⟨coneW c₀ c₁, D.R, fun n => D.a (n - 1) ^ 2, ⟨continuous_coneW _ _, coneW_even _ _, fun x => ⟨coneW_nonneg _ _ x, coneW_le_one _ _ x⟩⟩,
    ⟨D.R_smooth, D.R_cs, D.R_nonneg⟩, ⟨fun n _ => pow_pos (D.apos _) 2, by simpa using D.asum⟩, fun s q _ ħ hħ => ⟨?_, fun Γ h hdens => ?_⟩⟩
  · obtain ⟨Γ, h1, h2, -⟩ := D.exists_isMinimizer (q := q) s hħ
    exact ⟨Γ, h1, h2⟩
  · have key : ∀ n, 1 ≤ n → (Γ n).trace = ENNReal.ofReal (D.a (n - 1) ^ 2) := by
      intro n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact D.isMinimizer_trace hħ h hdens k
    refine ⟨key, fun n hn => ?_⟩
    show (Γ n).trace ≠ 0
    rw [key n hn]
    simpa using (D.apos (n - 1)).ne'

end GCOT
