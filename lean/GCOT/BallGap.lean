import GCOT.CubeGap
import GCOT.LocConst
import GCOT.LinearCoulomb

/-!
# Positivity of the weighted gap on balls

We propagate a local Poincaré estimate on an interior cube to the ball by
dyadic coordinate translations. The translations stay inside the ball, so no
boundary regularity of a test function is needed.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT
noncomputable section
namespace BallGap

variable {d : ℕ}

def corner (z : X d) (h : ℝ) : X d := WithLp.toLp 2 fun c => z c - h

lemma propagate (z : X d) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (f : X d → ℂ) (E : ℝ≥0∞), Measurable f →
      (∫⁻ x in cube (corner z (step k)) (2 * step k), ‖f x‖ₑ ^ 2) ≤ E →
      (∀ (i : Fin d) (A : Set (X d)), MeasurableSet A → A ⊆ Metric.ball z R →
        (∀ x ∈ A, x + step k • coord i ∈ Metric.ball z R) →
        (∫⁻ x in A, ‖f (x + step k • coord i) - f x‖ₑ ^ 2) ≤ E) →
      (∫⁻ x in Metric.ball z R, ‖f x‖ₑ ^ 2) ≤ K * E := by
  let h := step k
  have hp : 0 < h := step_pos _
  let B := Metric.ball z R
  let Q := cube (corner z h) (2*h)
  let D (n : ℕ) := B ∩ {x | ‖x - z‖ ^ 2 < n * h ^ 2}
  have hB : MeasurableSet B := measurableSet_ball
  have hD : ∀ n, MeasurableSet (D n) := fun n =>
    hB.inter (measurableSet_lt (by fun_prop) measurable_const)
  obtain ⟨n,hn⟩ := exists_nat_gt (R^2 / h^2)
  have hsub : B ⊆ D n := by
    intro x hx
    refine ⟨hx, lt_trans ?_ ((div_lt_iff₀ (by positivity)).mp hn)⟩
    change x ∈ Metric.ball z R at hx
    rw [mem_ball_iff_norm] at hx
    exact pow_lt_pow_left₀ hx (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  suffices ∀ m : ℕ, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (f : X d → ℂ) (E : ℝ≥0∞), Measurable f →
      (∫⁻ x in Q, ‖f x‖ₑ ^ 2) ≤ E →
      (∀ (i : Fin d) (A : Set (X d)), MeasurableSet A → A ⊆ B →
        (∀ x ∈ A, x + h • coord i ∈ B) →
        (∫⁻ x in A, ‖f (x + h • coord i) - f x‖ₑ ^ 2) ≤ E) →
      (∫⁻ x in D m, ‖f x‖ₑ ^ 2) ≤ K * E by
    obtain ⟨K,hK,H⟩ := this n
    exact ⟨K,hK,fun f E hf hq hd => (lintegral_mono_set hsub).trans (H f E hf hq hd)⟩
  intro m
  induction m with
  | zero =>
    refine ⟨0, by simp, fun f E hf _ _ => ?_⟩
    have he : D 0 = ∅ := eq_empty_of_forall_notMem fun x hx =>
      not_lt_of_ge (sq_nonneg _) (by simpa using hx.2)
    simp [he]
  | succ m ih =>
    obtain ⟨K,hK,H⟩ := ih
    let τ (i : Fin d) := trFlow d (coord i)
    let A (i : Fin d) := B ∩ (τ i).act h ⁻¹' D m
    let P (i : Fin d) := B ∩ (τ i).act (-h) ⁻¹' D m
    have hc : D (m+1) ⊆ Q ∪ ⋃ i, A i ∪ P i := by
      intro x hx
      by_cases hxQ : x ∈ Q
      · exact Or.inl hxQ
      change ¬ ∀ i, x i ∈ Ioo (z i - h) (z i - h + 2*h) at hxQ
      push Not at hxQ
      obtain ⟨i, hi⟩ := hxQ
      refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
      have hs (a : ℝ) (ha : 2*a*(x i-z i) ≤ -2*h^2) (ha' : a^2=h^2) :
          x + a • coord i ∈ D m := by
        have hx' : ‖x-z‖ ^ 2 < ((m+1 : ℕ) : ℝ) * h^2 := hx.2
        rw [Nat.cast_succ] at hx'
        have hb := hx.1
        rw [show B = Metric.ball z R from rfl, mem_ball_iff_norm] at hb
        have e : ‖x + a • coord i - z‖^2 ≤ ‖x-z‖^2 - h^2 := by
          rw [show x + a • coord i - z = x - z + a • coord i by abel, norm_sq_add_coord, ha']
          change ‖x-z‖^2 + h^2 + 2*a*(x i-z i) ≤ _
          linarith
        exact ⟨mem_ball_iff_norm.mpr (by nlinarith [norm_nonneg (x-z)]), by change ‖x + a • coord i - z‖^2 < (m : ℝ)*h^2; linarith⟩
      by_cases ht : x i ≤ z i - h
      · exact Or.inl ⟨hx.1,hs h (by nlinarith) rfl⟩
      · have : z i - h + 2*h ≤ x i := le_of_not_gt fun h1 => hi ⟨lt_of_not_ge ht,h1⟩
        exact Or.inr ⟨hx.1,hs (-h) (by nlinarith) (neg_sq _)⟩
    refine ⟨1 + d * (2 * (1 + K) + 2 * (1 + K)), by finiteness, ?_⟩
    intro f E hf hq hd
    have hm := H f E hf hq hd
    let g := fun x => ‖f x‖ₑ ^ 2
    have hg : Measurable g := hf.eNorm.pow_const 2
    have hstep (i : Fin d) (S : Set (X d)) (hs : MeasurableSet S) (hsb : S ⊆ B)
        (ht : ∀ x ∈ S, (τ i).act h x ∈ B) :
        let T := (τ i).act (-h) ⁻¹' S
        (∫⁻ x in S, g x) ≤ 2 * (E + ∫⁻ x in T, g x) ∧
        (∫⁻ x in T, g x) ≤ 2 * (E + ∫⁻ x in S, g x) := by
      dsimp only
      rw [← Flow.setLIntegral_act h hs hg]
      have hd' := hd i S hs hsb ht
      let l := fun x => ‖f ((τ i).act h x) - f x‖ₑ ^ 2
      have hl : Measurable l := ((hf.comp ((τ i).mp h).measurable).sub hf).eNorm.pow_const 2
      have cmp (p q : X d → ℝ≥0∞) (hp : ∀ x, p x ≤ 2*(l x + q x)) :
          (∫⁻ x in S, p x) ≤ 2 * (E + ∫⁻ x in S, q x) := by
        refine (lintegral_mono hp).trans ?_
        rw [lintegral_const_mul' _ _ (by simp),lintegral_add_left hl]
        exact mul_le_mul_right (add_le_add_left hd' _) _
      constructor
      · apply cmp
        intro x
        have e := Flow.enorm_add_sq_le (-(f ((τ i).act h x) - f x)) (f ((τ i).act h x))
        rw [eNorm_neg,neg_sub,sub_add_cancel] at e
        exact e
      · apply cmp
        intro x
        simpa [l,g] using Flow.enorm_add_sq_le (f ((τ i).act h x) - f x) (f x)
    have hi (i : Fin d) : (∫⁻ x in A i ∪ P i, g x) ≤ (2 * (1+K) + 2 * (1+K)) * E := by
      refine (lintegral_union_le _ _ _).trans ?_
      rw [add_mul, mul_assoc, add_mul, one_mul]
      have ha : MeasurableSet (A i) := hB.inter (((τ i).mp h).measurable (hD m))
      have h1 := (hstep i (A i) ha inter_subset_left (fun x hx => hx.2.1)).1
      have h2 : (τ i).act (-h) ⁻¹' A i ⊆ D m := fun x hx => by
        have hd : (τ i).act h ((τ i).act (-h) x) ∈ D m := hx.2
        rwa [Flow.act_act_neg] at hd
      let S := D m ∩ (τ i).act h ⁻¹' B
      have hs : MeasurableSet S := (hD m).inter (((τ i).mp h).measurable hB)
      have h3 := (hstep i S hs (fun x hx => hx.1.1) (fun x hx => hx.2)).2
      have h4 : P i ⊆ (τ i).act (-h) ⁻¹' S := fun x hx =>
        ⟨hx.2, by change (τ i).act h ((τ i).act (-h) x) ∈ B; rw [Flow.act_act_neg]; exact hx.1⟩
      exact add_le_add (h1.trans (by gcongr; exact (lintegral_mono_set h2).trans hm))
        ((lintegral_mono_set h4).trans (h3.trans (by gcongr; exact (lintegral_mono_set inter_subset_left).trans hm)))
    refine (lintegral_mono_set hc).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [add_mul,one_mul,mul_assoc]
    refine add_le_add hq ((lintegral_iUnion_le _ _).trans ?_)
    rw [tsum_fintype]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

/-- A Lipschitz regularization of the quotient, homogeneous when `a ≥ δ`. -/
def F (δ ε a : ℝ) (v : ℂ) : ℂ := (max a δ + ε * ‖v‖)⁻¹ • v

variable {δ ε : ℝ}

lemma estimate (hδ : 0 < δ) (hε : 0 < ε) (a b : ℝ) (v w : ℂ) :
    ‖F δ ε a v - F δ ε b w‖ ≤ 2 / δ * ‖v-w‖ + ε⁻¹ / δ * ‖a-b‖ := by
  let p := max a δ + ε * ‖v‖
  let q := max b δ + ε * ‖w‖
  have ha : δ ≤ p := (le_max_right a δ).trans (le_add_of_nonneg_right (by positivity))
  have hb : δ ≤ q := (le_max_right b δ).trans (le_add_of_nonneg_right (by positivity))
  have hp := hδ.trans_le ha
  have hq := hδ.trans_le hb
  have hw : ‖F δ ε b w‖ ≤ ε⁻¹ := by
    change ‖q⁻¹ • w‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, div_le_iff₀ hq,
      ← div_eq_inv_mul, le_div_iff₀' hε]
    exact le_add_of_nonneg_left (hδ.le.trans (le_max_right _ _))
  have hs : |q-p| ≤ ‖a-b‖ + ε * ‖v-w‖ := by
    unfold p q
    rw [add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_eq_abs,abs_sub_comm a b]
      exact abs_max_sub_max_le_abs _ _ _
    · rw [abs_mul,abs_of_pos hε,norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le w v) hε.le
  have e : p • (F δ ε a v - F δ ε b w) = v - w + (q-p) • F δ ε b w := by
    change p • (p⁻¹ • v - q⁻¹ • w) = v - w + (q-p) • q⁻¹ • w
    rw [smul_sub,smul_inv_smul₀ hp.ne',sub_smul,smul_inv_smul₀ hq.ne']
    abel
  have h := norm_add_le (v-w) ((q-p) • F δ ε b w)
  rw [← e,norm_smul,Real.norm_of_nonneg hp.le,norm_smul,Real.norm_eq_abs] at h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div, ← add_div,le_div_iff₀' hδ]
  calc _ ≤ p * ‖F δ ε a v - F δ ε b w‖ := by gcongr
    _ ≤ ‖v-w‖ + (‖a-b‖ + ε * ‖v-w‖) * ε⁻¹ := h.trans (by gcongr)
    _ = _ := by field_simp; ring

lemma homogeneous (hδ : 0 < δ) (hε : 0 < ε) {a b : ℝ} (ha : δ < a) (hb : δ < b)
    (v w : ℂ) : ‖F δ ε a v - F δ ε b w‖ ≤ 2 / δ * ‖v-w - ((a-b)/b) • w‖ := by
  have ha' := hδ.trans ha
  have hb' := hδ.trans hb
  have e : F δ ε a ((a/b) • w) = F δ ε b w := by
    unfold F
    rw [max_eq_left ha.le,max_eq_left hb.le,norm_smul,Real.norm_of_nonneg (by positivity),
      smul_smul,show a + ε * (a / b * ‖w‖) = a / b * (b + ε * ‖w‖) by field_simp,
      mul_inv, mul_right_comm,inv_mul_cancel₀ (by positivity),one_mul]
  have h := estimate hδ hε a a v ((a/b) • w)
  rw [e,sub_self,norm_zero,mul_zero,add_zero] at h
  rw [sub_div,div_self hb'.ne',sub_smul,one_smul,sub_sub_eq_add_sub,sub_add_cancel]
  exact h

section regularity
variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν}
variable {r : Z → ℝ} {v : Z → ℂ}

lemma reg (hδ : 0 < δ) (hε : 0 < ε) (hr : τ.Reg r) (hv : τ.Reg v) :
    τ.Reg fun x => F δ ε (r x) (v x) := by
  let A := ENNReal.ofReal ((2 / δ)^2 * 2)
  let C := ENNReal.ofReal ((ε⁻¹ / δ)^2 * 2)
  have H (a b : ℝ) (u w : ℂ) :
      ‖F δ ε a u - F δ ε b w‖ₑ^2 ≤ A * ‖u-w‖ₑ^2 + C * ‖a-b‖ₑ^2 := by
    unfold A C
    rw [Flow.enorm_sq_eq_ofReal,Flow.enorm_sq_eq_ofReal,Flow.enorm_sq_eq_ofReal,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (estimate hδ hε a b u w) 2).trans ?_)
    nlinarith only [sq_nonneg (2/δ * ‖u-w‖ - ε⁻¹/δ * ‖a-b‖)]
  have hA : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hC : C ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨?_,?_,?_⟩
  · have := hr.meas
    have := hv.meas
    unfold F
    fun_prop
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hA hv.sq) ?_
    rw [← lintegral_const_mul' _ _ hA]
    refine lintegral_mono fun x => ?_
    simpa [F] using H (r x) (r x) (v x) 0
  · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hA hv.en,
      ENNReal.mul_ne_top hC hr.en⟩) (iSup_le fun k => ?_)
    refine le_trans ?_ (add_le_add (mul_le_mul_right (τ.quot_le_energy v k) A)
      (mul_le_mul_right (τ.quot_le_energy r k) C))
    unfold Flow.quot Flow.incr
    have hm : Measurable (fun x => ‖v (τ.act (step k) x) - v x‖ₑ ^ 2) :=
      ((hv.meas.comp (τ.mp (step k)).measurable).sub hv.meas).eNorm.pow_const (2 : ℕ)
    rw [mul_left_comm A,mul_left_comm C,← mul_add,← lintegral_const_mul' A _ hA,
      ← lintegral_const_mul' C _ hC,← lintegral_add_left (hm.const_mul A)]
    exact mul_le_mul_right (lintegral_mono fun x => H _ _ _ _) _

lemma deriv_le (hδ : 0 < δ) (hε : 0 < ε) (hr : τ.Reg r) (hv : τ.Reg v) :
    ∀ᵐ x ∂ν, δ < r x → ‖τ.deriv (fun y => F δ ε (r y) (v y)) x‖ ≤
      2 / δ * ‖τ.deriv v x - (τ.deriv r x / r x) • v x‖ := by
  obtain ⟨φ,hφ,hv'⟩ := Flow.exists_subseq₂ hv hr
  obtain ⟨ψ,hψ,hg⟩ := (reg hδ hε hr hv).exists_subseq hφ
  filter_upwards [hg,hv'] with x hg' h hx
  have hr' := h.2.comp hψ.tendsto_atTop
  have he := (Flow.tendsto_act_of_dq hφ h.2).comp hψ.tendsto_atTop
  refine le_of_tendsto_of_tendsto hg'.norm ((((h.1.comp hψ.tendsto_atTop).sub
    ((hr'.div_const (r x)).smul_const (v x))).norm).const_mul (2/δ)) ?_
  filter_upwards [he.eventually (lt_mem_nhds hx)] with n hn
  let k := φ (ψ n)
  let y := τ.act (step k) x
  have h1 := homogeneous hδ hε (a := r y) hn hx (v y) (v x)
  change ‖(2:ℝ)^k • (F δ ε (r y) (v y) - F δ ε (r x) (v x))‖ ≤
    2/δ * ‖(2:ℝ)^k • (v y-v x) - (((2:ℝ)^k • (r y-r x))/r x) • v x‖
  rw [smul_eq_mul,mul_div_assoc,← smul_smul, ← smul_sub,norm_smul,norm_smul,mul_left_comm (2/δ)]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
end regularity

lemma increment {r : X d → ℝ} {v : X d → ℂ} {z : X d} {R : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hr : ∀ i, (trFlow d (coord i)).Reg r)
    (hv : ∀ i, (trFlow d (coord i)).Reg v)
    (hb : ∀ᵐ x ∂volume.restrict (Metric.ball z R), δ < r x)
    (i : Fin d) (A : Set (X d)) (ha : MeasurableSet A) (hab : A ⊆ Metric.ball z R)
    (ht : ∀ x ∈ A, x + step k • coord i ∈ Metric.ball z R) :
    let g := fun x => (r x)⁻¹ • v x
    (∫⁻ x in A, ‖g (x + step k • coord i) - g x‖ₑ ^ 2) ≤
      2 * ENNReal.ofReal ((2/δ)^2) * gapNum r (Metric.ball z R) v := by
  intro g
  let τ := trFlow d (coord i)
  let B := Metric.ball z R
  let f (j : ℕ) (x : X d) := F δ (step j) (r x) (v x)
  have hf : ∀ j, τ.Reg (f j) := fun j => reg hδ (step_pos _) (hr i) (hv i)
  have hseg (x : X d) (hx : x ∈ A) (t : ℝ) (ht0 : 0 ≤ t) (htk : t ≤ step k) :
      τ.act t x ∈ B := by
    have h := (convex_ball z R).add_smul_sub_mem (hab hx) (ht x hx)
      (t := t/step k) ⟨div_nonneg ht0 (step_pos _).le, (div_le_one (step_pos _)).mpr htk⟩
    rw [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ (step_pos _).ne'] at h
    exact h
  have h1 (j : ℕ) : (∫⁻ x in A, ‖f j (τ.act (step k) x) - f j x‖ₑ^2)
      ≤ 2 * ENNReal.ofReal ((2/δ)^2) * gapNum r B v := by
    refine ((hf j).local_incr_le_deriv ha hseg).trans ?_
    rw [mul_assoc]
    let H (i : Fin d) (x : X d) := ‖(trFlow d (coord i)).deriv v x -
      ((trFlow d (coord i)).deriv r x / r x) • v x‖ₑ ^ 2
    have hle : (∫⁻ x in B, H i x) ≤ gapNum r B v :=
      Finset.single_le_sum (f := fun c => ∫⁻ x in B, H c x) (fun _ _ => bot_le) (Finset.mem_univ i)
    refine mul_le_mul_right (le_trans ?_ (mul_le_mul_right hle _)) _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (deriv_le hδ (step_pos j) (hr i) (hv i)),hb] with x hx hx'
    unfold H
    rw [Flow.enorm_sq_eq_ofReal, Flow.enorm_sq_eq_ofReal,← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hx hx') 2)
  let L (j : ℕ) (x : X d) := ‖f j (τ.act (step k) x) - f j x‖ₑ ^ 2
  have hm : ∀ j, Measurable (L j) := fun j =>
    (((hf j).meas.comp (τ.mp _).measurable).sub (hf j).meas).eNorm.pow_const 2
  have hlo : liminf (fun j => ∫⁻ x in A, L j x) atTop ≤ 2 * ENNReal.ofReal ((2/δ)^2) * gapNum r B v := by
    apply liminf_le_of_le (by isBoundedDefault)
    intro b H
    obtain ⟨j,hj⟩ := H.exists
    exact hj.trans (h1 j)
  refine le_trans ?_ ((lintegral_liminf_le (μ := volume.restrict A) hm).trans hlo)
  have hl (x : X d) (hx : δ < r x) : Tendsto (fun j => f j x) atTop (𝓝 (g x)) := by
    have h := ((tendsto_const_nhds (x := max (r x) δ)).add (tendsto_step.mul_const ‖v x‖))
    have hm : max (r x) δ + 0 * ‖v x‖ = r x := by rw [zero_mul,add_zero,max_eq_left hx.le]
    rw [hm] at h
    exact (h.inv₀ (hδ.trans hx).ne').smul_const _
  have hpos := (ae_restrict_iff' measurableSet_ball).mp hb
  refine lintegral_mono_ae ?_
  rw [ae_restrict_iff' ha]
  filter_upwards [hpos,(τ.mp (step k)).quasiMeasurePreserving.ae hpos] with x hx hx' hxa
  have ht' := ((hl _ (hx' (ht x hxa))).sub (hl _ (hx (hab hxa)))).eNorm
  exact (((ENNReal.continuous_pow 2).tendsto _).comp ht').liminf_eq.ge

lemma inner_cube (z : X d) {R : ℝ} (hR : 0 < R) :
    ∃ k, cube (corner z (step k)) (2 * step k) ⊆ Metric.ball z R := by
  have hlim : Tendsto (fun k => (d:ℝ) * step k ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_step.pow 2).const_mul (d:ℝ)
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds (sq_pos_of_pos hR))).exists
  refine ⟨k,fun x hx => mem_ball_iff_norm.mpr ?_⟩
  rw [← sq_lt_sq₀ (norm_nonneg _) hR.le, EuclideanSpace.norm_sq_eq]
  refine lt_of_le_of_lt ?_ hk
  rw [show (d:ℝ)*step k^2 = ∑ _i : Fin d, step k^2 by simp]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : z i - step k < x i ∧ x i < z i - step k + 2*step k := hx i
  change ‖x i-z i‖ ^ 2 ≤ step k ^ 2
  rw [Real.norm_eq_abs, sq_le_sq₀ (abs_nonneg _) (step_pos k).le,abs_le]
  constructor <;> linarith

lemma gap_mono {B Q : Set (X d)} (hs : Q ⊆ B) (r : X d → ℝ) (v : X d → ℂ) :
    gapNum r Q v ≤ gapNum r B v :=
  Finset.sum_le_sum fun _ _ => lintegral_mono_set hs

variable [NeZero d] {r : X d → ℝ}

/-- Center a gap test by its unweighted quotient mean on an interior cube.
This leaves the energy unchanged and can only increase the original norm. -/
lemma center (hr : ∀ c, (trFlow d (coord c)).Reg r) (hr0 : ∀ x, 0 ≤ r x)
    {B : Set (X d)} {a : X d} {ℓ : ℝ} (hℓ : 0 < ℓ) (hs : cube a ℓ ⊆ B)
    {m : ℝ} (hm : 0 < m) (hb : ∀ᵐ x ∂volume.restrict B, m ≤ r x^2)
    {v : X d → ℂ} (hv : GapTest r B v) :
    ∃ u : X d → ℂ, (∀ c, (trFlow d (coord c)).Reg u) ∧
      (∫ x in cube a ℓ, (((r x)⁻¹ : ℝ) : ℂ) * u x) = 0 ∧
      gapNum r B u = gapNum r B v ∧
      (∫⁻ x in B, ‖v x‖ₑ^2) ≤ ∫⁻ x in B, ‖u x‖ₑ^2 := by
  let Q := cube a ℓ
  have hvolQ : volume Q ≠ ∞ := volume_cube_ne_top a hℓ
  have : IsFiniteMeasure ((volume : Measure (X d)).restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvolQ.lt_top⟩
  have hrm : Measurable r := (hr 0).meas
  have hvm : Measurable v := (hv.reg 0).meas
  have hpos : ∀ᵐ x ∂volume.restrict B, 0 < r x := by
    filter_upwards [hb] with x hx
    refine lt_of_le_of_ne (hr0 x) fun h => ?_
    rw [← h] at hx; linarith
  have hQ := ae_restrict_of_ae_restrict_of_subset hs hpos
  have Lv : MemLp v 2 (volume.restrict B) := Flow.memLp_two hvm
    (ne_top_of_le_ne_top (hv.reg 0).sq (setLIntegral_le_lintegral _ _))
  have hvQ : MemLp v 2 (volume.restrict Q) := Lv.mono_measure (Measure.restrict_mono_set _ hs)
  have hfi : Integrable (fun x => (((r x)⁻¹ : ℝ) : ℂ) * v x) (volume.restrict Q) := by
    refine (hvQ.integrable one_le_two).bdd_mul (c := (√m)⁻¹)
      (Complex.measurable_ofReal.comp hrm.inv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hb, hQ] with x h1 h2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h2)]
    refine inv_anti₀ (Real.sqrt_pos.2 hm) ?_
    rw [← Real.sqrt_sq (hr0 x)]; exact Real.sqrt_le_sqrt h1
  set b : ℂ := ((volume Q).toReal : ℂ)⁻¹ * ∫ x in Q, (((r x)⁻¹ : ℝ) : ℂ) * v x with hbdef
  set u : X d → ℂ := fun x => v x + r x • (-b) with hu
  have hrb := fun c => reg_smul_vec (hr c) (-b)
  have hur : ∀ c, (trFlow d (coord c)).Reg u := fun c => (hv.reg c).add (hrb c).1
  have hum : ∫ x in Q, (((r x)⁻¹ : ℝ) : ℂ) * u x = 0 := by
    have : ∫ x in Q, (((r x)⁻¹ : ℝ) : ℂ) * u x = ∫ x in Q, ((((r x)⁻¹ : ℝ) : ℂ) * v x + (-b)) := by
      refine integral_congr_ae ?_
      filter_upwards [hQ] with x hx
      have h0 : (r x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      simp only [hu, Complex.real_smul]; push_cast; field_simp
    rw [this, integral_add hfi (integrable_const _), integral_const, hbdef, Complex.real_smul]
    by_cases hQ0 : volume Q = 0
    · simp [hQ0,measureReal_def]
    have hV : ((volume Q).toReal : ℂ) ≠ 0 := by exact_mod_cast (ENNReal.toReal_pos hQ0 hvolQ).ne'
    simp only [measureReal_def, Measure.restrict_apply_univ]
    field_simp; ring
  refine ⟨u, hur, hum, ?_, ?_⟩
  · unfold gapNum
    refine Finset.sum_congr rfl fun c _ => lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ((hv.reg c).deriv_add (hrb c).1), ae_restrict_of_ae (hrb c).2, hpos] with x h1 h2 hx
    have h0 : (r x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [h1, h2]
    simp only [hu, Complex.real_smul]
    congr 2; push_cast; field_simp; ring
  -- the mean with the weight is zero, so that the norm increases
  · have Lrb : MemLp (fun x => r x • (-b)) 2 (volume.restrict B) := by
      refine Flow.memLp_two (hrb 0).1.meas (ne_top_of_le_ne_top (hrb 0).1.sq (setLIntegral_le_lintegral _ _))
    have e0 : ∫⁻ x in B, ‖u x‖ₑ ^ 2 = ENNReal.ofReal (‖Lv.toLp v + Lrb.toLp _‖ ^ 2) := by
      rw [← MemLp.toLp_add Lv Lrb, Flow.norm_toLp_two]; rfl
    have e1 : inner ℂ (Lv.toLp v) (Lrb.toLp _) = 0 := by
      rw [inner_toLp Lv Lrb]
      have : ∀ x, (starRingEnd ℂ) (v x) * (r x • (-b)) = (starRingEnd ℂ) ((r x : ℂ) * v x) * (-b) := fun x => by
        rw [map_mul, Complex.conj_ofReal, Complex.real_smul]; ring
      simp_rw [this]
      rw [integral_mul_const, integral_conj, hv.ortho]; simp
    have e2 := @norm_add_sq ℂ _ _ _ _ (Lv.toLp v) (Lrb.toLp _)
    rw [e1, map_zero, mul_zero, add_zero] at e2
    rw [e0, e2, ← Flow.norm_toLp_two Lv]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖Lrb.toLp _‖])

end BallGap
open BallGap

variable {d : ℕ} [NeZero d]

/-- The lower bound depends only on the ball and the two density bounds. -/
theorem exists_ball_gap_lower_bound {z : X d} {R : ℝ} (hR : 0 < R)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ γ : ℝ≥0∞, 0 < γ ∧ γ ≠ ∞ ∧ ∀ r : X d → ℝ,
      (∀ c, (trFlow d (coord c)).Reg r) → (∀ x, 0 ≤ r x) →
      (∀ᵐ x ∂volume.restrict (Metric.ball z R), m ≤ r x ^ 2 ∧ r x ^ 2 ≤ M) →
      γ ≤ gap r (Metric.ball z R) := by
  let B := Metric.ball z R
  obtain ⟨k,hk⟩ := inner_cube z hR
  let a := corner z (step k)
  let ℓ := 2 * step k
  let Q := cube a ℓ
  let δ := √m / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have hℓ : 0 < ℓ := mul_pos (by norm_num) (step_pos _)
  have hΛ : 0 < M/m := by positivity
  obtain ⟨K,hK,H⟩ := propagate z hR k
  let p := ENNReal.ofReal ((Real.pi / ℓ) ^ 2)
  have hp : p ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < (Real.pi / ℓ) ^ 2)).ne'
  have hp' : p ≠ ∞ := ENNReal.ofReal_ne_top
  let C := ENNReal.ofReal (m⁻¹) * p⁻¹ * ENNReal.ofReal (M/m) +
    2 * ENNReal.ofReal ((2/δ)^2)
  have hC : C ≠ ∞ := by unfold C; finiteness
  let L := ENNReal.ofReal M * K * C + 1
  have hL : L ≠ ∞ := by unfold L; finiteness
  have hL' : L ≠ 0 := by unfold L; positivity
  refine ⟨L⁻¹, ENNReal.inv_pos.mpr hL, ENNReal.inv_ne_top.mpr hL', fun r hr hr0 hb => ?_⟩
  have hlow : ∀ᵐ x ∂volume.restrict B, δ < r x := by
    filter_upwards [hb] with x hx
    have hx' := Real.sqrt_le_sqrt hx.1
    rw [Real.sqrt_sq (hr0 x)] at hx'
    unfold δ; linarith [Real.sqrt_pos.mpr hm]
  have hq : ∀ᵐ x ∂volume.restrict Q, m ≤ r x^2 ∧ r x^2 ≤ M/m*m := by
    rw [div_mul_cancel₀ _ hm.ne']
    exact ae_restrict_of_ae_restrict_of_subset hk hb
  refine le_iInf fun ⟨v,hv⟩ => ?_
  have hvt : (∫⁻ x in B, ‖v x‖ₑ ^ 2) ≠ ∞ :=
    ne_top_of_le_ne_top (hv.reg 0).sq (setLIntegral_le_lintegral _ _)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hv.ne) (Or.inl hvt), ENNReal.inv_mul_le_iff hL' hL]
  obtain ⟨u, hu, hmean, heq, hnorm⟩ := center hr hr0 hℓ hk hm (hb.mono fun _ h => h.1) hv
  rw [← heq]
  let g := fun x => (r x)⁻¹ • u x
  have hgm : Measurable g := (hr 0).meas.inv.smul (hu 0).meas
  have hcube : p * (∫⁻ x in Q, ‖u x‖ₑ^2) ≤ ENNReal.ofReal (M/m) * gapNum r B u :=
    (cube_poincare_weight hr hr0 hℓ hm hΛ hq hu hmean).trans
      (mul_le_mul_right (gap_mono hk r u) _)
  have hlocal : (∫⁻ x in Q, ‖g x‖ₑ^2) ≤ C * gapNum r B u := by
    calc
      _ ≤ ENNReal.ofReal (m⁻¹) * ∫⁻ x in Q, ‖u x‖ₑ^2 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [hq] with x hx
        unfold g
        rw [eNorm_smul, mul_pow, Flow.enorm_real_sq, inv_pow]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ hm hx.1)) _
      _ ≤ ENNReal.ofReal (m⁻¹) * (p⁻¹ * (ENNReal.ofReal (M/m) * gapNum r B u)) := by
        refine mul_le_mul_right ?_ _
        simpa only [← mul_assoc, ENNReal.inv_mul_cancel hp hp',one_mul] using mul_le_mul_right hcube p⁻¹
      _ ≤ _ := by
        rw [← mul_assoc,← mul_assoc]
        exact mul_le_mul_left le_self_add _
  have hball : (∫⁻ x in B, ‖g x‖ₑ^2) ≤ K * (C * gapNum r B u) := by
    refine H g _ hgm hlocal fun i A hA hAB ht => ?_
    exact (increment (k := k) hδ hr hu hlow i A hA hAB ht).trans
      (mul_le_mul_left le_add_self _)
  refine hnorm.trans ?_
  calc
    _ ≤ ENNReal.ofReal M * ∫⁻ x in B, ‖g x‖ₑ^2 := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hb,hlow] with x hx hx'
      have hne := (hδ.trans hx').ne'
      have eg : r x • g x = u x := smul_inv_smul₀ hne _
      calc
        _ = ‖r x • g x‖ₑ ^ 2 := by rw [eg]
        _ ≤ _ := by
          rw [eNorm_smul,mul_pow,Flow.enorm_real_sq]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hx.2) _
    _ ≤ ENNReal.ofReal M * (K * (C * gapNum r B u)) := mul_le_mul_right hball _
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_left le_self_add _

/-- On any ball where the density has positive essential lower bound and finite
essential upper bound, the gap defined by `GapTest` is positive. -/
theorem ball_gap_pos {r : X d → ℝ} (hr : ∀ c, (trFlow d (coord c)).Reg r)
    (hr0 : ∀ x, 0 ≤ r x) {z : X d} {R : ℝ} (hR : 0 < R)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hb : ∀ᵐ x ∂volume.restrict (Metric.ball z R), m ≤ r x ^ 2 ∧ r x ^ 2 ≤ M) :
    0 < gap r (Metric.ball z R) := by
  obtain ⟨γ,hγ,_,H⟩ := exists_ball_gap_lower_bound (z := z) hR hm hM
  exact hγ.trans_le (H r hr hr0 hb)

/-- A continuous density positive on the closed ball gives the same positive
lower bound for the gaps of all finite-energy states with that density. -/
theorem ball_gap_continuous {ρ : X d → ℝ} (hρ : Continuous ρ)
    {z : X d} {R : ℝ} (hR : 0 < R) (hp : ∀ x ∈ Metric.closedBall z R, 0 < ρ x) :
    ∃ γ : ℝ≥0∞, 0 < γ ∧ γ ≠ ∞ ∧ ∀ {q : ℕ} {s : Stat} (Γ : GC d q s),
      Γ.kinetic ≠ ∞ → Γ.dens univ ≠ ∞ →
      Γ.dens = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) →
      γ ≤ gap Γ.sqrtD (Metric.ball z R) := by
  have hn : (Metric.closedBall z R).Nonempty := ⟨z,Metric.mem_closedBall_self hR.le⟩
  obtain ⟨a,ha,hmin⟩ := (isCompact_closedBall z R).exists_isMinOn hn hρ.continuousOn
  obtain ⟨b,hb,hmax⟩ := (isCompact_closedBall z R).exists_isMaxOn hn hρ.continuousOn
  obtain ⟨γ,hγ,hγ',H⟩ := exists_ball_gap_lower_bound (z := z) hR (hp a ha) (hp b hb)
  refine ⟨γ,hγ,hγ',fun Γ hk hd he => H _ (Γ.reg_sqrtD hk hd) Γ.sqrtD_nonneg ?_⟩
  have heq := (Γ.sqrtDens hk hd).dens.symm.trans he
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (Γ.measurable_sqrtD.pow_const 2).ennreal_ofReal.aemeasurable hρ.measurable.ennreal_ofReal.aemeasurable).mp heq
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_ball] with x hx hxB
  have hx' := Metric.ball_subset_closedBall hxB
  have h := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (hp x hx').le] at h
  rw [h]
  exact ⟨hmin hx',hmax hx'⟩

/-- Coulomb application of `thm:exc_linear` for spinless fermions. A single
strictly positive finite coefficient works for every minimizer. -/
theorem GC.linear_excess_coulomb_ball {ħ : ℝ} (hħ : 0 < ħ)
    {ρ : X 3 → ℝ} (hρ : Continuous ρ) {z : X 3} {R : ℝ} (hR : 0 < R)
    (hp : ∀ x ∈ Metric.closedBall z R, 0 < ρ x) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ Γ : GC 3 1 .fermion,
      Γ.IsMinimizer ħ coul → Γ.dens = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) →
      c * Γ.orderedPairs (Metric.ball z R) ≤ ∫⁻ x in Metric.ball z R, Γ.theta x := by
  obtain ⟨γ,hγ,hγ',H⟩ := ball_gap_continuous hρ hR hp
  let N := coulombCutoff ħ (volume.withDensity fun x => ENNReal.ofReal (ρ x))
  have hN : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨γ / N, ENNReal.div_pos hγ.ne' (ENNReal.natCast_ne_top N),
    ENNReal.div_ne_top hγ' hn, fun Γ h hd => ?_⟩
  refine le_trans ?_ (GC.linear_excess_coulomb_uniform hħ h hd measurableSet_ball)
  exact mul_le_mul_left (ENNReal.div_le_div_right (H Γ (h.kinetic_ne_top hħ.ne') h.dens_fin hd) _) _

end
end GCOT
