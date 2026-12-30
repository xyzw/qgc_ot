import GCOT.TripleKernelBase

/-!
# Control of a three-particle exchange by the variance of the overlap

For each choice of all remaining particles we replace the overlap by its
mean in the two active variables. The averaged kernel is independent of
the remaining particles. The cost of the replacement is bounded by the
variance and a small fraction of the main term.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace GCOT.Triple

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

def sq (μ : Measure Y) (f : Y → ℂ) : ℝ := ∫ x, ‖f x‖ ^ 2 ∂μ

lemma sq_nn (μ : Measure Y) (f : Y → ℂ) : 0 ≤ sq μ f :=
  integral_nonneg fun _ => sq_nonneg _

private lemma young {C ε a b : ℝ} (he : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    C * √(a * b) ≤ C^2 / ε * a + ε * b := by
  rw [Real.sqrt_mul ha]
  apply le_of_mul_le_mul_left _ he
  field_simp
  nlinarith only [sq_nonneg (C * √a - ε * √b), sq_nonneg (C * √a + ε * √b),
    mul_nonneg (sq_nonneg C) ha, mul_nonneg (sq_nonneg ε) hb,
    congrArg (fun x => C^2 * x) (Real.sq_sqrt ha), congrArg (fun x => ε^2 * x) (Real.sq_sqrt hb)]

private lemma row_bound {K : Y × Y → ℝ} {C : ℝ} (hk : MemLp K 2 (ν.prod ν))
    (hc : Linear.rowNorm (ν.prod ν) K ≤ C) {f g : Y → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun p => |K p| * (‖f p.1‖ * ‖g p.2‖)) (ν.prod ν) ∧
    (∫ p, |K p| * (‖f p.1‖ * ‖g p.2‖) ∂ν.prod ν) ≤ C * √(sq ν f * sq ν g) := by
  have hm : MemLp (fun p => ‖f p.1‖ * ‖g p.2‖) 2 (ν.prod ν) := by
    refine (memLp_two_iff_integrable_sq ((hf.comp_fst ν).norm.aestronglyMeasurable.mul
      (hg.comp_snd ν).norm.aestronglyMeasurable)).mpr ?_
    change Integrable (fun p : Y × Y => (‖f p.1‖ * ‖g p.2‖)^2) _
    simp only [mul_pow]
    exact hf.norm.integrable_sq.mul_prod hg.norm.integrable_sq
  refine ⟨hk.abs.integrable_mul hm, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν.prod ν)
    Real.HolderConjugate.two_two (f := fun p => |K p|) (g := fun p => ‖f p.1‖ * ‖g p.2‖)
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => by positivity)
    (by norm_num; exact hk.abs) (by norm_num; exact hm)
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, mul_pow] at h
  rw [integral_prod_mul (fun x => ‖f x‖ ^ 2) (fun y => ‖g y‖ ^ 2)] at h
  exact h.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))

private lemma change_row {K : Y × Y → ℝ} {C ε : ℝ} (he : 0 < ε)
    (hk : MemLp K 2 (ν.prod ν)) (hc : Linear.rowNorm (ν.prod ν) K ≤ C)
    {f : Y → ℂ} (hf : MemLp f 2 ν) (v : ℂ) :
    |∫ p, K p * (inner ℝ (f p.1) (f p.2) - ‖v‖ ^ 2) ∂ν.prod ν| ≤
      2 * (C^2 / ε) * sq ν (fun x => f x - v) + ε * sq ν f + ε * sq ν (fun _ => v) := by
  have hv := memLp_const (μ := ν) (p := 2) v
  have hd := hf.sub hv
  obtain ⟨h₁,b₁⟩ := row_bound hk hc hd hf
  obtain ⟨h₂,b₂⟩ := row_bound hk hc hv hd
  rw [mul_comm (sq ν (fun _ => v))] at b₂
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h₁.add h₂) (ae_of_all _ fun p => ?_)).trans ?_
  · simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs, abs_mul, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← real_inner_self_eq_norm_sq]
    have heq : inner ℝ (f p.1) (f p.2) - inner ℝ v v =
        inner ℝ (f p.1 - v) (f p.2) + inner ℝ v (f p.2 - v) := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂]
    refine ((add_le_add b₁ b₂).trans (add_le_add (young he (sq_nn _ _) (sq_nn _ _))
      (young he (sq_nn _ _) (sq_nn _ _)))).trans_eq ?_
    change  C^2 / ε * sq ν (fun x => f x - v) + ε * sq ν f +
      (C^2 / ε * sq ν (fun x => f x - v) + ε * sq ν (fun _ => v)) = _
    ring

def term (K : Y × Y × Y → ℝ) (h : Y × Y → ℂ) (z : Y × Y × Y) : ℝ :=
  K z * inner ℝ (h (z.1,z.2.1)) (h (z.1,z.2.2))

def spread (h : Y → ℂ) (p : Y × Y) : ℂ := h p.1 - h p.2

private lemma change_mean {K : Y × Y × Y → ℝ} {C ε : ℝ} (he : 0 < ε)
    (hk : ∀ z, MemLp (fun p => K (z,p)) 2 (ν.prod ν) ∧
      Linear.rowNorm (ν.prod ν) (fun p => K (z,p)) ≤ C)
    (hi : Integrable K (ν.prod (ν.prod ν)))
    {h : Y × Y → ℂ} (hM : Measurable h) (hh : MemLp h 2 (ν.prod ν))
    (ht : Integrable (term K h) (ν.prod (ν.prod ν))) (v : ℂ) :
    |(∫ p, term K h p ∂ν.prod (ν.prod ν)) - (∫ p, K p ∂ν.prod (ν.prod ν)) * ‖v‖^2| ≤
      2 * (C^2 / ε) * sq (ν.prod ν) (fun x => h x - v) + ε * sq (ν.prod ν) h +
        ε * sq (ν.prod ν) (fun _ => v) := by
  have hd : Integrable (fun x => ‖h x - v‖^2) (ν.prod ν) := (hh.sub (memLp_const v)).norm.integrable_sq
  have hh' := hh.norm.integrable_sq
  have hv : Integrable (fun _ : Y × Y => ‖v‖^2) (ν.prod ν) := integrable_const _
  have hsub : Integrable (fun x => term K h x - K x * ‖v‖^2) (ν.prod (ν.prod ν)) := ht.sub (hi.mul_const (‖v‖^2))
  rw [← integral_mul_const, ← integral_sub ht (hi.mul_const _), integral_prod _ hsub,
    ← Real.norm_eq_abs]
  have hu := ((hd.integral_prod_left.const_mul (2 * (C^2 / ε))).add
    (hh'.integral_prod_left.const_mul ε)).add (hv.integral_prod_left.const_mul ε)
  refine (norm_integral_le_of_norm_le hu ?_).trans_eq ?_
  · filter_upwards [hh'.prod_right_ae] with z hz
    have hm' : AEStronglyMeasurable (fun y => h (z,y)) ν :=
      (hM.comp measurable_prodMk_left).aestronglyMeasurable
    have hz' := (memLp_two_iff_integrable_sq_norm hm').mpr hz
    simp only [Pi.add_apply, Real.norm_eq_abs, term, ← mul_sub]
    exact change_row he (hk z).1 (hk z).2 hz' v
  · simp only [Pi.add_apply]
    rw [integral_add (f := fun x => 2 * (C^2 / ε) * (∫ y, ‖h (x,y) - v‖^2 ∂ν) +
      ε * (∫ y, ‖h (x,y)‖^2 ∂ν)) ((hd.integral_prod_left.const_mul _).add
      (hh'.integral_prod_left.const_mul _)) (hv.integral_prod_left.const_mul _),
      integral_add (hd.integral_prod_left.const_mul _) (hh'.integral_prod_left.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_const_mul, ← integral_prod _ hd, ← integral_prod _ hh', ← integral_prod _ hv]
    rfl

def gain (m d : ℝ) := |d| / (2 * m ^ 2)
def loss (m d C : ℝ) := (2 * (C^2 / (gain m d / 2)) + 2 * gain m d) / (2 * m ^ 2)

lemma gain_pos {m d : ℝ} (hm : 0 < m) (hd : d ≠ 0) : 0 < gain m d := by
  unfold gain
  positivity

lemma loss_nn (m d C : ℝ) : 0 ≤ loss m d C := by
  unfold loss gain
  positivity

/-- Local coercivity up to the squared differences of the overlap. -/
theorem fibre_bound {K : Y × Y × Y → ℝ} {C m d : ℝ}
    (hm : ν.real univ = m) (hm' : 0 < m) (hd : d ≠ 0)
    (hk : ∀ z, MemLp (fun p => K (z,p)) 2 (ν.prod ν) ∧
      Linear.rowNorm (ν.prod ν) (fun p => K (z,p)) ≤ C)
    (hi : Integrable K (ν.prod (ν.prod ν)))
    (hd' : (∫ p, K p ∂ν.prod (ν.prod ν)) = d)
    {h : Y × Y → ℂ} (hM : Measurable h) (hh : MemLp h 2 (ν.prod ν))
    (ht : Integrable (term K h) (ν.prod (ν.prod ν))) :
    gain m d * sq (ν.prod ν) h ≤
      (if 0 ≤ d then (1 : ℝ) else -1) * (∫ z, term K h z ∂ν.prod (ν.prod ν)) +
        loss m d C * sq ((ν.prod ν).prod (ν.prod ν)) (spread h) := by
  have hν : (ν.prod ν).real univ = m^2 := by
    rw [← hm, Measure.real, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, pow_two]
    rfl
  let v := (m^2)⁻¹ • (∫ x, h x ∂ν.prod ν)
  have hv : ∫ x, h x ∂ν.prod ν = (ν.prod ν).real univ • v := by
    unfold v
    rw [hν, smul_inv_smul₀ (pow_ne_zero _ hm'.ne')]
  let A := sq (ν.prod ν) (fun p => h p - v)
  have hv₀ : sq (ν.prod ν) (fun _ => v) = m^2 * ‖v‖^2 := by
    simp only [sq, integral_const, smul_eq_mul,hν]
  have hv₁ : A = sq (ν.prod ν) h - m^2 * ‖v‖^2 := by
    simpa only [hν, A, sq] using Linear.mean_variance hh hv
  have hv₂ : sq ((ν.prod ν).prod (ν.prod ν)) (spread h) = 2 * m^2 * A :=
    Linear.pair_variance hν hh hv rfl
  have hε := gain_pos hm' hd
  have hc := change_mean (half_pos hε) hk hi hM hh ht v
  rw [hd',hv₀] at hc
  have hmain : 2 * gain m d * (m^2 * ‖v‖^2) ≤
      (if 0 ≤ d then (1 : ℝ) else -1) * (∫ z, term K h z ∂ν.prod (ν.prod ν)) +
        (2 * (C ^ 2 / (gain m d / 2)) * A + gain m d / 2 * sq (ν.prod ν) h +
          gain m d / 2 * (m^2 * ‖v‖^2)) := by
    have he : 2 * gain m d * (m^2 * ‖v‖^2) = |d| * ‖v‖^2 := by unfold gain; field_simp
    rw [he]
    change |_ - _| ≤ _ * A + _ + _ at hc
    split_ifs with hsign
    · rw [abs_of_nonneg hsign]; linarith only [(abs_le.mp hc).1]
    · rw [abs_of_neg (not_le.mp hsign)]; linarith only [(abs_le.mp hc).2]
  rw [hv₂,loss,← mul_assoc (_ / _) (2 * m^2) A, div_mul_cancel₀ _ (by positivity : 2 * m^2 ≠ 0)]
  have ha : 0 ≤ A := sq_nn _ _
  linarith only [hmain, mul_nonneg hε.le ha, congrArg (fun t => gain m d * t) hv₁]

end GCOT.Triple
end
