import GCOT.Cells
import GCOT.Pauli
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Reduction of the auxiliary space to `ℕ`

Let `f(ω,z)` be a function in `L²(Ω × Z)`, seen as the purification of the operator with kernel `∫ f(ω,z) conj f(ω,z') dω`.
Given a countable family `h_l ∈ L²(Z)`, we apply the Gram-Schmidt process to the functions `a_l(ω) = ∫ h_l(z) f(ω,z) dz` and express
`f(·,z)` in the corresponding orthonormal system `e_m`. This gives another purification `φ(m,z) = ∫ conj e_m(ω) f(ω,z) dω`, with
`Ω` replaced by `ℕ`, such that `∫ h_l φ(m,·) = 0` for `m > l`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

/-! ### Orthonormal systems -/

section hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A sequence of vectors which are orthonormal or zero. -/
structure ON0 (v : ℕ → H) : Prop where
  orth : ∀ m n, m ≠ n → ⟪v m, v n⟫_ℂ = 0
  unit : ∀ m, v m = 0 ∨ ⟪v m, v m⟫_ℂ = 1

variable {v : ℕ → H} (hv : ON0 v)
include hv

lemma ON0.coef_mul (m : ℕ) (x : H) : ⟪v m, x⟫_ℂ * ⟪v m, v m⟫_ℂ = ⟪v m, x⟫_ℂ := by
  rcases hv.unit m with h | h
  · simp [h]
  · rw [h, mul_one]

/-- The projection of `x` on the first vectors. -/
lemma ON0.inner_sub (M : ℕ) (x : H) {k : ℕ} (hk : k < M) : ⟪v k, x - ∑ m ∈ Finset.range M, ⟪v m, x⟫_ℂ • v m⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_sum, Finset.sum_eq_single k]
  · rw [inner_smul_right, hv.coef_mul, sub_self]
  · intro m _ hm
    rw [inner_smul_right, hv.orth k m (Ne.symm hm), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

lemma ON0.inner_sub_span (M : ℕ) (x : H) {u : H} (hu : u ∈ Submodule.span ℂ (v '' Set.Iio M)) :
    ⟪u, x - ∑ m ∈ Finset.range M, ⟪v m, x⟫_ℂ • v m⟫_ℂ = 0 := by
  induction hu using Submodule.span_induction with
  | mem y hy => obtain ⟨k, hk, rfl⟩ := hy; exact hv.inner_sub M x hk
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]

lemma ON0.norm_proj (M : ℕ) (x : H) :
    ‖∑ m ∈ Finset.range M, ⟪v m, x⟫_ℂ • v m‖ ^ 2 = ∑ m ∈ Finset.range M, ‖⟪v m, x⟫_ℂ‖ ^ 2 := by
  have h1 : ⟪∑ m ∈ Finset.range M, ⟪v m, x⟫_ℂ • v m, ∑ m ∈ Finset.range M, ⟪v m, x⟫_ℂ • v m⟫_ℂ
      = ((∑ m ∈ Finset.range M, ‖⟪v m, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [inner_smul_left, inner_sum, Finset.sum_eq_single m]
    · rw [inner_smul_right, hv.coef_mul, Complex.conj_mul']
    · intro k _ hk
      rw [inner_smul_right, hv.orth m k (Ne.symm hk), mul_zero]
    · intro h; exact absurd hm h
  rw [inner_self_eq_norm_sq_to_K] at h1
  refine Complex.ofReal_injective (Eq.trans ?_ h1)
  push_cast; rfl

lemma ON0.norm_sq (M : ℕ) (x : H) :
    ‖x‖ ^ 2 = ∑ m ∈ Finset.range M, ‖⟪v m, x⟫_ℂ‖ ^ 2 + ‖x - ∑ m ∈ Finset.range M, ⟪v m, x⟫_ℂ • v m‖ ^ 2 := by
  set p := ∑ m ∈ Finset.range M, ⟪v m, x⟫_ℂ • v m with hp
  have hmem : p ∈ Submodule.span ℂ (v '' Set.Iio M) :=
    Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, Finset.mem_range.1 hm, rfl⟩)
  have h1 := hv.inner_sub_span M x hmem
  rw [← hv.norm_proj]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (x - p) h1
  rw [add_sub_cancel] at h2
  nlinarith [h2]

/-- Bessel's inequality. -/
lemma ON0.bessel (M : ℕ) (x : H) : ∑ m ∈ Finset.range M, ‖⟪v m, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [hv.norm_sq M x]; exact le_add_of_nonneg_right (sq_nonneg _)

/-- The projection is the best approximation. -/
lemma ON0.norm_sq_le (M : ℕ) (x : H) {u : H} (hu : u ∈ Submodule.span ℂ (v '' Set.Iio M)) :
    ‖x‖ ^ 2 ≤ ∑ m ∈ Finset.range M, ‖⟪v m, x⟫_ℂ‖ ^ 2 + ‖x - u‖ ^ 2 := by
  set p := ∑ m ∈ Finset.range M, ⟪v m, x⟫_ℂ • v m with hp
  have hmem : p ∈ Submodule.span ℂ (v '' Set.Iio M) :=
    Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, Finset.mem_range.1 hm, rfl⟩)
  have h1 := hv.inner_sub_span M x (Submodule.sub_mem _ hmem hu)
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (p - u) (x - p) h1
  rw [show p - u + (x - p) = x - u by abel] at h2
  rw [hv.norm_sq M x]
  nlinarith [h2, norm_nonneg (p - u), mul_self_nonneg ‖p - u‖]

omit hv in
/-- The Gram-Schmidt process. -/
lemma on0_gramSchmidt (a : ℕ → H) : ON0 (InnerProductSpace.gramSchmidtNormed ℂ a) where
  orth m n hmn := by
    unfold InnerProductSpace.gramSchmidtNormed
    rw [inner_smul_left, inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℂ a hmn]; simp
  unit m := by
    by_cases h : InnerProductSpace.gramSchmidtNormed ℂ a m = 0
    · exact Or.inl h
    · right
      rw [inner_self_eq_norm_sq_to_K, InnerProductSpace.gramSchmidtNormed_unit_length' h]; simp

omit hv in
lemma gramSchmidt_inner_zero (a : ℕ → H) {l m : ℕ} (h : l < m) : ⟪InnerProductSpace.gramSchmidtNormed ℂ a m, a l⟫_ℂ = 0 := by
  unfold InnerProductSpace.gramSchmidtNormed
  rw [inner_smul_left, InnerProductSpace.gramSchmidt_inv_triangular ℂ a h, mul_zero]

omit hv in
lemma mem_span_gs (a : ℕ → H) {l M : ℕ} (h : l < M) :
    a l ∈ Submodule.span ℂ (InnerProductSpace.gramSchmidtNormed ℂ a '' Set.Iio M) := by
  rw [InnerProductSpace.span_gramSchmidtNormed, InnerProductSpace.span_gramSchmidt_Iio]
  exact Submodule.subset_span ⟨l, h, rfl⟩

end hilbert

/-! ### The reduction -/

section redu

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
variable {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]

/-- The functions `a_l(ω) = ∫ h_l(z) f(ω,z) dz`. -/
noncomputable def acoef (h : ℕ → Z → ℂ) (f : Ω × Z → ℂ) (l : ℕ) (ω : Ω) : ℂ := ∫ z, h l z * f (ω, z) ∂ν

variable {h : ℕ → Z → ℂ} (hh : ∀ l, Measurable (h l)) (hh2 : ∀ l, ∫⁻ z, ‖h l z‖ₑ ^ 2 ∂ν ≠ ∞)
variable {f : Ω × Z → ℂ} (hf : Measurable f) (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) ≠ ∞)

include hh hf in
lemma measurable_acoef (l : ℕ) : Measurable (acoef ν h f l) := by
  have : Measurable fun z : Ω × Z => h l z.2 * f z := ((hh l).comp measurable_snd).mul hf
  exact (this.stronglyMeasurable.integral_prod_right').measurable

omit [SFinite μ] in
include hh hf in
lemma acoef_sq (l : ℕ) : ∫⁻ ω, ‖acoef ν h f l ω‖ₑ ^ 2 ∂μ ≤ (∫⁻ z, ‖h l z‖ₑ ^ 2 ∂ν) * ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) := by
  have hm : Measurable fun z : Ω × Z => ‖f z‖ₑ ^ 2 := hf.eNorm.pow_const 2
  rw [lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul _ hm.lintegral_prod_right']
  exact lintegral_mono fun ω => enorm_integral_mul_sq_le (hh l) (hf.comp measurable_prodMk_left)

omit [SFinite μ] in
include hh hh2 hf hf2 in
lemma memLp_acoef (l : ℕ) : MemLp (acoef ν h f l) 2 μ :=
  memLp_two_of (measurable_acoef ν hh hf l) (ne_top_of_le_ne_top (ENNReal.mul_ne_top (hh2 l) hf2) (acoef_sq μ ν hh hf l))

open Classical in
/-- The vectors `a_l` in `L²(Ω)`. -/
noncomputable def avec (h : ℕ → Z → ℂ) (f : Ω × Z → ℂ) (l : ℕ) : Lp ℂ 2 μ :=
  if hl : MemLp (acoef ν h f l) 2 μ then hl.toLp else 0

/-- The orthonormal system. -/
noncomputable def evec (h : ℕ → Z → ℂ) (f : Ω × Z → ℂ) : ℕ → Lp ℂ 2 μ :=
  InnerProductSpace.gramSchmidtNormed ℂ (avec μ ν h f)

/-- The new purification, for a general function `g` in place of `f`. -/
noncomputable def redu (h : ℕ → Z → ℂ) (f g : Ω × Z → ℂ) (z : ℕ × Z) : ℂ :=
  ∫ ω, (starRingEnd ℂ) (evec μ ν h f z.1 ω) * g (ω, z.2) ∂μ

omit [SFinite ν] in
lemma measurable_redu {g : Ω × Z → ℂ} (hg : Measurable g) : Measurable (redu μ ν h f g) := by
  refine measurable_from_prod_countable_right fun m => ?_
  have h1 : Measurable fun z : Ω × Z => (starRingEnd ℂ) (evec μ ν h f m z.1) * g z :=
    ((Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable _).measurable).comp measurable_fst).mul hg
  exact (h1.stronglyMeasurable.integral_prod_left').measurable

omit [SFinite μ] [SFinite ν] in
/-- The scalar products. -/
lemma redu_eq {g : Ω × Z → ℂ} {z : Z} (hg : MemLp (fun ω => g (ω, z)) 2 μ) (m : ℕ) :
    redu μ ν h f g (m, z) = ⟪evec μ ν h f m, hg.toLp⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  unfold redu
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with ω hω
  rw [hω, RCLike.inner_apply, mul_comm]

omit [SFinite μ] in
lemma norm_toLp_sq {g : Ω → ℂ} (hg : MemLp g 2 μ) : ENNReal.ofReal (‖hg.toLp‖ ^ 2) = ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂μ := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.eNorm_toLp, Flow.eLpNorm_two_sq hg.aestronglyMeasurable]

omit [SFinite μ] [SFinite ν] in
/-- Bessel's inequality. -/
lemma redu_bessel {g : Ω × Z → ℂ} (hg : Measurable g) (z : Z) :
    ∑' m, ‖redu μ ν h f g (m, z)‖ₑ ^ 2 ≤ ∫⁻ ω, ‖g (ω, z)‖ₑ ^ 2 ∂μ := by
  by_cases hfin : ∫⁻ ω, ‖g (ω, z)‖ₑ ^ 2 ∂μ = ∞
  · rw [hfin]; exact le_top
  have hm : MemLp (fun ω => g (ω, z)) 2 μ := memLp_two_of (hg.comp measurable_prodMk_right) hfin
  rw [← norm_toLp_sq μ hm]
  refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
  have h1 := (on0_gramSchmidt (avec μ ν h f)).bessel M hm.toLp
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h1)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [redu_eq μ ν hm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; rfl

omit [SFinite μ] [SFinite ν] in
lemma redu_sub {g g' : Ω × Z → ℂ} {z : Z} (hg : MemLp (fun ω => g (ω, z)) 2 μ) (hg' : MemLp (fun ω => g' (ω, z)) 2 μ) (m : ℕ) :
    redu μ ν h f (fun p => g p - g' p) (m, z) = redu μ ν h f g (m, z) - redu μ ν h f g' (m, z) := by
  rw [redu_eq μ ν hg, redu_eq μ ν hg', ← inner_sub_right, ← MemLp.toLp_sub, redu_eq μ ν (hg.sub hg')]
  rfl

/-- A finite expansion `T g(ω,z) = ∑_{l < M} G_l(z) a_l(ω)`. -/
noncomputable def texp (h : ℕ → Z → ℂ) (G : ℕ → Z → ℂ) (M : ℕ) (f : Ω × Z → ℂ) (p : Ω × Z) : ℂ :=
  ∑ l ∈ Finset.range M, G l p.2 * acoef ν h f l p.1

variable {G : ℕ → Z → ℂ} (hG : ∀ l, Measurable (G l)) (M : ℕ)

include hh hf hG in
lemma measurable_texp : Measurable (texp ν h G M f) :=
  Finset.measurable_fun_sum _ fun l _ => ((hG l).comp measurable_snd).mul ((measurable_acoef ν hh hf l).comp measurable_fst)

omit [SFinite μ]

include hh hh2 hf hf2 in
lemma memLp_texp (z : Z) : MemLp (fun ω => texp ν h G M f (ω, z)) 2 μ := by
  have h1 : ∀ l ∈ Finset.range M, MemLp (fun ω => G l z * acoef ν h f l ω) 2 μ := fun l _ =>
    MemLp.const_mul (memLp_acoef μ ν hh hh2 hf hf2 l) (G l z)
  exact memLp_finsetSum (f := fun l ω => G l z * acoef ν h f l ω) (Finset.range M) h1

include hh hh2 hf hf2 in
lemma toLp_texp (z : Z) : (memLp_texp μ ν hh hh2 hf hf2 M (G := G) z).toLp
    = ∑ l ∈ Finset.range M, G l z • avec μ ν h f l := by
  refine Lp.ext ?_
  have h1 : ∀ᵐ ω ∂μ, ∀ l, (avec μ ν h f l) ω = acoef ν h f l ω := ae_all_iff.2 fun l => by
    have hl := memLp_acoef μ ν hh hh2 hf hf2 l
    unfold avec
    rw [dite_eq_left hl]
    exact hl.coeFn_toLp
  filter_upwards [(memLp_texp μ ν hh hh2 hf hf2 M (G := G) z).coeFn_toLp, h1,
    Lp.coeFn_finsetSum (Finset.range M) (fun l => G l z • avec μ ν h f l),
    ae_all_iff.2 fun l => Lp.coeFn_smul (G l z) (avec μ ν h f l)] with ω a1 a2 a3 a4
  rw [a1, a3, Finset.sum_apply]
  unfold texp
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [a4 l, Pi.smul_apply, a2 l, smul_eq_mul]

include hh hh2 hf hf2 in
/-- The expansion in the new purification. -/
lemma redu_texp (m : ℕ) (z : Z) : redu μ ν h f (texp ν h G M f) (m, z)
    = ∑ l ∈ Finset.range M, G l z * ⟪evec μ ν h f m, avec μ ν h f l⟫_ℂ := by
  rw [redu_eq μ ν (memLp_texp μ ν hh hh2 hf hf2 M z), toLp_texp μ ν hh hh2 hf hf2 M z, inner_sum]
  exact Finset.sum_congr rfl fun l _ => inner_smul_right _ _ _

omit [SFinite ν] in
lemma coef_zero {l m : ℕ} (hlm : l < m) : ⟪evec μ ν h f m, avec μ ν h f l⟫_ℂ = 0 := gramSchmidt_inner_zero _ hlm

include hh hh2 hf hf2 in
lemma coef_le (l m : ℕ) : ‖⟪evec μ ν h f m, avec μ ν h f l⟫_ℂ‖ₑ ^ 2 ≤ (∫⁻ z, ‖h l z‖ₑ ^ 2 ∂ν) * ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(μ.prod ν) := by
  have hl := memLp_acoef μ ν hh hh2 hf hf2 l
  refine le_trans ?_ (acoef_sq μ ν hh hf l)
  rw [← norm_toLp_sq μ hl, show avec μ ν h f l = hl.toLp by unfold avec; rw [dite_eq_left hl], ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := (on0_gramSchmidt (avec μ ν h f)).bessel (m + 1) hl.toLp
  exact (Finset.single_le_sum (f := fun m => ‖⟪InnerProductSpace.gramSchmidtNormed ℂ (avec μ ν h f) m, hl.toLp⟫_ℂ‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.self_mem_range_succ m)).trans h1

include hh hh2 hf hf2 in
/-- The new purification has no less mass than the first one, up to the error of the expansion. -/
lemma mass_le_redu {z : Z} (hz : ∫⁻ ω, ‖f (ω, z)‖ₑ ^ 2 ∂μ ≠ ∞) : ∫⁻ ω, ‖f (ω, z)‖ₑ ^ 2 ∂μ
    ≤ ∑' m, ‖redu μ ν h f f (m, z)‖ₑ ^ 2 + ∫⁻ ω, ‖f (ω, z) - texp ν h G M f (ω, z)‖ₑ ^ 2 ∂μ := by
  have hm : MemLp (fun ω => f (ω, z)) 2 μ := memLp_two_of (hf.comp measurable_prodMk_right) hz
  have ht := memLp_texp μ ν hh hh2 hf hf2 M (G := G) z
  have hu : ht.toLp ∈ Submodule.span ℂ (evec μ ν h f '' Set.Iio M) := by
    rw [toLp_texp μ ν hh hh2 hf hf2 M z]
    exact Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (mem_span_gs _ (Finset.mem_range.1 hl))
  have h1 := (on0_gramSchmidt (avec μ ν h f)).norm_sq_le M hm.toLp hu
  have h2 := ENNReal.ofReal_le_ofReal h1
  rw [norm_toLp_sq μ hm, ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _), ← MemLp.toLp_sub,
    norm_toLp_sq μ (hm.sub ht), ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _] at h2
  refine h2.trans (add_le_add_left ?_ _)
  refine le_trans (le_of_eq ?_) (sum_le_tsum (Finset.range M))
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [redu_eq μ ν hm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; rfl

end redu

end GCOT
