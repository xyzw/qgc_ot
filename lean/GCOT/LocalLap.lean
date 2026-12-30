import GCOT.PotMin

/-!
# Integration by parts with the Laplacian of `√ρ`

For `g` of class `C²` with compact support and `a` bounded and Lipschitz,
`∫ |∇(a g)|² + ∫ a² g Δg = ∫ |∇a|² g²` (`weiz_ibp`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace Laplacian Manifold

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-- A function of class `C²` on `U` coincides in a neighbourhood of a compact set `K ⊆ U` with a function of class `C²`
with compact support. -/
lemma exists_c2_extension {U K : Set (X d)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {r : X d → ℝ}
    (hr : ContDiffOn ℝ 2 r U) : ∃ g : X d → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ ∀ᶠ x in 𝓝ˢ K, g x = r x := by
  obtain ⟨T, hT, hKT, hTU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (M := X d) (n := (⊤ : ℕ∞)) 𝓘(ℝ, X d) hK.isClosed hKT
  have hf : ContDiff ℝ 2 f := (contMDiff_iff_contDiff.1 f.contMDiff).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  refine ⟨fun x => f x * r x, ?_, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact hf.contDiffAt.mul (hr.contDiffAt (hU.mem_nhds hx))
    · have hxT : x ∈ Tᶜ := fun h => hx (hTU h)
      have : (fun x => f x * r x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hT.isClosed.isOpen_compl.mem_nhds hxT] with y hy
        rw [h2 y hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · refine HasCompactSupport.intro hT fun x hx => ?_
    show f x * r x = 0
    rw [h2 x hx, zero_mul]
  · filter_upwards [h1] with x hx
    rw [hx, one_mul]

/-- The strong derivative coincides with the classical one, if it exists almost everywhere. -/
lemma deriv_eq_lineDeriv {u : X d} {f g : X d → ℝ} (hf : (trFlow d u).Reg f) (hfg : f =ᵐ[volume] g)
    (hg : ∀ᵐ x, LineDifferentiableAt ℝ g x u) : (trFlow d u).deriv f =ᵐ[volume] fun x => lineDeriv ℝ g x u := by
  obtain ⟨φ, hφ, h1⟩ := hf.exists_subseq strictMono_id
  have h0 : ∀ᵐ x, f x = g x := hfg
  have h2 : ∀ᵐ x, ∀ k, f (x + step k • u) = g (x + step k • u) := by
    refine ae_all_iff.2 fun k => ?_
    exact ((trFlow d u).mp (step k)).quasiMeasurePreserving.ae (p := fun x => f x = g x) h0
  have hst : Tendsto (fun n => step (φ n)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => by
      show 0 < step (φ n)
      unfold step; positivity⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hφ.tendsto_atTop
  have hin : ∀ k, (step k)⁻¹ = (2 : ℝ) ^ k := fun k => by unfold step; rw [← inv_pow]; norm_num
  filter_upwards [h1, h2, hfg, hg] with x a1 a2 a3 a4
  have a5 := a4.hasLineDerivAt.tendsto_slope_zero_right.comp hst
  have a6 : ∀ n, (trFlow d u).dq (id (φ n)) f x = (step (φ n))⁻¹ • (g (x + step (φ n) • u) - g x) := by
    intro n
    have e1 : (trFlow d u).dq (id (φ n)) f x = (2 : ℝ) ^ (φ n) • (f (x + step (φ n) • u) - f x) := rfl
    rw [e1, a2, a3, hin]
  have a7 : Tendsto (fun n => (trFlow d u).dq (id (φ n)) f x) atTop (𝓝 (lineDeriv ℝ g x u)) := by
    simp_rw [a6]; exact a5
  exact tendsto_nhds_unique a1 a7

/-- The second derivative in the direction `u`. -/
lemma lineDeriv_lineDeriv {g : X d → ℝ} (hg : ContDiff ℝ 2 g) (x u : X d) :
    lineDeriv ℝ (fun y => lineDeriv ℝ g y u) x u = iteratedFDeriv ℝ 2 g x ![u, u] := by
  have h1 : (fun y => lineDeriv ℝ g y u) = fun y => fderiv ℝ g y u := by
    ext1 y; exact ((hg.differentiable (by norm_num)) y).lineDeriv_eq_fderiv
  have h2 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h3 : DifferentiableAt ℝ (fderiv ℝ g) x := (h2.differentiable (by norm_num)) x
  rw [h1, (h3.clm_apply (differentiableAt_const u)).lineDeriv_eq_fderiv, iteratedFDeriv_two_apply,
    fderiv_clm_apply h3 (differentiableAt_const u)]
  simp

lemma laplacian_eq_sum {g : X d → ℝ} (hg : ContDiff ℝ 2 g) (x : X d) :
    Δ g x = ∑ c, lineDeriv ℝ (fun y => lineDeriv ℝ g y (coord c)) x (coord c) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lineDeriv_lineDeriv hg, EuclideanSpace.basisFun_apply]

lemma integrable_of_bdd_supp {F : X d → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ x, |F x| ≤ C) {K : Set (X d)}
    (hK : IsCompact K) (h0 : ∀ x, x ∉ K → F x = 0) : Integrable F := by
  have h1 : IntegrableOn F K := by
    refine Measure.integrableOn_of_bounded (M := C) hK.measure_lt_top.ne hF.aestronglyMeasurable ?_
    exact Eventually.of_forall hb
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  by_contra h; exact hx (h0 x h)

lemma lineDeriv_zero_of_notMem {f : X d → ℝ} {x : X d} (hx : x ∉ tsupport f) (u : X d) : lineDeriv ℝ f x u = 0 := by
  have h1 : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  rw [h1.lineDeriv_eq]
  unfold lineDeriv; simp

section ibp

variable {g a : X d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (ha : BL a)
include hg hgc ha

/-- Integration by parts in one direction. -/
lemma ibp_one (u : X d) :
    Integrable (fun x => lineDeriv ℝ (fun y => a y * g y) x u ^ 2) ∧
    Integrable (fun x => a x ^ 2 * g x * lineDeriv ℝ (fun y => lineDeriv ℝ g y u) x u) ∧
    Integrable (fun x => lineDeriv ℝ a x u ^ 2 * g x ^ 2) ∧
    (∫ x, lineDeriv ℝ (fun y => a y * g y) x u ^ 2)
        + (∫ x, a x ^ 2 * g x * lineDeriv ℝ (fun y => lineDeriv ℝ g y u) x u)
      = ∫ x, lineDeriv ℝ a x u ^ 2 * g x ^ 2 := by
  classical
  have hgL : ∃ L, LipschitzWith L g := hg.lipschitzWith_of_hasCompactSupport hgc (by norm_num)
  have hgB : BL g := by
    obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg.continuous
    exact ⟨hgL, C, fun x => hC x⟩
  set gu : X d → ℝ := fun y => lineDeriv ℝ g y u with hgu
  have hgu' : gu = fun y => fderiv ℝ g y u := by
    ext1 y; exact ((hg.differentiable (by norm_num)) y).lineDeriv_eq_fderiv
  have hgu1 : ContDiff ℝ 1 gu := by
    rw [hgu']; exact (hg.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hguc : HasCompactSupport gu := by
    refine HasCompactSupport.intro hgc fun x hx => lineDeriv_zero_of_notMem hx u
  have hguB : BL gu := by
    obtain ⟨C, hC⟩ := hguc.exists_bound_of_continuous hgu1.continuous
    exact ⟨hgu1.lipschitzWith_of_hasCompactSupport hguc (by norm_num), C, fun x => hC x⟩
  have hag : BL fun y => a y * g y := ha.mul hgB
  have haag : BL fun y => a y ^ 2 * g y := (ha.pow 2).mul hgB
  have hsub : ∀ b : X d → ℝ, ∀ x, x ∉ tsupport g → x ∉ tsupport fun y => b y * g y := fun b x hx h =>
    hx (tsupport_mul_subset_right (f := b) (g := g) h)
  have hg0 : ∀ x, x ∉ tsupport g → g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hml : ∀ {f : X d → ℝ}, BL f → Measurable fun x => lineDeriv ℝ f x u := fun hf => measurable_lineDeriv hf.continuous
  have hbl : ∀ {f : X d → ℝ}, BL f → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |lineDeriv ℝ f x u| ≤ C := fun {f} hf => by
    obtain ⟨⟨L, hL⟩, -⟩ := hf
    exact ⟨L * ‖u‖, by positivity, fun x => norm_lineDeriv_le_of_lipschitz ℝ hL⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := hbl hag
  obtain ⟨C₂, hC₂0, hC₂⟩ := hbl hguB
  obtain ⟨C₃, hC₃0, hC₃⟩ := hbl ha
  obtain ⟨C₄, hC₄⟩ := haag.2
  obtain ⟨C₅, hC₅⟩ := hgB.2
  have i1 : Integrable (fun x => lineDeriv ℝ (fun y => a y * g y) x u ^ 2) := by
    refine integrable_of_bdd_supp ((hml hag).pow_const 2) (C := C₁ ^ 2) (fun x => ?_) hgc fun x hx => ?_
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC₁ x) 2
    · rw [lineDeriv_zero_of_notMem (hsub a x hx)]; norm_num
  have i2 : Integrable (fun x => a x ^ 2 * g x * lineDeriv ℝ gu x u) := by
    refine integrable_of_bdd_supp (haag.continuous.measurable.mul (hml hguB)) (C := C₄ * C₂) (fun x => ?_) hgc fun x hx => ?_
    · rw [abs_mul]; exact mul_le_mul (hC₄ x) (hC₂ x) (abs_nonneg _) ((abs_nonneg _).trans (hC₄ x))
    · rw [hg0 x hx]; ring
  have i3 : Integrable (fun x => lineDeriv ℝ a x u ^ 2 * g x ^ 2) := by
    refine integrable_of_bdd_supp (((hml ha).pow_const 2).mul (hg.continuous.measurable.pow_const 2)) (C := C₃ ^ 2 * C₅ ^ 2)
      (fun x => ?_) hgc fun x hx => ?_
    · rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hC₃ x) 2) (pow_le_pow_left₀ (abs_nonneg _) (hC₅ x) 2)
        (by positivity) (by positivity)
    · rw [hg0 x hx]; ring
  refine ⟨i1, i2, i3, ?_⟩
  -- the integration by parts
  have key := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) haag.1.choose_spec hguB.1.choose_spec hguc u
  have hneg : ∀ x, lineDeriv ℝ gu x (-u) * (a x ^ 2 * g x) = -(a x ^ 2 * g x * lineDeriv ℝ gu x u) := by
    intro x
    rw [lineDeriv_neg]; ring
  simp_rw [hneg] at key
  rw [integral_neg] at key
  -- the pointwise identity
  have hpt : ∀ᵐ x, lineDeriv ℝ (fun y => a y * g y) x u ^ 2
      = lineDeriv ℝ a x u ^ 2 * g x ^ 2 + lineDeriv ℝ (fun y => a y ^ 2 * g y) x u * gu x := by
    filter_upwards [ha.1.choose_spec.ae_differentiableAt (μ := volume)] with x hx
    have h1 : HasDerivAt (fun t : ℝ => a (x + t • u)) (lineDeriv ℝ a x u) 0 := hx.lineDifferentiableAt.hasLineDerivAt
    have h2 : HasDerivAt (fun t : ℝ => g (x + t • u)) (gu x) 0 :=
      ((hg.differentiable (by norm_num)) x).lineDifferentiableAt.hasLineDerivAt
    have h3 : lineDeriv ℝ (fun y => a y * g y) x u = lineDeriv ℝ a x u * g x + a x * gu x := by
      have := (h1.mul h2).deriv
      simp only [zero_smul, add_zero] at this
      exact this
    have h4 : lineDeriv ℝ (fun y => a y ^ 2 * g y) x u = 2 * a x * lineDeriv ℝ a x u * g x + a x ^ 2 * gu x := by
      have := ((h1.pow 2).mul h2).deriv
      simp only [zero_smul, add_zero, Pi.pow_apply] at this
      refine (Eq.trans ?_ this).trans ?_
      · rfl
      · ring
    rw [h3, h4]; ring
  have i4 : Integrable (fun x => lineDeriv ℝ (fun y => a y ^ 2 * g y) x u * gu x) := by
    refine (i1.sub i3).congr ?_
    filter_upwards [hpt] with x hx
    simp only [Pi.sub_apply]
    rw [hx]; ring
  rw [integral_congr_ae hpt, integral_add i3 i4, key]
  ring

/-- **Integration by parts**: `∫ |∇(a g)|² + ∫ a² g Δg = ∫ |∇a|² g²`, in `ℝ≥0∞`. Here `F` is any function which
coincides with `a g` almost everywhere. -/
theorem weiz_ibp {F : X d → ℝ} (hF : ∀ c, (trFlow d (coord c)).Reg F) (hFe : F =ᵐ[volume] fun x => a x * g x) :
    weiz F + ∫⁻ x, ENNReal.ofReal (a x ^ 2 * g x * Δ g x)
      = (∫⁻ x, gradSq a x * ENNReal.ofReal (g x ^ 2)) + ∫⁻ x, ENNReal.ofReal (-(a x ^ 2 * g x * Δ g x)) := by
  have hgB : BL g := by
    obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg.continuous
    exact ⟨hg.lipschitzWith_of_hasCompactSupport hgc (by norm_num), C, fun x => hC x⟩
  have hag : BL fun y => a y * g y := ha.mul hgB
  have h1 := fun c : Fin d => (ibp_one hg hgc ha (coord c)).1
  have h2 := fun c : Fin d => (ibp_one hg hgc ha (coord c)).2.1
  have h3 := fun c : Fin d => (ibp_one hg hgc ha (coord c)).2.2.1
  have h4 := fun c : Fin d => (ibp_one hg hgc ha (coord c)).2.2.2
  have e1 : weiz F = ∑ c : Fin d, ENNReal.ofReal (∫ x, lineDeriv ℝ (fun y => a y * g y) x (coord c) ^ 2) := by
    unfold weiz
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← (hF c).lintegral_deriv, ofReal_integral_eq_lintegral_ofReal (h1 c) (Eventually.of_forall fun x => sq_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [deriv_eq_lineDeriv (hF c) hFe ((hag.1.choose_spec.ae_differentiableAt (μ := volume)).mono
      fun x hx => hx.lineDifferentiableAt)] with x hx
    rw [hx, Flow.enorm_real_sq]
  have e2 : ∫⁻ x, gradSq a x * ENNReal.ofReal (g x ^ 2)
      = ∑ c : Fin d, ENNReal.ofReal (∫ x, lineDeriv ℝ a x (coord c) ^ 2 * g x ^ 2) := by
    unfold gradSq
    simp only [Finset.sum_mul]
    have hmc : ∀ c : Fin d, Measurable fun x => ‖lineDeriv ℝ a x (coord c)‖ₑ ^ 2 * ENNReal.ofReal (g x ^ 2) := fun c =>
      ((measurable_lineDeriv ha.continuous).eNorm.pow_const 2).mul ((hg.continuous.measurable.pow_const 2).ennreal_ofReal)
    rw [lintegral_finsetSum _ fun c _ => hmc c]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (h3 c) (Eventually.of_forall fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [Flow.enorm_real_sq, ENNReal.ofReal_mul (sq_nonneg _)]
  have e3 : (fun x => a x ^ 2 * g x * Δ g x)
      = fun x => ∑ c : Fin d, a x ^ 2 * g x * lineDeriv ℝ (fun y => lineDeriv ℝ g y (coord c)) x (coord c) := by
    ext1 x; rw [laplacian_eq_sum hg, Finset.mul_sum]
  have hB : Integrable fun x => a x ^ 2 * g x * Δ g x := by
    rw [e3]; exact integrable_finsetSum _ fun c _ => h2 c
  have hBi : ∫ x, a x ^ 2 * g x * Δ g x
      = ∑ c : Fin d, ∫ x, a x ^ 2 * g x * lineDeriv ℝ (fun y => lineDeriv ℝ g y (coord c)) x (coord c) := by
    rw [e3]; exact integral_finsetSum _ fun c _ => h2 c
  have hsum : (∑ c : Fin d, ∫ x, lineDeriv ℝ (fun y => a y * g y) x (coord c) ^ 2) + ∫ x, a x ^ 2 * g x * Δ g x
      = ∑ c : Fin d, ∫ x, lineDeriv ℝ a x (coord c) ^ 2 * g x ^ 2 := by
    rw [hBi, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => h4 c
  have hP : ∫⁻ x, ENNReal.ofReal (a x ^ 2 * g x * Δ g x) ≠ ∞ := hB.lintegral_lt_top.ne
  have hN : ∫⁻ x, ENNReal.ofReal (-(a x ^ 2 * g x * Δ g x)) ≠ ∞ := hB.neg.lintegral_lt_top.ne
  have hI := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hB
  rw [e1, e2, ← ENNReal.ofReal_sum_of_nonneg fun c _ => integral_nonneg fun x => sq_nonneg _,
    ← ENNReal.ofReal_sum_of_nonneg fun c _ => integral_nonneg fun x => by positivity, ← ENNReal.ofReal_toReal hP,
    ← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_add (Finset.sum_nonneg fun c _ => integral_nonneg fun x => sq_nonneg _)
      ENNReal.toReal_nonneg, ← ENNReal.ofReal_add (Finset.sum_nonneg fun c _ => integral_nonneg fun x => by positivity)
      ENNReal.toReal_nonneg]
  congr 1
  linarith

end ibp

end GCOT
