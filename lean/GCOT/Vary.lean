import GCOT.Multipliers
import GCOT.ExcPieces

/-!
# Varying an optimal component with the multiplier `√(1 + t Φ)`

Let `Φ = ∑ₐ H⁺ₐ² - ∑ₐ H⁻ₐ²` be a symmetric function. If the kinetic energies, the gradient terms, the masses and the
densities of the families `H⁺ψ` and `H⁻ψ` coincide, then the interaction energies coincide as well.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q n : ℕ} {s : Stat} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The interaction of `n` particles. -/
noncomputable def costF (w : X d → ℝ≥0∞) (z : Fin n → Pt d q) : ℝ≥0∞ := ∑ j, ∑ k ∈ Finset.Ioi j, w ((z j).1 - (z k).1)

/-- The sum of the expectations of `O` in the states `H_a ψ`. -/
noncomputable def famEx (C : Comp d q s n) (H : A → (Fin n → X d) → ℝ) (O : (Fin n → Pt d q) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ a, C.ex fun z => ENNReal.ofReal (H a (pos z) ^ 2) * O z

/-- The hypotheses on the two families. -/
structure Balanced (C : Comp d q s n) (H H' : A → (Fin n → X d) → ℝ) : Prop where
  bl : ∀ a, BL (H a)
  bl' : ∀ a, BL (H' a)
  sym : ∀ (π : Equiv.Perm (Fin n)) x, ∑ a, H a (x ∘ π) ^ 2 - ∑ a, H' a (x ∘ π) ^ 2 = ∑ a, H a x ^ 2 - ∑ a, H' a x ^ 2
  kin : ∑ a, kin C.μ (fun z => (H a (pos z.2) : ℂ) * C.ψ z) = ∑ a, kin C.μ fun z => (H' a (pos z.2) : ℂ) * C.ψ z
  grad : ∑ a, expect C.μ C.ψ (fun z => gradSqP (H a) (pos z)) = ∑ a, expect C.μ C.ψ fun z => gradSqP (H' a) (pos z)
  mass : famEx C H 1 = famEx C H' 1
  dens : ∀ S, MeasurableSet S → famEx C H (oneSum (S.indicator 1) Finset.univ) = famEx C H' (oneSum (S.indicator 1) Finset.univ)

lemma Balanced.symm' {C : Comp d q s n} {H H' : A → (Fin n → X d) → ℝ} (h : Balanced C H H') : Balanced C H' H where
  bl := h.bl'
  bl' := h.bl
  sym := fun π x => by linarith [h.sym π x]
  kin := h.kin.symm
  grad := h.grad.symm
  mass := h.mass.symm
  dens := fun S hS => (h.dens S hS).symm

lemma expect_gradSqP_le (C : Comp d q s n) {u : (Fin n → X d) → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (h : ∀ (x : Fin n → X d) (i : Fin n) (v : X d), |u (x + Pi.single i v) - u x| ≤ L * ‖v‖) :
    expect C.μ C.ψ (fun z => gradSqP u (pos z)) ≤ ENNReal.ofReal (L ^ 2) * ((n * d : ℕ) * C.trace) := by
  have h1 : expect C.μ C.ψ (fun z => gradSqP u (pos z)) ≤ (n * d : ℕ) * ENNReal.ofReal (L ^ 2) * C.trace := by
    unfold expect Comp.trace mass
    rw [← lintegral_const_mul _ C.measurable_sq]
    refine lintegral_mono fun z => ?_
    gcongr
    unfold gradSqP
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ =>
      enorm_lineDeriv_le hL0 h (pos z.2) i c).trans (le_of_eq ?_)
    simp [mul_assoc]
  refine h1.trans (le_of_eq (by ring))

lemma lip_single {u : (Fin n → X d) → ℝ} {L : ℝ≥0} (h : LipschitzWith L u) (x : Fin n → X d) (i : Fin n) (v : X d) :
    |u (x + Pi.single i v) - u x| ≤ L * ‖v‖ := by
  have h1 := h.dist_le_mul (x + Pi.single i v) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, Pi.norm_single] at h1
  exact h1

lemma kin_ne_top_of_bl (C : Comp d q s n) (hk : C.kinetic ≠ ∞) {u : (Fin n → X d) → ℝ} (hu : BL u) :
    kin C.μ (fun z => (u (pos z.2) : ℂ) * C.ψ z) ≠ ∞ := by
  refine ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun c _ => ?_
  have h1 : ((partFlow d q (Fin n) i (coord c)).prodRight C.μ).Reg C.ψ :=
    ⟨C.meas, C.fin, fun h => hk (ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ _, ENNReal.sum_eq_top.2 ⟨c, Finset.mem_univ _, h⟩⟩)⟩
  have h2 := (hu.reg C.μ i c h1).en
  simp only [Complex.real_smul] at h2
  exact h2

/-- The algebra of the expectations: from an identity between the squares of the multipliers. -/
lemma famEx_identity (C : Comp d q s n) {H H' : A → (Fin n → X d) → ℝ} (hH : ∀ a, BL (H a)) (hH' : ∀ a, BL (H' a))
    {F : (Fin n → X d) → ℝ} (hF : BL F) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x, F x ^ 2 + t * ∑ a, H' a x ^ 2 = 1 + t * ∑ a, H a x ^ 2) {O : (Fin n → Pt d q) → ℝ≥0∞} (hO : Measurable O) :
    C.ex (fun z => ENNReal.ofReal (F (pos z) ^ 2) * O z) + ENNReal.ofReal t * famEx C H' O
      = C.ex O + ENNReal.ofReal t * famEx C H O := by
  have hm : ∀ {u : (Fin n → X d) → ℝ}, BL u → Measurable fun z : Fin n → Pt d q => ENNReal.ofReal (u (pos z) ^ 2) * O z :=
    fun hu => (((hu.continuous.measurable.comp measurable_pos).pow_const 2).ennreal_ofReal).fun_mul hO
  have e : ∀ {K : A → (Fin n → X d) → ℝ}, (∀ a, BL (K a)) → famEx C K O
      = C.ex fun z => (∑ a, ENNReal.ofReal (K a (pos z) ^ 2)) * O z := fun hK => by
    unfold famEx
    refine (expect_sum C.μ C.meas fun a => hm (hK a)).symm.trans ?_
    show expect _ _ _ = expect _ _ _
    congr 1; ext1 z; rw [Finset.sum_mul]
  rw [e hH, e hH']
  have hms : ∀ {K : A → (Fin n → X d) → ℝ}, (∀ a, BL (K a)) → Measurable fun z : Fin n → Pt d q =>
      (∑ a, ENNReal.ofReal (K a (pos z) ^ 2)) * O z := fun hK =>
    (Finset.measurable_fun_sum _ fun a _ =>
      (((hK a).continuous.measurable.comp measurable_pos).pow_const 2).ennreal_ofReal).fun_mul hO
  unfold Comp.ex
  rw [← expect_const_mul _ ENNReal.ofReal_ne_top, ← expect_const_mul _ ENNReal.ofReal_ne_top,
    ← expect_add _ C.meas (hm hF), ← expect_add _ C.meas hO]
  congr 1; ext1 z
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  have e2 : ENNReal.ofReal (F (pos z) ^ 2) + ENNReal.ofReal t * ∑ a, ENNReal.ofReal (H' a (pos z) ^ 2)
      = 1 + ENNReal.ofReal t * ∑ a, ENNReal.ofReal (H a (pos z) ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => sq_nonneg _, ← ENNReal.ofReal_sum_of_nonneg fun a _ => sq_nonneg _,
      ← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg ht (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg ht (Finset.sum_nonneg fun _ _ => sq_nonneg _)), h]
  rw [e2, add_mul, one_mul]

lemma famEx_ne_top (C : Comp d q s n) {H : A → (Fin n → X d) → ℝ} (hH : ∀ a, BL (H a)) {O : (Fin n → Pt d q) → ℝ≥0∞}
    (hf : C.ex O ≠ ∞) : famEx C H O ≠ ∞ := by
  refine ENNReal.sum_ne_top.2 fun a _ => ?_
  obtain ⟨M, hM⟩ := (hH a).2
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (M ^ 2) * C.ex O) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) ?_
  unfold Comp.ex
  rw [← expect_const_mul _ ENNReal.ofReal_ne_top]
  unfold expect
  refine lintegral_mono fun z => ?_
  have h1 : ENNReal.ofReal (H a (pos z.2) ^ 2) ≤ ENNReal.ofReal (M ^ 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (H a (pos z.2))]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
  show ENNReal.ofReal (H a (pos z.2) ^ 2) * O z.2 * ‖C.ψ z‖ₑ ^ 2 ≤ ENNReal.ofReal (M ^ 2) * O z.2 * ‖C.ψ z‖ₑ ^ 2
  gcongr

/-- **The first variation** with the multipliers `√(1 + t Φ)`. -/
theorem GC.IsMinimizer.vary_le {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ : GC d q s}
    (h : Γ.IsMinimizer ħ w) {H H' : A → (Fin n → X d) → ℝ} (hb : Balanced (Γ n) H H') :
    famEx (Γ n) H' (costF w) ≤ famEx (Γ n) H (costF w) := by
  classical
  set C := Γ n with hC
  have hk : C.kinetic ≠ ∞ :=
    ne_top_of_le_ne_top (h.kinetic_ne_top hħ) (le_tsum (fun n => (Γ n).kinetic) n)
  have hcm : Measurable (costF (n := n) (q := q) w) := Comp.measurable_cost hw
  have hcost : C.ex (costF w) = C.cost w := rfl
  have hcf : C.ex (costF w) ≠ ∞ := by
    rw [hcost]
    refine ne_top_of_le_ne_top (h.comp_energy_ne_top n) ?_
    unfold Comp.energy; exact le_add_self
  obtain ⟨L₁, M₁, hL₁, hM₁⟩ := BL.uniform hb.bl
  obtain ⟨L₂, M₂, hL₂, hM₂⟩ := BL.uniform hb.bl'
  set Φ : (Fin n → X d) → ℝ := fun x => ∑ a, H a x ^ 2 - ∑ a, H' a x ^ 2 with hΦ
  have hΦb : BL Φ := by
    have h1 : BL fun x => ∑ a, H a x ^ 2 := BL.sum _ fun a => (hb.bl a).pow 2
    have h2 : BL fun x => (-1) * ∑ a, H' a x ^ 2 := (BL.sum _ fun a => (hb.bl' a).pow 2).const_mul (-1)
    exact (h1.add h2).congr' fun x => by rw [hΦ]; ring
  obtain ⟨⟨L, hL⟩, M, hM⟩ := hΦb
  set B₁ : ℝ := Fintype.card A * M₁ ^ 2 with hB₁
  have hS1 : ∀ x, ∑ a, H a x ^ 2 ≤ B₁ := fun x => by
    calc _ ≤ ∑ _a : A, M₁ ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₁ a x) 2
      _ = _ := by simp [hB₁]
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hMa : 0 ≤ |M| := abs_nonneg _
  set E := ENNReal.ofReal (ħ ^ 2) with hE
  set K := E * (ENNReal.ofReal (L ^ 2 : ℝ) * ((n * d : ℕ) * C.trace)) with hK
  have hKf : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) C.trace_ne_top))
  set t₀ : ℝ := (2 * (|M| + 1))⁻¹ with ht₀
  have ht₀p : 0 < t₀ := by positivity
  refine le_of_small hKf ht₀p fun t ht htt => ?_
  have htM : ∀ x, 1 / 2 ≤ 1 + t * Φ x := fun x => by
    have h1 : |t * Φ x| ≤ t₀ * (|M| + 1) := by
      rw [abs_mul, abs_of_pos ht]
      exact mul_le_mul htt ((hM x).trans ((le_abs_self M).trans (by linarith))) (abs_nonneg _) ht₀p.le
    have h2 : t₀ * (|M| + 1) = 1 / 2 := by rw [ht₀]; field_simp
    have h3 := neg_abs_le (t * Φ x)
    linarith
  set F : (Fin n → X d) → ℝ := fun x => √(1 + t * Φ x) with hF
  set G : (Fin n → X d) → ℝ := fun x => √(1 + t * ∑ a, H a x ^ 2) with hG
  have hF2 : ∀ x, F x ^ 2 = 1 + t * Φ x := fun x => Real.sq_sqrt (by linarith [htM x])
  have hG0 : ∀ x, 1 ≤ 1 + t * ∑ a, H a x ^ 2 := fun x => by
    have := mul_nonneg ht.le (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg (H a x))
    linarith
  have hG2 : ∀ x, G x ^ 2 = 1 + t * ∑ a, H a x ^ 2 := fun x => Real.sq_sqrt (by linarith [hG0 x])
  have hFbl : BL F := BL.sqrt ((BL.const 1).add (BL.const_mul t ⟨⟨L, hL⟩, M, hM⟩)) htM
  have hGbl : BL G := BL.sqrt ((BL.const 1).add (BL.const_mul t (BL.sum _ fun a => (hb.bl a).pow 2)))
    fun x => by linarith [hG0 x]
  -- the gradient of `F`
  have hgF : expect C.μ C.ψ (fun z => gradSqP F (pos z))
      ≤ ENNReal.ofReal t * (ENNReal.ofReal t * (ENNReal.ofReal (L ^ 2 : ℝ) * ((n * d : ℕ) * C.trace))) := by
    refine (expect_gradSqP_le C (u := F) (L := t * L) (by positivity) fun x i v => ?_).trans (le_of_eq ?_)
    · refine (abs_sqrt_sub_le (htM _) (htM _)).trans ?_
      rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos ht, mul_assoc]
      exact mul_le_mul_of_nonneg_left (lip_single hL x i v) ht.le
    · rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), pow_two t, ENNReal.ofReal_mul ht.le]; ring
  -- the two polarization identities
  have htn : ∀ a : Option A, 0 ≤ (a.elim 1 fun _ => t : ℝ) := by
    rintro (_ | a)
    · exact zero_le_one
    · exact ht.le
  have p1 := kin_polarize C hk (B := Option A) (p := fun a => a.elim 1 fun _ => t) htn
    (H := fun a => a.elim (fun _ => 1) H) (G := G) (by
      rintro (_ | a)
      · exact BL.const 1
      · exact hb.bl a) hGbl (fun x => by rw [Fintype.sum_option, hG2, Finset.mul_sum]; simp)
  have p2 := kin_polarize C hk (B := Option A) (p := fun a => a.elim 1 fun _ => t) htn
    (H := fun a => a.elim F H') (G := G) (by
      rintro (_ | a)
      · exact hFbl
      · exact hb.bl' a) hGbl (fun x => by
        rw [Fintype.sum_option, hG2, hΦ] at *
        simp only [Option.elim, one_mul]
        rw [hF2 x, ← Finset.mul_sum, hΦ]; ring)
  simp only [Fintype.sum_option, Option.elim, gradSqP_const, expect_zero, mul_zero, zero_add, Complex.ofReal_one, one_mul,
    ← Finset.mul_sum, ENNReal.ofReal_one] at p1 p2
  rw [hb.kin, hb.grad] at p1
  set T := ENNReal.ofReal t with hT
  have hT0 : T ≠ 0 := by rw [hT, Ne, ENNReal.ofReal_eq_zero, not_le]; exact ht
  have hTt : T ≠ ∞ := ENNReal.ofReal_ne_top
  set Sk := ∑ a, kin C.μ fun z => (H' a (pos z.2) : ℂ) * C.ψ z
  set Sg := ∑ a, expect C.μ C.ψ fun z => gradSqP (H' a) (pos z)
  set kG := kin C.μ fun z => (G (pos z.2) : ℂ) * C.ψ z
  set kF := kin C.μ fun z => (F (pos z.2) : ℂ) * C.ψ z
  set gG := expect C.μ C.ψ fun z => gradSqP G (pos z)
  set gF := expect C.μ C.ψ fun z => gradSqP F (pos z)
  have hgGf : gG ≠ ∞ := by
    obtain ⟨⟨L', hL'⟩, -⟩ := hGbl
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) C.trace_ne_top))
      (expect_gradSqP_le C L'.coe_nonneg fun x i v => lip_single hL' x i v)
  have hSkf : Sk ≠ ∞ := ENNReal.sum_ne_top.2 fun a _ => kin_ne_top_of_bl C hk (hb.bl' a)
  have hkF : kF = C.kinetic + gF := by
    refine (ENNReal.add_left_inj (a := T * Sk + gG) (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hTt hSkf, hgGf⟩)).1 ?_
    have p1' : C.kinetic + T * Sk + gG = kG + T * Sg := p1
    calc kF + (T * Sk + gG) = kF + T * Sk + gG := by ring
      _ = kG + (gF + T * Sg) := p2
      _ = (kG + T * Sg) + gF := by ring
      _ = _ := by rw [← p1']; ring
  -- the new component
  have hFsym : ∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x := fun π x => by
    simp only [hF, hΦ]; rw [hb.sym π x]
  obtain ⟨MF, hMF⟩ := hFbl.2
  have hfam : MultFam (A := Unit) fun _ x => ((F x : ℝ) : ℂ) :=
    ⟨fun _ => Complex.measurable_ofReal.comp hFbl.continuous.measurable, fun _ π x => by rw [hFsym],
      MF, fun _ x => by rw [Complex.norm_real]; exact hMF x⟩
  set D := C.mult hfam with hD
  have hDex : ∀ O : (Fin n → Pt d q) → ℝ≥0∞, Measurable O →
      D.ex O = C.ex fun z => ENNReal.ofReal (F (pos z) ^ 2) * O z := fun O hO => by
    rw [hD, C.ex_mult hfam hO]
    congr 1; ext1 z
    simp [sq_abs]
  have hid : ∀ O : (Fin n → Pt d q) → ℝ≥0∞, Measurable O → D.ex O + T * famEx C H' O = C.ex O + T * famEx C H O :=
    fun O hO => by
      rw [hDex O hO]
      exact famEx_identity C hb.bl hb.bl' hFbl ht.le (fun x => by rw [hF2, hΦ]; ring) hO
  have hDk : D.kinetic = kF := by
    rw [hD, C.kinetic_mult hfam]; simp [kF]
  have hcancel : ∀ O : (Fin n → Pt d q) → ℝ≥0∞, Measurable O → C.ex O ≠ ∞ → famEx C H O = famEx C H' O → D.ex O = C.ex O := by
    intro O hO hf he
    have h1 := hid O hO
    rw [he] at h1
    exact (ENNReal.add_left_inj (ENNReal.mul_ne_top hTt (famEx_ne_top C hb.bl' hf))).1 h1
  have hDt : D.trace = C.trace := by
    rw [Comp.trace_eq_ex, Comp.trace_eq_ex]
    exact hcancel 1 measurable_one (by rw [← Comp.trace_eq_ex]; exact C.trace_ne_top) hb.mass
  have hDd : D.dens = C.dens := by
    refine Measure.ext fun S hS => ?_
    have hSm : Measurable (S.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hS
    rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS, Comp.lintegral_dens _ hSm, Comp.lintegral_dens _ hSm]
    refine hcancel _ (measurable_oneSum hSm _) ?_ (hb.dens S hS)
    rw [← Comp.lintegral_dens _ hSm, lintegral_indicator_one hS]
    refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ S))
    rw [Comp.dens_univ]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) C.trace_ne_top
  -- minimality
  have hsum1 : ∀ g : ℕ → ℝ≥0∞, ∑' k, ((if k = n then 1 else 0 : ℝ≥0) : ℝ≥0∞) * g k = g n := fun g => by
    rw [tsum_eq_single n fun k hk => by simp [hk]]; simp
  have key := h.replace_family hw (A := Unit) (fun _ => n) (fun _ => D) (e := fun k => if k = n then 1 else 0) (M := 1)
    (fun k => by split_ifs <;> simp) (by rw [hsum1 fun k => (Γ k).trace]; simpa using hDt)
    (fun φ hφ => by rw [hsum1 fun k => ∫⁻ x, φ x ∂(Γ k).dens]; simp [hDd, hC])
  rw [hsum1 fun k => (Γ k).energy ħ w] at key
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at key
  have e1 : D.energy ħ w = E * (C.kinetic + gF) + D.ex (costF w) := by
    rw [← hkF, ← hDk]; rfl
  have e2 : C.energy ħ w = E * C.kinetic + C.ex (costF w) := rfl
  have key2 : E * C.kinetic + C.ex (costF w) ≤ E * (C.kinetic + gF) + D.ex (costF w) := by
    rw [← e1, ← e2]; exact key
  have hfin : E * C.kinetic + C.ex (costF w) ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk, hcf⟩
  have key3 : E * C.kinetic + C.ex (costF w) + T * famEx C H' (costF w)
      ≤ E * C.kinetic + C.ex (costF w) + T * (famEx C H (costF w) + T * K) := by
    calc _ ≤ E * (C.kinetic + gF) + D.ex (costF w) + T * famEx C H' (costF w) := add_le_add key2 le_rfl
      _ = E * C.kinetic + E * gF + (D.ex (costF w) + T * famEx C H' (costF w)) := by ring
      _ = E * C.kinetic + E * gF + (C.ex (costF w) + T * famEx C H (costF w)) := by rw [hid _ hcm]
      _ ≤ E * C.kinetic + E * (T * (T * (ENNReal.ofReal (L ^ 2 : ℝ) * ((n * d : ℕ) * C.trace))))
            + (C.ex (costF w) + T * famEx C H (costF w)) := by gcongr
      _ = _ := by rw [hK]; ring
  have key4 := (ENNReal.add_le_add_iff_left hfin).1 key3
  exact (ENNReal.mul_le_mul_iff_right hT0 hTt).1 key4

theorem GC.IsMinimizer.vary_eq {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ : GC d q s}
    (h : Γ.IsMinimizer ħ w) {H H' : A → (Fin n → X d) → ℝ} (hb : Balanced (Γ n) H H') :
    famEx (Γ n) H (costF w) = famEx (Γ n) H' (costF w) :=
  le_antisymm (h.vary_le hħ hw hb.symm') (h.vary_le hħ hw hb)

end GCOT
