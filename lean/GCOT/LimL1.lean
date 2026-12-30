import GCOT.CompLim
import GCOT.CompWeiz
import GCOT.Transfer

/-!
# Convergence of the probability densities

If the components `C_k` converge to `B` in the sense of `Comp.Lim`, then the probability densities of the positions converge in `L¹`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

variable {d q n : ℕ} {s : Stat}

/-- Young's inequality for the squares of the norms. -/
lemma enorm_sq_le_young {E : Type*} [NormedAddCommGroup E] (a b : E) {δ : ℝ} (hδ : 0 < δ) :
    ‖a‖ₑ ^ 2 ≤ ENNReal.ofReal (1 + δ) * ‖b‖ₑ ^ 2 + ENNReal.ofReal (1 + δ⁻¹) * ‖a - b‖ₑ ^ 2 := by
  simp only [Flow.enorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_trans ?_ (young_sq ‖b‖ ‖a - b‖ hδ)
  have h1 : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
    have := norm_add_le b (a - b)
    simpa using this
  gcongr

/-- The averages of two wave functions which are close to each other. -/
lemma weight_close {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {u v : Z → ℂ} (hu : Measurable u) (hv : Measurable v)
    (h1 : ∫⁻ z, ‖v z‖ₑ ^ 2 ∂m ≤ 1) {δ : ℝ} (hδ : 0 < δ) {F : Z → ℝ≥0∞} (hF : Measurable F) (hF1 : ∀ z, F z ≤ 1) :
    ∫⁻ z, F z * ‖u z‖ₑ ^ 2 ∂m ≤ ∫⁻ z, F z * ‖v z‖ₑ ^ 2 ∂m + (ENNReal.ofReal δ + ENNReal.ofReal (1 + δ⁻¹) * ∫⁻ z, ‖u z - v z‖ₑ ^ 2 ∂m) := by
  have hm1 : Measurable fun z => ‖v z‖ₑ ^ 2 := hv.eNorm.pow_const 2
  have hm2 : Measurable fun z => ‖u z - v z‖ₑ ^ 2 := (hu.sub hv).eNorm.pow_const 2
  have h2 : ∀ z, F z * ‖u z‖ₑ ^ 2 ≤ F z * ‖v z‖ₑ ^ 2 + (ENNReal.ofReal δ * ‖v z‖ₑ ^ 2 + ENNReal.ofReal (1 + δ⁻¹) * ‖u z - v z‖ₑ ^ 2) := fun z => by
    have h3 := enorm_sq_le_young (u z) (v z) hδ
    rw [ENNReal.ofReal_add zero_le_one hδ.le, ENNReal.ofReal_one, add_mul, one_mul] at h3
    calc F z * ‖u z‖ₑ ^ 2 ≤ F z * (‖v z‖ₑ ^ 2 + ENNReal.ofReal δ * ‖v z‖ₑ ^ 2 + ENNReal.ofReal (1 + δ⁻¹) * ‖u z - v z‖ₑ ^ 2) := by gcongr
      _ = F z * ‖v z‖ₑ ^ 2 + F z * (ENNReal.ofReal δ * ‖v z‖ₑ ^ 2 + ENNReal.ofReal (1 + δ⁻¹) * ‖u z - v z‖ₑ ^ 2) := by ring
      _ ≤ F z * ‖v z‖ₑ ^ 2 + 1 * (ENNReal.ofReal δ * ‖v z‖ₑ ^ 2 + ENNReal.ofReal (1 + δ⁻¹) * ‖u z - v z‖ₑ ^ 2) := by gcongr; exact hF1 z
      _ = _ := by rw [one_mul]
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_add_left (hF.fun_mul hm1), lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1, lintegral_const_mul _ hm2]
  gcongr
  exact mul_le_of_le_one_right' h1

section lim

variable {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {T : ℝ≥0∞} (hT : T ≠ ∞) {C : ℕ → Comp d q s n} {B : Comp d q s n}
  (hC : ∀ k, (C k).Bdd ρ T) (h : Comp.Lim C B)
include hρ hT hC h

/-- The laws converge in total variation. -/
theorem Comp.Lim.tv {η : ℝ≥0∞} (hη : 0 < η) : ∀ᶠ k in atTop, ∀ F : (Fin n → Pt d q) → ℝ≥0∞, Measurable F → (∀ z, F z ≤ 1) →
    (C k).ex F ≤ B.ex F + η ∧ B.ex F ≤ (C k).ex F + η := by
  have htr : B.trace ≤ 1 := by
    have h1 := h.ex hρ hT hC (F := 1) measurable_one ENNReal.one_ne_top fun _ => le_rfl
    refine le_of_tendsto' ((Comp.trace_eq_ex B) ▸ h1) fun k => ?_
    rw [← Comp.trace_eq_ex]; exact (hC k).tr
  obtain ⟨v, hv, hs, hf, rfl, hl⟩ := h
  have hv1 : ∫⁻ z, ‖v z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) ≤ 1 := htr
  have hu1 : ∀ k, ∫⁻ z, ‖(C k).rψ z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) ≤ 1 := fun k => by
    have h1 := (hC k).ex_red hρ hT (F := 1) measurable_one
    have h2 : (C k).red.ex 1 ≤ 1 := by rw [h1, ← Comp.trace_eq_ex]; exact (hC k).tr
    rw [← Comp.trace_eq_ex] at h2
    exact h2
  -- the choice of `δ`
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ η / 2 := by
    by_cases ht : η = ∞
    · exact ⟨1, one_pos, by rw [ht, ENNReal.top_div_of_ne_top (by norm_num)]; exact le_top⟩
    · refine ⟨(η / 2).toReal, ENNReal.toReal_pos (ENNReal.half_pos hη.ne').ne' (ENNReal.div_ne_top ht (by norm_num)), ?_⟩
      rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top ht (by norm_num))]
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + δ⁻¹)) hl (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h2
  filter_upwards [(tendsto_order.1 h2).2 (η / 2) (ENNReal.half_pos hη.ne')] with k hk F hF hF1
  have hF' : Measurable fun p : ℕ × (Fin n → Pt d q) => F p.2 := hF.comp measurable_snd
  have e1 : (C k).ex F = ∫⁻ z, F z.2 * ‖(C k).rψ z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) := ((hC k).ex_red hρ hT hF).symm
  have e2 : (Comp.ofN v hv hs hf).ex F = ∫⁻ z, F z.2 * ‖v z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) := rfl
  have e3 : ENNReal.ofReal δ + ENNReal.ofReal (1 + δ⁻¹) * ∫⁻ z, ‖(C k).rψ z - v z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) ≤ η :=
    (add_le_add hδ hk.le).trans (ENNReal.add_halves η).le
  have e4 : ∫⁻ z, ‖v z - (C k).rψ z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) = ∫⁻ z, ‖(C k).rψ z - v z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) :=
    lintegral_congr fun z => by rw [← eNorm_neg, neg_sub]
  rw [e1, e2]
  constructor
  · exact (weight_close (C k).rψ_meas hv hv1 hδ0 hF' fun z => hF1 _).trans (add_le_add_right e3 _)
  · refine (weight_close hv (C k).rψ_meas (hu1 k) hδ0 hF' fun z => hF1 _).trans (add_le_add_right ?_ _)
    rw [e4]; exact e3

end lim

/-! ### Densities -/

/-- The probability density `P_{Γ_n}`. -/
noncomputable def Comp.posDens (C : Comp d q s n) (x : Fin n → X d) : ℝ := (C.plaw.rnDeriv volume x).toReal

lemma Comp.lintegral_plaw' (C : Comp d q s n) {F : (Fin n → X d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂C.plaw = C.ex fun z => F (pos z) := by
  unfold Comp.plaw
  have hm : Measurable fun z : Fin n → Pt d q => F (pos z) := hF.comp measurable_pos
  rw [lintegral_map hF measurable_pos, C.lintegral_law hm]

lemma Comp.plaw_ac_vol (C : Comp d q s n) : C.plaw ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have h1 : ∀ᵐ z ∂(confMeas d q (Fin n)), pos z ∉ A := by
    rw [ae_conf]
    intro σ
    exact measure_eq_zero_iff_ae_notMem.1 h0
  rw [← lintegral_indicator_one hA, C.lintegral_plaw' (measurable_one.indicator hA)]
  unfold Comp.ex expect
  have hm : Measurable fun z : C.Ω × (Fin n → Pt d q) => A.indicator (1 : (Fin n → X d) → ℝ≥0∞) (pos z.2) * ‖C.ψ z‖ₑ ^ 2 :=
    ((measurable_one.indicator hA).comp (measurable_pos.comp measurable_snd)).mul C.measurable_sq
  rw [lintegral_eq_zero_iff hm]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h1] with z hz
  show A.indicator (1 : (Fin n → X d) → ℝ≥0∞) (pos z.2) * ‖C.ψ z‖ₑ ^ 2 = 0
  rw [indicator_of_notMem hz, zero_mul]

/-- Measures which are close to each other have densities which are close in `L¹`. -/
lemma lintegral_dens_sub_le {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {p p' : Z → ℝ≥0∞} (hp : Measurable p) (hp' : Measurable p')
    (hf' : ∫⁻ z, p' z ∂m ≠ ∞) {η : ℝ≥0∞} (h : ∀ A, MeasurableSet A → ∫⁻ z in A, p z ∂m ≤ ∫⁻ z in A, p' z ∂m + η) :
    ∫⁻ z, p z - p' z ∂m ≤ η := by
  have hA : MeasurableSet {z | p' z ≤ p z} := measurableSet_le hp' hp
  rw [← lintegral_add_compl _ hA]
  have h1 : ∫⁻ z in {z | p' z ≤ p z}ᶜ, p z - p' z ∂m = 0 := by
    rw [setLIntegral_congr_fun hA.compl (g := fun _ => 0) fun z hz => tsub_eq_zero_of_le (not_le.1 hz).le]
    simp
  rw [h1, add_zero, lintegral_sub hp' (ne_top_of_le_ne_top hf' (setLIntegral_le_lintegral _ _)) ((ae_restrict_iff' hA).2 (ae_of_all _ fun z hz => hz))]
  exact tsub_le_iff_left.2 (h _ hA)

lemma enorm_toReal_sub {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) : ‖a.toReal - b.toReal‖ₑ = (a - b) + (b - a) := by
  rcases le_total a b with h | h
  · rw [tsub_eq_zero_of_le h, zero_add, ← eNorm_neg, neg_sub, ← ENNReal.toReal_sub_of_le h hb, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.sub_ne_top hb)]
  · rw [tsub_eq_zero_of_le h, add_zero, ← ENNReal.toReal_sub_of_le h ha, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.sub_ne_top ha)]

/-- **The probability densities converge in `L¹`.** -/
theorem Comp.Lim.L1 {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {T : ℝ≥0∞} (hT : T ≠ ∞) {C : ℕ → Comp d q s n} {B : Comp d q s n}
    (hC : ∀ k, (C k).Bdd ρ T) (h : Comp.Lim C B) :
    Tendsto (fun k => ∫⁻ x, ‖(C k).posDens x - B.posDens x‖ₑ) atTop (𝓝 0) := by
  have hfin : ∀ D : Comp d q s n, IsFiniteMeasure D.plaw := fun D => ⟨by rw [D.plaw_univ]; exact D.trace_ne_top.lt_top⟩
  have hset : ∀ (D : Comp d q s n) A, MeasurableSet A → ∫⁻ x in A, D.plaw.rnDeriv volume x = D.ex fun z => A.indicator 1 (pos z) := fun D A hA => by
    have := hfin D
    rw [← D.lintegral_plaw' (measurable_one.indicator hA), lintegral_indicator_one hA, Measure.setLIntegral_rnDeriv D.plaw_ac_vol]
  have hint : ∀ D : Comp d q s n, ∫⁻ x, D.plaw.rnDeriv volume x ≠ ∞ := fun D => by
    have := hfin D
    exact (Measure.lintegral_rnDeriv_lt_top _ _).ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  filter_upwards [h.tv hρ hT hC h2] with k hk
  have hF : ∀ A : Set (Fin n → X d), MeasurableSet A → Measurable (fun z : Fin n → Pt d q => A.indicator (1 : (Fin n → X d) → ℝ≥0∞) (pos z)) :=
    fun A hA => (measurable_one.indicator hA).comp measurable_pos
  have hF1 : ∀ (A : Set (Fin n → X d)) (z : Fin n → Pt d q), A.indicator (1 : (Fin n → X d) → ℝ≥0∞) (pos z) ≤ 1 := fun A z =>
    indicator_le_self' (fun _ _ => zero_le) _
  have a1 := lintegral_dens_sub_le (m := volume) (Measure.measurable_rnDeriv (C k).plaw volume) (Measure.measurable_rnDeriv B.plaw volume) (hint B)
    (η := ε / 2) fun A hA => by rw [hset _ A hA, hset _ A hA]; exact (hk _ (hF A hA) (hF1 A)).1
  have a2 := lintegral_dens_sub_le (m := volume) (Measure.measurable_rnDeriv B.plaw volume) (Measure.measurable_rnDeriv (C k).plaw volume) (hint (C k))
    (η := ε / 2) fun A hA => by rw [hset _ A hA, hset _ A hA]; exact (hk _ (hF A hA) (hF1 A)).2
  have hfk := hfin (C k)
  have hfb := hfin B
  calc ∫⁻ x, ‖(C k).posDens x - B.posDens x‖ₑ
      = ∫⁻ x, ((C k).plaw.rnDeriv volume x - B.plaw.rnDeriv volume x) + (B.plaw.rnDeriv volume x - (C k).plaw.rnDeriv volume x) := by
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.rnDeriv_ne_top (C k).plaw volume, Measure.rnDeriv_ne_top B.plaw volume] with x h1 h2
        exact enorm_toReal_sub h1 h2
    _ ≤ ε / 2 + ε / 2 := by
        rw [lintegral_add_left ((Measure.measurable_rnDeriv _ _).fun_sub (Measure.measurable_rnDeriv _ _))]
        exact add_le_add a1 a2
    _ = ε := ENNReal.add_halves ε

end GCOT
