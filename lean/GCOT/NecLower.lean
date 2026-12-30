import GCOT.NecEnergy

/-!
# The lower bound for all the configurations

One more bump `b₀` is added close to the origin. The components with a particle in this bump and at least one other particle have an energy
above the one of the bump alone, because the particles in the bump compensate the attraction `-1/(2|x|)`.
-/

open MeasureTheory Filter Topology Set Laplacian
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d q n : ℕ} {s : Stat}

/-! ### Sums over the pairs -/

/-- The interaction of one particle is less than the total interaction. -/
lemma selfSum_le {M : ℕ} (g : Fin M → Fin M → ℝ≥0∞) (hg : ∀ i j, g i j = g j i) (i : Fin M) :
    ∑ j ∈ Finset.univ.erase i, g i j ≤ ∑ j, ∑ k ∈ Finset.Ioi j, g j k := by
  have h1 : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have h2 : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    rw [Finset.disjoint_left]; intro j hj hj2
    exact absurd (Finset.mem_Iio.1 hj) (not_lt.2 (Finset.mem_Ioi.1 hj2).le)
  rw [h1, Finset.sum_union h2]
  have h3 : i ∉ Finset.Iio i := by simp
  calc ∑ j ∈ Finset.Iio i, g i j + ∑ j ∈ Finset.Ioi i, g i j
      ≤ ∑ j ∈ Finset.Iio i, ∑ k ∈ Finset.Ioi j, g j k + ∑ k ∈ Finset.Ioi i, g i k := by
        gcongr with j hj
        rw [hg i j]
        exact Finset.single_le_sum (f := fun k => g j k) (fun _ _ => zero_le) (Finset.mem_Ioi.2 (Finset.mem_Iio.1 hj))
    _ = ∑ j ∈ insert i (Finset.Iio i), ∑ k ∈ Finset.Ioi j, g j k := by rw [Finset.sum_insert h3, add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-! ### Additivity -/

lemma Comp.eV_split {ħ : ℝ} {v : X d → ℝ} {C C₀ C₁ : Comp d q s n} (hk : C₀.kinetic + C₁.kinetic = C.kinetic) (hl : C.law = C₀.law + C₁.law)
    (hF : C.FinE v) : C.trace = C₀.trace + C₁.trace ∧ C.dens = C₀.dens + C₁.dens ∧ C₀.FinE v ∧ C₁.FinE v ∧ C.eV ħ v = C₀.eV ħ v + C₁.eV ħ v := by
  have h1 : C.dens = C₀.dens + C₁.dens := by
    unfold Comp.dens
    rw [hl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_add _ _ (by fun_prop)]
  have hcm := Comp.measurable_cost (q := q) (n := n) (measurable_coul (d := d))
  have h2 : C.cost coul = C₀.cost coul + C₁.cost coul := by
    unfold Comp.cost
    rw [← C.lintegral_law hcm, hl, lintegral_add_measure, C₀.lintegral_law hcm, C₁.lintegral_law hcm]
  have hk' := hF.kin
  have hc' := hF.cost
  rw [← hk, ENNReal.add_ne_top] at hk'
  rw [h2, ENNReal.add_ne_top] at hc'
  have hp := hF.pot
  rw [h1, integrable_add_measure] at hp
  refine ⟨by rw [C.trace_eq_law, hl, C₀.trace_eq_law, C₁.trace_eq_law]; rfl, h1, ⟨hk'.1, hc'.1, hp.1⟩, ⟨hk'.2, hc'.2, hp.2⟩, ?_⟩
  unfold Comp.eV
  rw [← hk, h2, h1, integral_add_measure hp.1 hp.2, ENNReal.toReal_add hk'.1 hk'.2, ENNReal.toReal_add hc'.1 hc'.2]
  ring

lemma Comp.dens_of_trace (C : Comp d q s n) (h : C.trace = 0) : C.dens = 0 := by
  have := C.dens_univ; rw [h, mul_zero] at this; exact Measure.measure_univ_eq_zero.1 this

/-! ### The bump -/

/-- A bump close to the origin. -/
structure NecBump (d : ℕ) (b₀ : X d → ℝ) (δ : ℝ) : Prop where
  hδ : 0 < δ
  hb : ContDiff ℝ 2 b₀
  hbc : HasCompactSupport b₀
  hb0 : ∀ x, 0 ≤ b₀ x
  supp : ∀ x, b₀ x ≠ 0 ↔ ‖x‖ < δ
  norm : ∫⁻ x, ‖b₀ x‖ₑ ^ 2 = 1

open Classical in
/-- The external potential. -/
noncomputable def potV (ħ : ℝ) (B : X d → ℝ) (m : ℝ) (b₀ : X d → ℝ) (μ₀ : ℝ) (x : X d) : ℝ :=
  if b₀ x = 0 then potT ħ B m x else ħ ^ 2 * (Δ b₀ x / b₀ x) - μ₀

open Classical in
/-- The attraction. -/
noncomputable def attr (b₀ : X d → ℝ) (μ₀ : ℝ) (x : X d) : ℝ := if b₀ x = 0 then 1 / (2 * ‖x‖) else μ₀

lemma laplacian_zero_of_open {b : X d → ℝ} {U : Set (X d)} (hU : IsOpen U) (h : ∀ x ∈ U, b x = 0) {x : X d} (hx : x ∈ U) : Δ b x = 0 := by
  have h1 : b =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [hU.mem_nhds hx] with y hy using h y hy
  rw [InnerProductSpace.laplacian_congr_nhds h1 |>.eq_of_nhds]
  simp [laplacian_eq_dd contDiff_const, dd, lineDeriv]

section lower

variable {ħ κ r₀ R δ μ₀ : ℝ} {B γ b₀ : X d → ℝ} (D : NecData d ħ κ B γ r₀ R) (E : NecBump d b₀ δ) (hδ : δ ≤ r₀ / 2)
  (hμ : κ < μ₀) (hμδ : μ₀ < 1 / (2 * δ))
include D E hδ

lemma b₀_zero {x : X d} (hx : B x ≠ 0) : b₀ x = 0 := by
  by_contra h
  have h1 := (E.supp x).1 h
  have h2 := D.low x hx
  have := D.hr
  linarith

lemma B_zero {x : X d} (hx : b₀ x ≠ 0) : B x = 0 := by
  by_contra h
  exact hx (b₀_zero D E hδ h)

include hμ hμδ

/-- The repulsion in the configurations with one particle in the bump. -/
lemma attr_le (z : Fin n → Pt d q) (hz : ∀ i, (z i).1 ∈ {x | b₀ x ≠ 0} ∪ {x | B x ≠ 0}) (hz2 : ∃ i, (z i).1 ∈ {x | b₀ x ≠ 0}) :
    oneSum (fun x => ENNReal.ofReal (attr b₀ μ₀ x)) Finset.univ z ≤ ENNReal.ofReal μ₀ + ∑ j, ∑ k ∈ Finset.Ioi j, coul ((z j).1 - (z k).1) ∧
    (2 ≤ n → oneSum (fun x => ENNReal.ofReal (attr b₀ μ₀ x)) Finset.univ z
      < ENNReal.ofReal μ₀ + ∑ j, ∑ k ∈ Finset.Ioi j, coul ((z j).1 - (z k).1)) := by
  obtain ⟨i₀, hi₀⟩ := hz2
  have hμ0 : 0 < μ₀ := D.hκ.trans hμ
  have hx0 : ‖(z i₀).1‖ < δ := (E.supp _).1 hi₀
  have key : ∀ t : ℝ, 0 < t → ∀ x : X d, ‖x‖ ≤ t → ENNReal.ofReal (1 / t) ≤ coul x := fun t ht x hx => by
    unfold coul
    rw [one_div, ENNReal.ofReal_inv_of_pos ht, ← ofReal_norm]
    exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hx)
  have h1 : ∀ j, ENNReal.ofReal (attr b₀ μ₀ (z j).1) < coul ((z i₀).1 - (z j).1) := fun j => by
    unfold attr
    by_cases hj : b₀ (z j).1 = 0
    · rw [ite_eq_left hj]
      have hjT : B (z j).1 ≠ 0 := (hz j).resolve_left (fun h => h hj)
      have h2 := D.low _ hjT
      have hr := D.hr
      have hδ' := E.hδ
      refine lt_of_lt_of_le ?_ (key (δ + ‖(z j).1‖) (by linarith) _ ((norm_sub_le _ _).trans (by linarith)))
      rw [ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 (by linarith))]
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    · rw [ite_eq_right hj]
      have h2 : ‖(z j).1‖ < δ := (E.supp _).1 hj
      have hδ' := E.hδ
      refine lt_of_lt_of_le ?_ (key (2 * δ) (by linarith) _ ((norm_sub_le _ _).trans (by linarith)))
      rw [ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 (by linarith))]
      exact hμδ
  have h2 : oneSum (fun x => ENNReal.ofReal (attr b₀ μ₀ x)) Finset.univ z
      = ENNReal.ofReal μ₀ + ∑ j ∈ Finset.univ.erase i₀, ENNReal.ofReal (attr b₀ μ₀ (z j).1) := by
    unfold oneSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    congr 2
    show ENNReal.ofReal (attr b₀ μ₀ (z i₀).1) = _
    unfold attr; rw [ite_eq_right hi₀]
  have h3 : ∑ j ∈ Finset.univ.erase i₀, coul ((z i₀).1 - (z j).1) ≤ ∑ j, ∑ k ∈ Finset.Ioi j, coul ((z j).1 - (z k).1) :=
    selfSum_le (fun i j => coul ((z i).1 - (z j).1)) (fun i j => by rw [← coul_neg, neg_sub]) i₀
  rw [h2]
  refine ⟨?_, fun hn => ?_⟩
  · gcongr
    exact (Finset.sum_le_sum fun j _ => (h1 j).le).trans h3
  · refine ENNReal.add_lt_add_left ENNReal.ofReal_ne_top (lt_of_lt_of_le ?_ h3)
    refine ENNReal.sum_lt_sum_of_nonempty ?_ fun j _ => h1 j
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega

omit hμ hμδ hδ in
lemma laplacian_sum (x : X d) : Δ (fun y => b₀ y + B y) x = Δ b₀ x + Δ B x :=
  ContDiffAt.laplacian_add E.hb.contDiffAt D.hB.contDiffAt

omit hμ hμδ in
/-- The quotient for the sum of the two supersolutions. -/
lemma sum_quot {m : ℝ} (x : X d) (hx : b₀ x ≠ 0 ∨ B x ≠ 0) :
    b₀ x + B x ≠ 0 ∧ ħ ^ 2 * (Δ (fun y => b₀ y + B y) x / (b₀ x + B x)) ≤ potV ħ B m b₀ μ₀ x + attr b₀ μ₀ x := by
  rw [laplacian_sum D E]
  by_cases h : b₀ x = 0
  · have hB := hx.resolve_left (not_not.2 h)
    have h1 : Δ b₀ x = 0 := laplacian_zero_of_open (U := {x | B x ≠ 0}) (isOpen_ne_fun D.hB.continuous continuous_const) (fun y hy => b₀_zero D E hδ hy) hB
    unfold potV attr
    rw [h, h1, zero_add, zero_add, ite_eq_left rfl, ite_eq_left rfl]
    refine ⟨hB, ?_⟩
    have := NecData.potW_le (ħ := ħ) hB m
    unfold potW at this
    linarith
  · have hB := B_zero D E hδ h
    have h1 : Δ B x = 0 := laplacian_zero_of_open (U := {x | b₀ x ≠ 0}) (isOpen_ne_fun E.hb.continuous continuous_const) (fun y hy => B_zero D E hδ hy) h
    unfold potV attr
    rw [hB, h1, add_zero, add_zero, ite_eq_right h, ite_eq_right h]
    exact ⟨h, by linarith⟩

/-- The configurations with a particle in the bump. -/
lemma lower_bump {m : ℝ} (C : Comp d q s n) (hC : ∀ᵐ z ∂C.law, (∀ i, (z i).1 ∈ {x | b₀ x ≠ 0} ∪ {x | B x ≠ 0}) ∧ ∃ i, (z i).1 ∈ {x | b₀ x ≠ 0})
    (hF : C.FinE (potV ħ B m b₀ μ₀)) :
    -μ₀ * C.trace.toReal ≤ C.eV ħ (potV ħ B m b₀ μ₀) ∧ (2 ≤ n → C.eV ħ (potV ħ B m b₀ μ₀) = -μ₀ * C.trace.toReal → C.trace = 0) := by
  have hħ2 : 0 < ħ ^ 2 := pow_pos D.hħ 2
  have hμ0 : 0 < μ₀ := D.hκ.trans hμ
  have hAm : MeasurableSet {x | b₀ x ≠ 0} := (isOpen_ne_fun E.hb.continuous continuous_const).measurableSet
  have hae : ∀ᵐ x ∂C.dens, b₀ x ≠ 0 ∨ B x ≠ 0 := C.dens_of_ae (hAm.union D.measurableSet) (hC.mono fun z hz => hz.1)
  have ham : Measurable (attr b₀ μ₀) := Measurable.ite (E.hb.continuous.measurable (measurableSet_singleton 0)) (by fun_prop) measurable_const
  have ha0 : ∀ x, 0 ≤ attr b₀ μ₀ x := fun x => by unfold attr; split_ifs <;> positivity
  have hai : Integrable (attr b₀ μ₀) C.dens := by
    refine Integrable.of_bound (C := 1 / r₀ + μ₀) ham.aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (ha0 x)]
    have hr := D.hr
    unfold attr
    split_ifs with h
    · have h1 := D.low x (hx.resolve_left (not_not.2 h))
      have h2 : 1 / (2 * ‖x‖) ≤ 1 / r₀ := one_div_le_one_div_of_le hr (by linarith)
      linarith
    · have : 0 < 1 / r₀ := by positivity
      linarith
  have hsum : ContDiff ℝ 2 fun y => b₀ y + B y := E.hb.add D.hB
  have hfin : ∫⁻ x, ENNReal.ofReal (Δ (fun y => b₀ y + B y) x / (b₀ x + B x)) ∂C.dens ≠ ∞ := by
    refine ne_top_of_le_ne_top ((hF.pot.add hai).div_const (ħ ^ 2)).norm.lintegral_lt_top.ne (lintegral_mono_ae ?_)
    filter_upwards [hae] with x hx
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
    rw [le_div_iff₀ hħ2, mul_comm]
    exact (sum_quot D E hδ x hx).2
  obtain ⟨h1, h2⟩ := C.barta hF.kin hsum (E.hbc.add D.hBc) (fun x => add_nonneg (E.hb0 x) (D.hB0 x))
    (hae.mono fun x hx => (sum_quot (m := m) (μ₀ := μ₀) D E hδ x hx).1) hfin
  have h3 : ∫ x, ħ ^ 2 * (Δ (fun y => b₀ y + B y) x / (b₀ x + B x)) ∂C.dens ≤ ∫ x, (potV ħ B m b₀ μ₀ x + attr b₀ μ₀ x) ∂C.dens :=
    integral_mono_ae (h1.const_mul _) (hF.pot.add hai) (by filter_upwards [hae] with x hx using (sum_quot D E hδ x hx).2)
  rw [integral_const_mul, integral_add hF.pot hai] at h3
  have h4 := mul_nonneg hħ2.le h2
  -- the attraction is compensated by the repulsion
  have hom : Measurable (oneSum (q := q) (fun x => ENNReal.ofReal (attr b₀ μ₀ x)) (Finset.univ : Finset (Fin n))) := measurable_oneSum ham.ennreal_ofReal _
  have hcm := Comp.measurable_cost (q := q) (n := n) (measurable_coul (d := d))
  have e1 : ∫⁻ x, ENNReal.ofReal (attr b₀ μ₀ x) ∂C.dens = ∫⁻ z, oneSum (fun x => ENNReal.ofReal (attr b₀ μ₀ x)) Finset.univ z ∂C.law := by
    rw [C.lintegral_dens ham.ennreal_ofReal, C.lintegral_law hom]
  have e2 : ∫⁻ z, (ENNReal.ofReal μ₀ + ∑ j, ∑ k ∈ Finset.Ioi j, coul ((z j).1 - (z k).1)) ∂C.law = ENNReal.ofReal μ₀ * C.trace + C.cost coul := by
    rw [lintegral_add_left measurable_const, lintegral_const, ← C.trace_eq_law, C.lintegral_law hcm]; rfl
  have e3 : ENNReal.ofReal μ₀ * C.trace + C.cost coul ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top C.trace_ne_top, hF.cost⟩
  have e4 : (ENNReal.ofReal μ₀ * C.trace + C.cost coul).toReal = μ₀ * C.trace.toReal + (C.cost coul).toReal := by
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top C.trace_ne_top) hF.cost, ENNReal.toReal_mul, ENNReal.toReal_ofReal hμ0.le]
  have e5 : ∫ x, attr b₀ μ₀ x ∂C.dens = (∫⁻ x, ENNReal.ofReal (attr b₀ μ₀ x) ∂C.dens).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ ha0) ham.aestronglyMeasurable
  have e6 : ∫⁻ z, oneSum (fun x => ENNReal.ofReal (attr b₀ μ₀ x)) Finset.univ z ∂C.law ≤ ENNReal.ofReal μ₀ * C.trace + C.cost coul := by
    rw [← e2]
    refine lintegral_mono_ae ?_
    filter_upwards [hC] with z hz using (attr_le D E hδ hμ hμδ z hz.1 hz.2).1
  have e7 : ∫ x, attr b₀ μ₀ x ∂C.dens ≤ μ₀ * C.trace.toReal + (C.cost coul).toReal := by
    rw [e5, e1, ← e4]; exact ENNReal.toReal_mono e3 e6
  have hev : C.eV ħ (potV ħ B m b₀ μ₀) = ħ ^ 2 * C.kinetic.toReal + ∫ x, potV ħ B m b₀ μ₀ x ∂C.dens + (C.cost coul).toReal := rfl
  rw [mul_add] at h4
  refine ⟨by rw [hev]; linarith, fun hn heq => ?_⟩
  rw [hev] at heq
  have e8 : μ₀ * C.trace.toReal + (C.cost coul).toReal ≤ ∫ x, attr b₀ μ₀ x ∂C.dens := by linarith
  rw [e5, e1, ← e4, ENNReal.toReal_le_toReal e3 (ne_top_of_le_ne_top e3 e6), ← e2] at e8
  have e9 := ae_eq_of_ae_le_of_lintegral_le (μ := C.law) (by filter_upwards [hC] with z hz using (attr_le D E hδ hμ hμδ z hz.1 hz.2).1)
    (ne_top_of_le_ne_top e3 e6) (measurable_const.add hcm).aemeasurable e8
  have e10 : ∀ᵐ z ∂C.law, False := by
    filter_upwards [hC, e9] with z hz h5
    exact absurd h5 ((attr_le D E hδ hμ hμδ z hz.1 hz.2).2 hn).ne
  rw [C.trace_eq_law]
  simpa using ae_iff.1 e10

omit hμδ in
/-- The configurations without particles in the bump. -/
lemma lower_tube {m : ℝ}
    (hopt : ∀ (n : ℕ) (C' : Comp d q s n), C'.trace = 1 → C'.dens {x | B x ≠ 0}ᶜ = 0 → C'.FinE (potT ħ B m) → -μ₀ ≤ C'.eV ħ (potT ħ B m))
    (C : Comp d q s n) (hC : C.dens {x | B x ≠ 0}ᶜ = 0) (hF : C.FinE (potV ħ B m b₀ μ₀)) :
    -μ₀ * C.trace.toReal ≤ C.eV ħ (potV ħ B m b₀ μ₀) ∧ (n ≤ 1 → C.eV ħ (potV ħ B m b₀ μ₀) = -μ₀ * C.trace.toReal → C.trace = 0) := by
  have hμ0 : 0 < μ₀ := D.hκ.trans hμ
  have hae : ∀ᵐ x ∂C.dens, potV ħ B m b₀ μ₀ x = potT ħ B m x := by
    have : ∀ᵐ x ∂C.dens, B x ≠ 0 := hC
    filter_upwards [this] with x hx
    unfold potV; rw [ite_eq_left (b₀_zero D E hδ hx)]
  have hF' : C.FinE (potT ħ B m) := ⟨hF.kin, hF.cost, hF.pot.congr hae⟩
  have hev : C.eV ħ (potV ħ B m b₀ μ₀) = C.eV ħ (potT ħ B m) := by unfold Comp.eV; rw [integral_congr_ae hae]
  rw [hev]
  have h1 := (D.lower C hC (fun x hx => NecData.potW_le hx m) hF').2
  have h2 : 0 ≤ ∫ x, 1 / ‖x‖ ∂C.dens := integral_nonneg fun x => by positivity
  have h3 : 0 ≤ (C.cost coul).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ C.trace.toReal := ENNReal.toReal_nonneg
  have hκ := D.hκ
  constructor
  · by_cases h0 : C.trace = 0
    · rw [h0] at h1 ⊢; simp only [ENNReal.toReal_zero, mul_zero] at h1 ⊢; linarith
    · have hτ : 0 < C.trace.toNNReal := ENNReal.toNNReal_pos h0 C.trace_ne_top
      have h5 := hopt n (C.smul C.trace.toNNReal⁻¹) ?_ ?_ (hF'.smul _)
      · rw [C.eV_smul] at h5
        have h6 : ((C.trace.toNNReal⁻¹ : ℝ≥0) : ℝ) = (C.trace.toReal)⁻¹ := by rw [NNReal.coe_inv]; rfl
        have h7 : 0 < C.trace.toReal := hτ
        rw [h6, inv_mul_eq_div, le_div_iff₀ h7] at h5
        exact h5
      · rw [C.trace_smul, ← ENNReal.coe_toNNReal C.trace_ne_top, ← ENNReal.coe_mul, ENNReal.toNNReal_coe, inv_mul_cancel₀ hτ.ne', ENNReal.coe_one]
      · rw [C.dens_smul]; simp [hC]
  · intro hn heq
    by_contra h0
    have h7 : 0 < C.trace.toReal := ENNReal.toReal_pos h0 C.trace_ne_top
    have h8 : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    have h9 : κ * (n * C.trace.toReal) ≤ κ * C.trace.toReal := by
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      exact mul_le_of_le_one_left h4 h8
    have h10 : κ * C.trace.toReal < μ₀ * C.trace.toReal := mul_lt_mul_of_pos_right hμ h7
    linarith

/-- **The lower bound for all the configurations** and the equality cases. -/
theorem lower_all {m : ℝ}
    (hopt : ∀ (n : ℕ) (C' : Comp d q s n), C'.trace = 1 → C'.dens {x | B x ≠ 0}ᶜ = 0 → C'.FinE (potT ħ B m) → -μ₀ ≤ C'.eV ħ (potT ħ B m))
    (C : Comp d q s n) (hC : C.dens ({x | b₀ x ≠ 0} ∪ {x | B x ≠ 0})ᶜ = 0) (hF : C.FinE (potV ħ B m b₀ μ₀)) :
    -μ₀ * C.trace.toReal ≤ C.eV ħ (potV ħ B m b₀ μ₀) ∧ (C.eV ħ (potV ħ B m b₀ μ₀) = -μ₀ * C.trace.toReal →
      (n = 0 → C.trace = 0) ∧ (n = 1 → C.dens {x | B x ≠ 0} = 0) ∧ (2 ≤ n → C.dens {x | b₀ x ≠ 0} = 0)) := by
  have hAm : MeasurableSet {x | b₀ x ≠ 0} := (isOpen_ne_fun E.hb.continuous continuous_const).measurableSet
  have hr := D.hr
  obtain ⟨C₀, C₁, hk, hl, h0, h1⟩ := C.exists_split hAm D.measurableSet (η := r₀ / 2) (by linarith) (fun x hx y hy => by
    have a1 := (E.supp x).1 hx
    have a2 := D.low y hy
    have a3 := norm_sub_norm_le y x
    rw [norm_sub_rev] at a3
    linarith) hC
  obtain ⟨ht, hd, hF0, hF1, hev⟩ := Comp.eV_split (ħ := ħ) hk hl hF
  have hT0 : C₀.dens {x | B x ≠ 0}ᶜ = 0 := C₀.dens_of_ae D.measurableSet h0
  obtain ⟨a1, a2⟩ := lower_tube D E hδ hμ hopt C₀ hT0 hF0
  obtain ⟨b1, b2⟩ := lower_bump D E hδ hμ hμδ C₁ h1 hF1
  have htr : C.trace.toReal = C₀.trace.toReal + C₁.trace.toReal := by rw [ht, ENNReal.toReal_add C₀.trace_ne_top C₁.trace_ne_top]
  refine ⟨by rw [htr, hev]; linarith, fun heq => ?_⟩
  rw [htr, hev] at heq
  have c0 : C₀.eV ħ (potV ħ B m b₀ μ₀) = -μ₀ * C₀.trace.toReal := by linarith
  have c1 : C₁.eV ħ (potV ħ B m b₀ μ₀) = -μ₀ * C₁.trace.toReal := by linarith
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
  · rw [ht, a2 (by omega) c0, zero_add, C₁.trace_eq_law]
    have : ∀ᵐ z ∂C₁.law, False := by
      filter_upwards [h1] with z hz
      obtain ⟨i, -⟩ := hz.2
      subst hn; exact i.elim0
    simpa using ae_iff.1 this
  · have h3 : C₁.dens {x | b₀ x ≠ 0}ᶜ = 0 := by
      refine C₁.dens_of_ae hAm ?_
      filter_upwards [h1] with z hz i
      obtain ⟨j, hj⟩ := hz.2
      subst hn
      rw [Subsingleton.elim i j]; exact hj
    rw [hd, C₀.dens_of_trace (a2 (by omega) c0), zero_add]
    exact measure_mono_null (show {x | B x ≠ 0} ⊆ {x | b₀ x ≠ 0}ᶜ from fun x hx h4 => h4 (b₀_zero D E hδ hx)) h3
  · rw [hd, C₁.dens_of_trace (b2 hn c1), add_zero]
    exact measure_mono_null (show {x | b₀ x ≠ 0} ⊆ {x | B x ≠ 0}ᶜ from fun x hx h4 => h4 (B_zero D E hδ hx)) hT0

end lower

end GCOT
