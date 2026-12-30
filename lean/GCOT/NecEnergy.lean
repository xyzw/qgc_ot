import GCOT.NecGround
import GCOT.NecSplit
import GCOT.Coulomb2

/-!
# Ground states with a variable number of particles

The particles are confined in the set where `B ≠ 0`, and are submitted to the external potential `ħ² ΔB/B - 1/(2|x|)`, truncated from below.
A second supersolution `γ` controls the energy per particle.
-/

open MeasureTheory Filter Topology Set Laplacian
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d q n : ℕ} {s : Stat}

/-! ### Real energies -/

/-- The energy with an external potential, as a real number. -/
noncomputable def Comp.eV (ħ : ℝ) (v : X d → ℝ) (C : Comp d q s n) : ℝ :=
  ħ ^ 2 * C.kinetic.toReal + ∫ x, v x ∂C.dens + (C.cost coul).toReal

/-- The components of finite energy. -/
structure Comp.FinE (v : X d → ℝ) (C : Comp d q s n) : Prop where
  kin : C.kinetic ≠ ∞
  cost : C.cost coul ≠ ∞
  pot : Integrable v C.dens

instance Comp.isFiniteMeasure_dens (C : Comp d q s n) : IsFiniteMeasure C.dens :=
  ⟨by rw [C.dens_univ]; exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) C.trace_ne_top).lt_top⟩

lemma Comp.dens_real_univ (C : Comp d q s n) : C.dens.real univ = n * C.trace.toReal := by
  unfold Measure.real; rw [C.dens_univ, ENNReal.toReal_mul]; simp

lemma Comp.FinE.smul {v : X d → ℝ} {C : Comp d q s n} (h : C.FinE v) (c : ℝ≥0) : (C.smul c).FinE v where
  kin := by rw [C.kinetic_smul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top h.kin
  cost := by rw [C.cost_smul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top h.cost
  pot := by rw [C.dens_smul]; exact h.pot.smul_measure_nnreal

lemma Comp.eV_smul (ħ : ℝ) (v : X d → ℝ) (C : Comp d q s n) (c : ℝ≥0) : (C.smul c).eV ħ v = c * C.eV ħ v := by
  unfold Comp.eV
  rw [C.kinetic_smul, C.cost_smul, C.dens_smul, integral_smul_nnreal_measure, ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [ENNReal.coe_toReal, NNReal.smul_def, smul_eq_mul]
  ring

lemma Comp.ae_of_dens (C : Comp d q s n) {T : Set (X d)} (hT : MeasurableSet T) (h : C.dens Tᶜ = 0) : ∀ᵐ z ∂C.law, ∀ i, (z i).1 ∈ T := by
  rw [ae_all_iff]
  intro i
  have hm : Measurable fun z : Fin n → Pt d q => (z i).1 := by fun_prop
  have h1 : (C.law.map fun z => (z i).1) Tᶜ = 0 := le_antisymm (h ▸ C.marg_le_dens i Tᶜ) zero_le
  rw [Measure.map_apply hm hT.compl] at h1
  exact h1

lemma Comp.dens_of_ae (C : Comp d q s n) {T : Set (X d)} (hT : MeasurableSet T) (h : ∀ᵐ z ∂C.law, ∀ i, (z i).1 ∈ T) : C.dens Tᶜ = 0 := by
  unfold Comp.dens
  rw [sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hm : Measurable fun z : Fin n → Pt d q => (z i).1 := by fun_prop
  rw [Measure.map_apply hm hT.compl]
  exact ae_iff.1 (h.mono fun z hz => hz i)

/-! ### The data -/

/-- Two supersolutions on the same set. -/
structure NecData (d : ℕ) (ħ κ : ℝ) (B γ : X d → ℝ) (r₀ R : ℝ) : Prop where
  hħ : 0 < ħ
  hκ : 0 < κ
  hr : 0 < r₀
  hB : ContDiff ℝ 2 B
  hBc : HasCompactSupport B
  hB0 : ∀ x, 0 ≤ B x
  hγ : ContDiff ℝ 2 γ
  hγc : HasCompactSupport γ
  hγ0 : ∀ x, 0 ≤ γ x
  supp : ∀ x, B x ≠ 0 → γ x ≠ 0
  low : ∀ x, B x ≠ 0 → r₀ ≤ ‖x‖
  up : ∀ x, B x ≠ 0 → ‖x‖ ≤ R
  comp : ∀ x, B x ≠ 0 → ħ ^ 2 * (Δ γ x / γ x) ≤ ħ ^ 2 * (Δ B x / B x) + κ - 1 / ‖x‖

/-- The external potential. -/
noncomputable def potW (ħ : ℝ) (B : X d → ℝ) (x : X d) : ℝ := ħ ^ 2 * (Δ B x / B x) - 1 / (2 * ‖x‖)

open Classical in
/-- The truncated external potential. -/
noncomputable def potT (ħ : ℝ) (B : X d → ℝ) (m : ℝ) (x : X d) : ℝ := if B x = 0 then 0 else max (potW ħ B x) (-m)

lemma continuous_laplacian {b : X d → ℝ} (hb : ContDiff ℝ 2 b) : Continuous (Δ b) := by
  have : Δ b = fun x => ∑ c, dd b (coord c) x := funext (laplacian_eq_dd hb)
  rw [this]; exact continuous_finsetSum _ fun c _ => continuous_dd hb _

namespace NecData

variable {ħ κ r₀ R : ℝ} {B γ : X d → ℝ} (D : NecData d ħ κ B γ r₀ R)
include D

lemma measurableSet : MeasurableSet {x | B x ≠ 0} := (D.hB.continuous.measurable (measurableSet_singleton 0)).compl

lemma measurable_potW : Measurable (potW ħ B) := by
  unfold potW
  have h1 := (continuous_laplacian D.hB).measurable
  have h2 := D.hB.continuous.measurable
  fun_prop

lemma measurable_potT (m : ℝ) : Measurable (potT ħ B m) :=
  Measurable.ite (D.hB.continuous.measurable (measurableSet_singleton 0)) measurable_const (D.measurable_potW.max measurable_const)

omit D in
lemma potW_le {x : X d} (hx : B x ≠ 0) (m : ℝ) : potW ħ B x ≤ potT ħ B m x := by unfold potT; rw [ite_eq_right hx]; exact le_max_left _ _

omit D in
lemma potT_ge {m : ℝ} (hm : 0 ≤ m) (x : X d) : -m ≤ potT ħ B m x := by
  unfold potT; split_ifs
  · linarith
  · exact le_max_right _ _

/-- **The energy per particle is bounded from below.** -/
lemma lower (C : Comp d q s n) (hC : C.dens {x | B x ≠ 0}ᶜ = 0) {v : X d → ℝ} (hv : ∀ x, B x ≠ 0 → potW ħ B x ≤ v x) (hF : C.FinE v) :
    Integrable (fun x : X d => 1 / ‖x‖) C.dens ∧
      (∫ x, 1 / ‖x‖ ∂C.dens) / 2 - κ * (n * C.trace.toReal) + (C.cost coul).toReal ≤ C.eV ħ v := by
  have hae : ∀ᵐ x ∂C.dens, B x ≠ 0 := hC
  have hħ2 : 0 < ħ ^ 2 := pow_pos D.hħ 2
  have hi : Integrable (fun x : X d => 1 / ‖x‖) C.dens := by
    refine Integrable.of_bound (C := 1 / r₀) (measurable_const.div measurable_norm).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le D.hr (D.low x hx)
  refine ⟨hi, ?_⟩
  have hpt : ∀ x, B x ≠ 0 → ħ ^ 2 * (Δ γ x / γ x) ≤ v x + κ - 1 / ‖x‖ / 2 := fun x hx => by
    have h1 := D.comp x hx
    have h2 := hv x hx
    unfold potW at h2
    have h3 : 1 / (2 * ‖x‖) = 1 / ‖x‖ / 2 := by rw [mul_comm, ← div_div]
    rw [h3] at h2
    linarith
  have hfin : ∫⁻ x, ENNReal.ofReal (Δ γ x / γ x) ∂C.dens ≠ ∞ := by
    have h1 : Integrable (fun x => (v x + κ) / ħ ^ 2) C.dens := (hF.pot.add (integrable_const κ)).div_const _
    refine ne_top_of_le_ne_top h1.norm.lintegral_lt_top.ne ?_
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with x hx
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
    rw [le_div_iff₀ hħ2, mul_comm]
    have := hpt x hx
    have h3 : (0 : ℝ) ≤ 1 / ‖x‖ / 2 := by positivity
    linarith
  obtain ⟨h1, h2⟩ := C.barta hF.kin D.hγ D.hγc D.hγ0 (hae.mono D.supp) hfin
  have h3 : ∫ x, ħ ^ 2 * (Δ γ x / γ x) ∂C.dens ≤ ∫ x, (v x + κ - 1 / ‖x‖ / 2) ∂C.dens :=
    integral_mono_ae (h1.const_mul _) ((hF.pot.add (integrable_const κ)).sub (hi.div_const 2)) (by filter_upwards [hae] with x hx using hpt x hx)
  rw [integral_const_mul] at h3
  have h4 : ∫ x, (v x + κ - 1 / ‖x‖ / 2) ∂C.dens = ∫ x, v x ∂C.dens + κ * (n * C.trace.toReal) - (∫ x, 1 / ‖x‖ ∂C.dens) / 2 := by
    rw [integral_sub (f := fun x => v x + κ) (hF.pot.add (integrable_const κ)) (hi.div_const 2), integral_add hF.pot (integrable_const κ),
      integral_const, C.dens_real_univ, integral_div, smul_eq_mul]
    ring
  rw [h4] at h3
  unfold Comp.eV
  have h5 := mul_nonneg hħ2.le h2
  rw [mul_add] at h5
  linarith

/-- The particles repel each other. -/
lemma cost_ge (C : Comp d q s n) (hC : C.dens {x | B x ≠ 0}ᶜ = 0) (hc : C.cost coul ≠ ∞) (hR : 0 < R) :
    (n * (n - 1 : ℕ) * C.trace.toReal) / (4 * R) ≤ (C.cost coul).toReal := by
  have hp : Measurable fun z : Fin n → Pt d q => pairSum coul Finset.univ z := by
    unfold pairSum; have := measurable_coul (d := d); fun_prop
  have h1 : ENNReal.ofReal (1 / (2 * R)) * (n * (n - 1 : ℕ)) * C.trace ≤ 2 * C.cost coul := by
    rw [Comp.two_mul_cost measurable_coul coul_neg, ← C.lintegral_law hp, C.trace_eq_law, ← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [C.ae_of_dens D.measurableSet hC] with z hz
    have h2 : ∀ i j, ENNReal.ofReal (1 / (2 * R)) ≤ coul ((z i).1 - (z j).1) := fun i j => by
      unfold coul
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← ofReal_norm]
      refine ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal ?_)
      have := norm_sub_le (z i).1 (z j).1
      have a := D.up _ (hz i)
      have b := D.up _ (hz j)
      linarith
    unfold pairSum
    calc ENNReal.ofReal (1 / (2 * R)) * (n * (n - 1 : ℕ)) = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (1 / (2 * R)) := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h2 i j
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hc) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h3
  have h4 : (n * (n - 1 : ℕ) * C.trace.toReal) / (4 * R) = 1 / (2 * R) * (n * (n - 1 : ℕ)) * C.trace.toReal / 2 := by field_simp; ring
  rw [h4]; linarith

/-- The relation between the two energies. -/
lemma potE_fin {m : ℝ} (hm : 0 ≤ m) (C : Comp d q s n) :
    C.potE ħ coul (fun x => ENNReal.ofReal (potT ħ B m x + m)) ≠ ∞ ↔ C.FinE (potT ħ B m) := by
  have hħ2 : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 D.hħ.ne'
  have hvm := D.measurable_potT m
  have h0 : ∀ x, 0 ≤ potT ħ B m x + m := fun x => by have := potT_ge (ħ := ħ) (B := B) hm x; linarith
  have key : ∫⁻ x, ENNReal.ofReal (potT ħ B m x + m) ∂C.dens ≠ ∞ ↔ Integrable (potT ħ B m) C.dens := by
    constructor
    · intro h
      have h1 : Integrable (fun x => potT ħ B m x + m) C.dens := by
        refine ⟨(hvm.add_const m).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]; exact h.lt_top
      refine (h1.sub (integrable_const m)).congr (ae_of_all _ fun x => ?_)
      show potT ħ B m x + m - m = _
      ring
    · intro h
      exact ((h.add (integrable_const m)).lintegral_lt_top).ne
  unfold Comp.potE
  rw [ENNReal.add_ne_top, ENNReal.add_ne_top, key]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => h1 ?_, h3, h2⟩
    rw [h, ENNReal.mul_top hħ2]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1, h3, h2⟩

lemma potE_toReal {m : ℝ} (hm : 0 ≤ m) (C : Comp d q s n) (hC : C.FinE (potT ħ B m)) :
    (C.potE ħ coul (fun x => ENNReal.ofReal (potT ħ B m x + m))).toReal = C.eV ħ (potT ħ B m) + m * (n * C.trace.toReal) := by
  have h0 : ∀ x, 0 ≤ potT ħ B m x + m := fun x => by have := potT_ge (ħ := ħ) (B := B) hm x; linarith
  have hi := hC.pot.add (integrable_const m)
  have h2 : ∫⁻ x, ENNReal.ofReal (potT ħ B m x + m) ∂C.dens ≠ ∞ := hi.lintegral_lt_top.ne
  unfold Comp.potE
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.kin) (ENNReal.add_ne_top.2 ⟨h2, hC.cost⟩),
    ENNReal.toReal_add h2 hC.cost, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) ((D.measurable_potT m).add_const m).aestronglyMeasurable,
    integral_add hC.pot (integrable_const m), integral_const, C.dens_real_univ]
  unfold Comp.eV
  rw [smul_eq_mul]; ring

/-- **The optimal number of particles.** -/
theorem exists_opt {m : ℝ} (hm : 0 ≤ m) (hR : 0 < R) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (trial : ∃ (L : ℕ) (C : Comp d q s L), C.trace = 1 ∧ C.dens {x | B x ≠ 0}ᶜ = 0 ∧ C.FinE (potT ħ B m) ∧ C.eV ħ (potT ħ B m) < -Λ) :
    ∃ (N : ℕ) (C : Comp d q s N), C.trace = 1 ∧ C.dens {x | B x ≠ 0}ᶜ = 0 ∧ C.FinE (potT ħ B m) ∧ C.eV ħ (potT ħ B m) < -Λ ∧
      ∀ (n : ℕ) (C' : Comp d q s n), C'.trace = 1 → C'.dens {x | B x ≠ 0}ᶜ = 0 → C'.FinE (potT ħ B m) →
        C.eV ħ (potT ħ B m) ≤ C'.eV ħ (potT ħ B m) := by
  classical
  set T : Set (X d) := {x | B x ≠ 0} with hT
  have hTR : T ⊆ Metric.closedBall 0 R := fun x hx => by simpa using D.up x hx
  set S : Set ℕ := {n | ∃ C : Comp d q s n, C.trace = 1 ∧ C.dens Tᶜ = 0 ∧ C.FinE (potT ħ B m)} with hS
  have hpm : Measurable fun x => ENNReal.ofReal (potT ħ B m x + m) := ((D.measurable_potT m).add_const m).ennreal_ofReal
  have hg : ∀ n, ∃ C : Comp d q s n, n ∈ S → C.trace = 1 ∧ C.dens Tᶜ = 0 ∧ C.FinE (potT ħ B m) ∧
      ∀ C' : Comp d q s n, C'.trace = 1 → C'.dens Tᶜ = 0 → C'.FinE (potT ħ B m) → C.eV ħ (potT ħ B m) ≤ C'.eV ħ (potT ħ B m) := fun n => by
    by_cases hn : n ∈ S
    · obtain ⟨C₀, a1, a2, a3⟩ := hn
      obtain ⟨C, b1, b2, b3, b4⟩ := exists_ground d q s n D.hħ.ne' measurable_coul hpm D.measurableSet hTR ⟨C₀, a1, a2, (D.potE_fin hm C₀).2 a3⟩
      refine ⟨C, fun _ => ⟨b1, b2, (D.potE_fin hm C).1 b3, fun C' c1 c2 c3 => ?_⟩⟩
      have h1 := ENNReal.toReal_mono ((D.potE_fin hm C').2 c3) (b4 C' c1 c2)
      rw [D.potE_toReal hm C ((D.potE_fin hm C).1 b3), D.potE_toReal hm C' c3, b1, c1] at h1
      linarith
    · exact ⟨Comp.zero d q s n, fun h => absurd h hn⟩
  choose G hG using hg
  obtain ⟨L, C, c1, c2, c3, c4⟩ := trial
  have hLS : L ∈ S := ⟨C, c1, c2, c3⟩
  have hGL : (G L).eV ħ (potT ħ B m) < -Λ := ((hG L hLS).2.2.2 C c1 c2 c3).trans_lt c4
  -- many particles have a positive energy
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (4 * R * κ + 1)
  have hbig : ∀ n ∈ S, n₁ ≤ n → 0 ≤ (G n).eV ħ (potT ħ B m) := fun n hn hnn => by
    obtain ⟨g1, g2, g3, -⟩ := hG n hn
    have h1 := (D.lower (G n) g2 (fun x hx => potW_le hx m) g3).2
    have h2 := D.cost_ge (G n) g2 g3.cost hR
    have h3 : 0 ≤ ∫ x, 1 / ‖x‖ ∂(G n).dens := integral_nonneg fun x => by positivity
    rw [g1] at h1 h2
    simp only [ENNReal.toReal_one, mul_one] at h1 h2
    have h4 : (n₁ : ℝ) ≤ n := by exact_mod_cast hnn
    have hκ := D.hκ
    have h5 : (1 : ℝ) ≤ n := by nlinarith [mul_pos hR hκ]
    have h6 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by exact_mod_cast h5)]; simp
    rw [h6] at h2
    have h7 : κ * n ≤ n * (n - 1 : ℝ) / (4 * R) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  set F : Finset ℕ := (Finset.range (n₁ + 1)).filter (· ∈ S) with hF
  have hLF : L ∈ F := by
    rw [hF, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hLS⟩
    by_contra hcon
    have := hbig L hLS (by omega)
    linarith
  obtain ⟨N, hN, hmin⟩ := Finset.exists_min_image F (fun n => (G n).eV ħ (potT ħ B m)) ⟨L, hLF⟩
  have hNS : N ∈ S := (Finset.mem_filter.1 hN).2
  obtain ⟨g1, g2, g3, -⟩ := hG N hNS
  have hNL := (hmin L hLF).trans_lt hGL
  refine ⟨N, G N, g1, g2, g3, hNL, fun n C' e1 e2 e3 => ?_⟩
  have hnS : n ∈ S := ⟨C', e1, e2, e3⟩
  refine le_trans ?_ ((hG n hnS).2.2.2 C' e1 e2 e3)
  by_cases hn : n ∈ F
  · exact hmin n hn
  · have : n₁ ≤ n := by
      by_contra hcon
      exact hn (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hnS⟩)
    have := hbig n hnS this
    linarith

end NecData

end GCOT
