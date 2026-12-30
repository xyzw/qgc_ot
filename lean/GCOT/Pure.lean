import GCOT.Face
import GCOT.Split
import GCOT.Deriv

/-!
# Pure components and replacement of parts of minimizers

* `Comp.pure Ψ`: the component `|Ψ⟩⟨Ψ|` of a wave function `Ψ`.
* `Comp.kinetic_add`: the kinetic energy is additive.
* `GC.IsMinimizer.two_parts`: if parts `D`, `D'` of two minimizers are replaced by a family `R` of the
  same total mass and density, the energy does not decrease.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat} {n : ℕ}

namespace Comp

/-! ### The law determines the trace, the density and the cost -/

lemma trace_congr {C C' : Comp d q s n} (h : C.law = C'.law) : C.trace = C'.trace := by
  rw [trace_eq_law, trace_eq_law, h]

lemma dens_congr {C C' : Comp d q s n} (h : C.law = C'.law) : C.dens = C'.dens := by
  unfold dens; rw [h]

lemma pair_congr {C C' : Comp d q s n} (h : C.law = C'.law) : C.pair = C'.pair := by
  unfold pair; rw [h]

lemma cost_congr {w : X d → ℝ≥0∞} (hw : Measurable w) {C C' : Comp d q s n} (h : C.law = C'.law) :
    C.cost w = C'.cost w := by
  unfold cost
  rw [← C.lintegral_law (measurable_cost hw), ← C'.lintegral_law (measurable_cost hw), h]

lemma law_add (C C' : Comp d q s n) : (C.add C').law = C.law + C'.law := by
  refine measure_ext_lintegral fun F hF => ?_
  rw [lintegral_add_measure, lintegral_law _ hF, lintegral_law _ hF, lintegral_law _ hF, ex_add _ _ hF]

lemma law_smul (c : ℝ≥0) (C : Comp d q s n) : (C.smul c).law = c • C.law := by
  refine measure_ext_lintegral fun F hF => ?_
  rw [lintegral_law _ hF, ex_smul, ← lintegral_law _ hF, lintegral_smul_measure]; rfl

/-- The kinetic energy is additive. -/
lemma kinetic_add (C C' : Comp d q s n) : (C.add C').kinetic = C.kinetic + C'.kinetic := by
  unfold kinetic kin kinOne
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hm : Measurable (C.add C').ψ := (C.add C').meas
  have h1 := Flow.tendsto_quot ((partFlow d q (Fin n) i (coord c)).prodRight (C.add C').μ) hm
  have h2 := (Flow.tendsto_quot ((partFlow d q (Fin n) i (coord c)).prodRight C.μ) C.meas).add
    (Flow.tendsto_quot ((partFlow d q (Fin n) i (coord c)).prodRight C'.μ) C'.meas)
  refine tendsto_nhds_unique (h1.congr fun k => ?_) h2
  unfold Flow.quot Flow.incr
  rw [← mul_add]
  congr 1
  exact lintegral_sum_prod C.μ C'.μ (confMeas d q (Fin n))
    (F := fun z => ‖(C.add C').ψ (((partFlow d q (Fin n) i (coord c)).prodRight
      (C.add C').μ).act (step k) z) - (C.add C').ψ z‖ₑ ^ 2)
    (((hm.comp (((partFlow d q (Fin n) i (coord c)).prodRight (C.add C').μ).mp _).measurable).sub
      hm).eNorm.pow_const 2)

lemma energy_add (ħ : ℝ) {w : X d → ℝ≥0∞} (hw : Measurable w) (C C' : Comp d q s n) :
    (C.add C').energy ħ w = C.energy ħ w + C'.energy ħ w := by
  unfold energy
  rw [kinetic_add, cost_add hw]; ring

/-! ### Pure components -/

/-- `Ψ` has the symmetry of the statistics `s`. -/
def _root_.GCOT.Stat.Sym (s : Stat) (Ψ : (Fin n → Pt d q) → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) z, Ψ (z ∘ π) = s.sgn π * Ψ z

/-- The component `|Ψ⟩⟨Ψ|`. -/
noncomputable def pure (Ψ : (Fin n → Pt d q) → ℂ) (hm : Measurable Ψ) (hs : s.Sym Ψ)
    (hf : ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) ≠ ∞) : Comp d q s n where
  Ω := Unit
  mΩ := inferInstance
  μ := Measure.dirac ()
  sf := inferInstance
  ψ := fun z => Ψ z.2
  meas := hm.comp measurable_snd
  symm := fun π _ z => hs π z
  fin := by
    have h : Measurable fun z : Unit × (Fin n → Pt d q) => ‖Ψ z.2‖ₑ ^ 2 :=
      (hm.eNorm.pow_const 2).comp measurable_snd
    show ∫⁻ z : Unit × (Fin n → Pt d q), ‖Ψ z.2‖ₑ ^ 2 ∂((Measure.dirac ()).prod _) ≠ ∞
    rw [lintegral_prod _ h.aemeasurable, lintegral_dirac]
    exact hf

section pure

variable {Ψ : (Fin n → Pt d q) → ℂ} (hm : Measurable Ψ) (hs : s.Sym Ψ)
  (hf : ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) ≠ ∞)

lemma ex_pure {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F) :
    (pure Ψ hm hs hf).ex F = ∫⁻ z, F z * ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) := by
  unfold ex expect pure
  have h : Measurable fun z : Unit × (Fin n → Pt d q) => F z.2 * ‖Ψ z.2‖ₑ ^ 2 :=
    (hF.mul (hm.eNorm.pow_const 2)).comp measurable_snd
  rw [lintegral_prod _ h.aemeasurable, lintegral_dirac]

lemma trace_pure : (pure Ψ hm hs hf).trace = ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) := by
  rw [trace_eq_ex, ex_pure _ _ _ measurable_one]
  simp

lemma law_pure : (pure Ψ hm hs hf).law = (confMeas d q (Fin n)).withDensity fun z => ‖Ψ z‖ₑ ^ 2 := by
  refine measure_ext_lintegral fun F hF => ?_
  rw [lintegral_law _ hF, ex_pure _ _ _ hF,
    lintegral_withDensity_eq_lintegral_mul _ (hm.eNorm.pow_const 2) hF]
  exact lintegral_congr fun z => mul_comm _ _

lemma kinetic_pure : (pure Ψ hm hs hf).kinetic
    = ∑ i, ∑ c, (partFlow d q (Fin n) i (coord c)).energy Ψ := by
  unfold kinetic kin
  exact Finset.sum_congr rfl fun i _ => kinOne_unit i hm

end pure

end Comp

/-! ### Replacement of parts of minimizers -/

lemma tsum_change {f g : ℕ → ℝ≥0∞} {n : ℕ} {a : ℝ≥0∞} (h : ∀ m, m ≠ n → g m = f m)
    (hn : f n = g n + a) : ∑' m, g m + a = ∑' m, f m := by
  have e : ∑' m, (if m = n then a else 0) = a := tsum_ite_eq n fun _ => a
  nth_rewrite 1 [← e]
  rw [← tsum_add]
  refine tsum_congr fun m => ?_
  split_ifs with hm
  · rw [hm, hn]
  · rw [add_zero, h m hm]

/-- The state where the component `n` is replaced by `A`. -/
noncomputable def GC.upd (Γ : GC d q s) (n : ℕ) (A : Comp d q s n) : GC d q s := fun m =>
  if h : m = n then h ▸ A else Γ m

lemma GC.upd_same (Γ : GC d q s) (n : ℕ) (A : Comp d q s n) : Γ.upd n A n = A := by simp [GC.upd]

lemma GC.upd_ne (Γ : GC d q s) {n m : ℕ} (A : Comp d q s n) (h : m ≠ n) : Γ.upd n A m = Γ m := by
  simp [GC.upd, h]

/-- Change of one component: the effect on a functional which is additive over the sectors. -/
lemma tsum_update (Γ : GC d q s) (n : ℕ) (A D : Comp d q s n) (φ : ∀ m, Comp d q s m → ℝ≥0∞)
    (h : φ n (Γ n) = φ n A + φ n D) :
    ∑' m, φ m (Γ.upd n A m) + φ n D = ∑' m, φ m (Γ m) :=
  tsum_change (n := n) (fun m hm => by rw [GC.upd_ne Γ A hm]) (by rw [GC.upd_same, h])

/-- **Joint optimality of parts of two minimizers.** -/
theorem GC.IsMinimizer.two_parts {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ Γ' : GC d q s}
    (h : Γ.IsMinimizer ħ w) (h' : Γ'.IsMinimizer ħ w) (hρ : Γ'.dens = Γ.dens) {n n' : ℕ}
    {A D : Comp d q s n} {A' D' : Comp d q s n'} (hA : Γ n = A.add D) (hA' : Γ' n' = A'.add D')
    {R : GC d q s} (h1 : R.tot = D.trace + D'.trace) (h2 : R.dens = D.dens + D'.dens) :
    D.energy ħ w + D'.energy ħ w ≤ R.energy ħ w := by
  set B : GC d q s := Γ.upd n A with hB
  set B' : GC d q s := Γ'.upd n' A' with hB'
  have t1 : B.tot + D.trace = 1 := by
    rw [← h.tot_eq]
    exact tsum_update Γ n A D (fun _ C => C.trace) (by rw [hA, Comp.trace_add])
  have t2 : B'.tot + D'.trace = 1 := by
    rw [← h'.tot_eq]
    exact tsum_update Γ' n' A' D' (fun _ C => C.trace) (by rw [hA', Comp.trace_add])
  have d1 : B.dens + D.dens = Γ.dens := by
    refine Measure.ext fun S hS => ?_
    rw [add_apply]
    unfold GC.dens
    rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS]
    exact tsum_update Γ n A D (fun _ C => C.dens S) (by rw [hA, Comp.dens_add, add_apply])
  have d2 : B'.dens + D'.dens = Γ.dens := by
    rw [← hρ]
    refine Measure.ext fun S hS => ?_
    rw [add_apply]
    unfold GC.dens
    rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS]
    exact tsum_update Γ' n' A' D' (fun _ C => C.dens S) (by rw [hA', Comp.dens_add, add_apply])
  have e1 : B.energy ħ w + D.energy ħ w = Γ.energy ħ w := by
    rw [GC.energy_eq_tsum, GC.energy_eq_tsum]
    exact tsum_update Γ n A D (fun _ C => C.energy ħ w) (by rw [hA, Comp.energy_add ħ hw])
  have e2 : B'.energy ħ w + D'.energy ħ w = Γ.energy ħ w := by
    have hE : Γ'.energy ħ w = Γ.energy ħ w := by rw [h'.energy_eq, h.energy_eq, hρ]
    rw [← hE, GC.energy_eq_tsum, GC.energy_eq_tsum]
    exact tsum_update Γ' n' A' D' (fun _ C => C.energy ħ w) (by rw [hA', Comp.energy_add ħ hw])
  -- the trial state `½ (B + B' + R)`
  have half : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 2⁻¹ := by norm_num
  set T : GC d q s := GC.smul (fun _ => 2⁻¹) ((B.add B').add R) with hT
  have hT1 : T.tot = 1 := by
    rw [hT, GC.tot_smul_const, GC.tot_add, GC.tot_add, h1, half]
    have : B.tot + B'.tot + (D.trace + D'.trace) = 2 := by
      calc _ = (B.tot + D.trace) + (B'.tot + D'.trace) := by ring
        _ = 2 := by rw [t1, t2]; norm_num
    rw [this, ENNReal.inv_mul_cancel (by simp) (by simp)]
  have hT2 : T.dens = Γ.dens := by
    rw [hT, GC.dens_smul_const, GC.dens_add, GC.dens_add, h2]
    have : B.dens + B'.dens + (D.dens + D'.dens) = Γ.dens + Γ.dens := by
      nth_rewrite 1 [← d1]
      rw [← d2]
      abel
    rw [this, ← two_smul ℝ≥0 Γ.dens, smul_smul]
    norm_num
  have h3 := h.min T hT1 hT2
  have h4 : T.energy ħ w ≤ 2⁻¹ * (B.energy ħ w + B'.energy ħ w + R.energy ħ w) := by
    rw [hT, GC.energy_smul_const, half]
    gcongr
    exact (GC.energy_add_le ħ hw _ _).trans (by gcongr; exact GC.energy_add_le ħ hw _ _)
  have h5 : Γ.energy ħ w + Γ.energy ħ w ≤ B.energy ħ w + B'.energy ħ w + R.energy ħ w := by
    have := mul_le_mul_right (h3.trans h4) 2
    rwa [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, two_mul] at this
  have hfin : B.energy ħ w + B'.energy ħ w ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · exact ne_top_of_le_ne_top h.energy_fin (by rw [← e1]; exact le_self_add)
    · exact ne_top_of_le_ne_top h.energy_fin (by rw [← e2]; exact le_self_add)
  have h6 : (B.energy ħ w + B'.energy ħ w) + (D.energy ħ w + D'.energy ħ w)
      ≤ (B.energy ħ w + B'.energy ħ w) + R.energy ħ w := by
    calc _ = (B.energy ħ w + D.energy ħ w) + (B'.energy ħ w + D'.energy ħ w) := by ring
      _ ≤ _ := by rw [e1, e2]; exact h5
  exact (ENNReal.add_le_add_iff_left hfin).1 h6

/-- **Optimality of a part of a minimizer.** -/
theorem GC.IsMinimizer.part {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ : GC d q s}
    (h : Γ.IsMinimizer ħ w) {n : ℕ} {A D : Comp d q s n} (hA : Γ n = A.add D) {R : GC d q s}
    (h1 : R.tot = D.trace) (h2 : R.dens = D.dens) : D.energy ħ w ≤ R.energy ħ w := by
  have half : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := by norm_num
  have h3 := h.two_parts hw h rfl hA hA (R := GC.smul (fun _ => 2) R)
    (by rw [GC.tot_smul_const, h1, half, two_mul]) (by rw [GC.dens_smul_const, h2, two_smul])
  rw [GC.energy_smul_const, half, ← two_mul] at h3
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h3

end GCOT
