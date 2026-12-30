import GCOT.RatioEnergy

/-!
# The signed ratio of two real occupied wave functions

For two occupied real waves, the image of the weighted gradient energy
under their signed ratio is a constant multiple of Lebesgue measure
on every bounded interval (`thm:fer_nodes` (i), equation `eq:fer_ratio`).
We compare the interval against (0,1) using the phase rotations of
`GCOT.RatioRotation`. No sign condition is imposed on the pair.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace GCOT

variable {d q n : ℕ} {s : Stat}
  {u v : (Fin n → Pt d q) → ℝ} {a b : ℝ}

/-- The integral of `u² |∇(v/u)|²` on the open ratio interval `(a,b)`,
using the quotient rule on `u ≠ 0` and summing over all partial derivatives. -/
def ratioMass (u v : (Fin n → Pt d q) → ℝ) (a b : ℝ) : ℝ :=
  ∑ i, ∑ c, ∫ z, (if u z ≠ 0 ∧ a < v z / u z ∧ v z / u z < b then
    (pd i c v z - (v z / u z) * pd i c u z)^2 else 0) ∂confMeas d q (Fin n)

namespace Ratio

lemma mass_eq (hu : ConfReg u) (hv : ConfReg v) (a b : ℝ) :
    ratioMass u v a b = ∑ i, ∑ c, mass (partFlow d q (Fin n) i (coord c)) (Flow.cpl u v) a b := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => integral_congr_ae ?_
  filter_upwards [(hu i c).deriv_cpl (hv i c)] with z hz
  rw [hz]
  rfl

private lemma turn_sq (a b t : ℝ) (z : Fin n → Pt d q) :
    ‖(turn a b t ∘ Flow.cpl u v) z‖ₑ ^ 2 = ‖u z‖ₑ ^ 2 + ‖v z‖ₑ ^ 2 := by
  rw [Function.comp_apply,Flow.enorm_sq_eq_ofReal,turn_norm,← Flow.enorm_sq_eq_ofReal]
  exact Flow.enorm_cpl_sq _ _

private lemma competitor (hu : RealWave s u) (hv : RealWave s v) (hab : a < b) (t : ℝ) :
    ∃ C : Comp d q s n, C.law = (hu.comp.add hv.comp).law ∧ C.kinetic =
      ∑ i, ∑ c, (partFlow d q (Fin n) i (coord c)).energy (turn a b t ∘ Flow.cpl u v) := by
  obtain ⟨K, hK⟩ := turn_lip hab t
  have hm := hK.continuous.measurable.comp (Flow.measurable_cpl hu.meas hv.meas)
  have hs : s.Sym (turn a b t ∘ Flow.cpl u v) := by
    intro π z
    simp only [Function.comp_apply]
    rcases s.sgn_cases π with h | h
    · have e : Flow.cpl u v (z ∘ π) = Flow.cpl u v z := by
        unfold Flow.cpl; rw [(hu.sym_real π z).1 h, (hv.sym_real π z).1 h]
      rw [e,h,one_mul]
    · have e : Flow.cpl u v (z ∘ π) = -Flow.cpl u v z := by
        unfold Flow.cpl; rw [(hu.sym_real π z).2 h, (hv.sym_real π z).2 h]; exact Complex.ext rfl rfl
      rw [e,turn_neg,h,neg_one_mul]
  have hfin : ∫⁻ z, ‖(turn a b t ∘ Flow.cpl u v) z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) ≠ ∞ := by
    simp only [turn_sq]
    rw [lintegral_add_left (hu.meas.eNorm.pow_const 2)]
    exact ENNReal.add_ne_top.mpr ⟨hu.fin,hv.fin⟩
  refine ⟨Comp.pure _ hm hs hfin, ?_, Comp.kinetic_pure _ _ _⟩
  rw [Comp.law_pure, Comp.law_add, hu.law, hv.law, ← withDensity_add_left (by have := hu.meas; fun_prop)]
  congr 1; ext1 z
  rw [turn_sq, Flow.enorm_real_sq, Flow.enorm_real_sq, Pi.add_apply]

/-- Two equally weighted occupied vectors of minimizers minimize the sum
of the kinetic energies against any replacement with the same joint law. -/
private lemma kinetic_min {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w)
    {Γ Γ' : GC d q s} (h : Γ.IsMinimizer ħ w) (h' : Γ'.IsMinimizer ħ w)
    (hρ : Γ'.dens = Γ.dens) (hu : RealWave s u) (hv : RealWave s v) {ε : ℝ≥0} (hε : ε ≠ 0)
    (hA : (Γ n).HasPart ε hu.comp) (hA' : (Γ' n).HasPart ε hv.comp) :
    ConfReg u ∧ ConfReg v ∧ ∀ Φ : Comp d q s n, Φ.law = (hu.comp.add hv.comp).law →
      hu.comp.kinetic + hv.comp.kinetic ≤ Φ.kinetic := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨A', hA'⟩ := hA'
  obtain ⟨m1, r1⟩ := h.upd hw hA
  obtain ⟨m2, r2⟩ := h'.upd hw hA'
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by simpa using hε
  have e1 : (hu.comp.smul ε).energy ħ w ≠ ∞ := by
    have := m1.comp_energy_ne_top n
    rw [GC.upd_same, Comp.energy_add ħ hw] at this
    exact (ENNReal.add_ne_top.1 this).2
  have e2 : (hv.comp.smul ε).energy ħ w ≠ ∞ := by
    have := m2.comp_energy_ne_top n
    rw [GC.upd_same, Comp.energy_add ħ hw] at this
    exact (ENNReal.add_ne_top.1 this).2
  rw [Comp.energy_smul] at e1 e2
  have e1' : hu.comp.energy ħ w ≠ ∞ := fun h1 => e1 (by rw [h1, ENNReal.mul_top hε0])
  have e2' : hv.comp.energy ħ w ≠ ∞ := fun h1 => e2 (by rw [h1, ENNReal.mul_top hε0])
  have k1 := Comp.kinetic_ne_top_of_energy hħ e1'
  have k2 := Comp.kinetic_ne_top_of_energy hħ e2'
  have g1 := hu.reg k1
  have g2 := hv.reg k2
  refine ⟨g1, g2, ?_⟩
  intro Φ hlaw'
  have key := m1.two_parts hw m2 (by rw [r1, r2, hρ]) (GC.upd_same Γ n _) (GC.upd_same Γ' n _)
    (R := GC.single n (Φ.smul ε))
    (by rw [GC.tot_single, Comp.trace_smul, Comp.trace_smul, Comp.trace_smul, Comp.trace_congr hlaw',
      Comp.trace_add, mul_add])
    (by rw [GC.dens_single, Comp.dens_smul, Comp.dens_smul, Comp.dens_smul, Comp.dens_congr hlaw',
      Comp.dens_add, smul_add])
  rw [GC.energy_single, Comp.energy_smul, Comp.energy_smul, Comp.energy_smul, ← mul_add,
    ENNReal.mul_le_mul_iff_right hε0 (by simp)] at key
  have hc : Φ.cost w = hu.comp.cost w + hv.comp.cost w := by
    rw [Comp.cost_congr hw hlaw', Comp.cost_add hw]
  have hħ2 : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by simpa using hħ
  have hfin : hu.comp.cost w + hv.comp.cost w ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨(ENNReal.add_ne_top.mp e1').2, (ENNReal.add_ne_top.mp e2').2⟩
  apply (ENNReal.mul_le_mul_iff_right hħ2 ENNReal.ofReal_ne_top).mp
  apply (ENNReal.add_le_add_iff_right hfin).mp
  rw [mul_add, add_add_add_comm, ← hc]
  exact key

private def total (f : (Fin n → Pt d q) → ℂ) :=
  ∑ i, ∑ c, (partFlow d q (Fin n) i (coord c)).energy f

private def totalRemainder (f : (Fin n → Pt d q) → ℂ) (a b : ℝ) :=
  ∑ i, ∑ c, remainder (partFlow d q (Fin n) i (coord c)) f a b

private lemma total_fin {f : (Fin n → Pt d q) → ℂ} (hf : ConfReg f) : total f ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun c _ => (hf i c).en

private lemma total_real {f : (Fin n → Pt d q) → ℂ} (hf : ConfReg f) :
    (total f).toReal = ∑ i, ∑ c, ((partFlow d q (Fin n) i (coord c)).energy f).toReal := by
  rw [total, ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr fun c _ => (hf i c).en)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_sum fun c _ => (hf i c).en

private lemma expansion_total (hu : ConfReg u) (hv : ConfReg v) (hab : a < b) (t : ℝ) :
    (total (turn a b t ∘ Flow.cpl u v)).toReal = (total (Flow.cpl u v)).toReal +
      2*t * ((b-a)⁻¹ * ratioMass u v a b - ratioMass u v 0 1) +
      t^2 * totalRemainder (Flow.cpl u v) a b := by
  have hf : ConfReg (Flow.cpl u v) := fun i c => (hu i c).cpl (hv i c)
  have hg : ConfReg (turn a b t ∘ Flow.cpl u v) := fun i c => turn_reg (hf i c) hab t
  rw [total_real hg,total_real hf,mass_eq hu hv,mass_eq hu hv,totalRemainder]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => energy_turn (hf i c) hab t

private lemma linear_zero {M B Q : ℝ} (h : ∀ t : ℝ, M ≤ M + 2*t*B + t^2*Q) : B = 0 := by
  by_contra hn
  have hp : 0 < |Q|+1 := by positivity
  have h' : 0 ≤ 2*(-B/(|Q|+1))*B + (-B/(|Q|+1))^2*Q := by
    linarith only [h (-B/(|Q|+1))]
  field_simp at h'
  nlinarith [sq_pos_of_ne_zero hn, mul_le_mul_of_nonneg_right (le_abs_self Q) (sq_nonneg B),
    mul_nonneg (abs_nonneg Q) (sq_nonneg B)]

end Ratio

open Ratio

/-- `thm:fer_nodes` (i), `eq:fer_ratio`. A single nonnegative constant works
for all open intervals of the signed ratio, including intervals crossing zero. -/
theorem nodes_ratio {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w)
    {Γ Γ' : GC d q s} (h : Γ.IsMinimizer ħ w) (h' : Γ'.IsMinimizer ħ w)
    (hρ : Γ'.dens = Γ.dens) (hu : RealWave s u) (hv : RealWave s v) {ε : ℝ≥0} (hε : ε ≠ 0)
    (hA : (Γ n).HasPart ε hu.comp) (hA' : (Γ' n).HasPart ε hv.comp) :
    ConfReg u ∧ ConfReg v ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ a b : ℝ, a < b → ratioMass u v a b = c * (b-a) := by
  obtain ⟨gu,gv,hmin⟩ := kinetic_min hħ hw h h' hρ hu hv hε hA hA'
  have hf : ConfReg (Flow.cpl u v) := fun i c => (gu i c).cpl (gv i c)
  refine ⟨gu,gv,ratioMass u v 0 1,?_,?_⟩
  · rw [mass_eq gu gv]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => interval_nonneg ..
  intro a b hab
  have e : total (Flow.cpl u v) = hu.comp.kinetic + hv.comp.kinetic := by
    rw [hu.kinetic,hv.kinetic,total]
    simp only [Flow.energy_cpl hu.meas hv.meas,Finset.sum_add_distrib]
  have hx : (b-a)⁻¹ * ratioMass u v a b - ratioMass u v 0 1 = 0 := by
    apply linear_zero (M := (total (Flow.cpl u v)).toReal)
      (Q := totalRemainder (Flow.cpl u v) a b)
    intro t
    rw [← expansion_total gu gv hab t]
    have hg : ConfReg (turn a b t ∘ Flow.cpl u v) := fun i c => turn_reg (hf i c) hab t
    apply (ENNReal.toReal_le_toReal (total_fin hf) (total_fin hg)).mpr
    obtain ⟨C,hl,hk⟩ := competitor hu hv hab t
    rw [e]
    exact (hmin C hl).trans_eq hk
  rw [sub_eq_zero, ← div_eq_inv_mul] at hx
  exact (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hx

end GCOT
