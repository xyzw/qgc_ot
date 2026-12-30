import GCOT.NecMain

/-!
# The mixture of one particle and `N` particles
-/

open MeasureTheory Filter Topology Set Laplacian
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d q n N : ℕ} {s : Stat}

/-- The state with the components `t C₁` and `(1-t) C_N`. -/
noncomputable def GC.two (t : ℝ≥0) (C₁ : Comp d q s 1) (CN : Comp d q s N) : GC d q s :=
  ((GC.single 1 C₁).smul fun _ => t).add ((GC.single N CN).smul fun _ => 1 - t)

section two

variable {t : ℝ≥0} (ht : t < 1) {C₁ : Comp d q s 1} {CN : Comp d q s N} (h1 : C₁.trace = 1) (hN : CN.trace = 1)

include ht h1 hN in
lemma GC.two_tot : (GC.two t C₁ CN).tot = 1 := by
  unfold GC.two
  rw [GC.tot_add, GC.tot_smul_const, GC.tot_smul_const, GC.tot_single, GC.tot_single, h1, hN, mul_one, mul_one, ← ENNReal.coe_add,
    add_tsub_cancel_of_le ht.le, ENNReal.coe_one]

lemma GC.two_dens : (GC.two t C₁ CN).dens = t • C₁.dens + (1 - t) • CN.dens := by
  unfold GC.two
  rw [GC.dens_add, GC.dens_smul_const, GC.dens_smul_const, GC.dens_single, GC.dens_single]

lemma GC.two_trace (n : ℕ) : (GC.two t C₁ CN n).trace = t * (if n = 1 then C₁.trace else 0) + (1 - t : ℝ≥0) * (if n = N then CN.trace else 0) := by
  show (((GC.single 1 C₁) n).smul t |>.add (((GC.single N CN) n).smul (1 - t))).trace = _
  rw [Comp.trace_add, Comp.trace_smul, Comp.trace_smul]
  congr 2
  · split_ifs with h
    · subst h; rw [GC.single_same]
    · rw [GC.single_ne h, Comp.trace_zero]
  · split_ifs with h
    · subst h; rw [GC.single_same]
    · rw [GC.single_ne h, Comp.trace_zero]

include ht h1 hN in
lemma GC.two_supp (h0 : 0 < t) : (GC.two t C₁ CN).supp = {1, N} := by
  ext n
  show (GC.two t C₁ CN n).trace ≠ 0 ↔ _
  rw [GC.two_trace, h1, hN]
  have h2 : ((1 - t : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (tsub_pos_of_lt ht).ne'
  have h3 : (t : ℝ≥0∞) ≠ 0 := by simpa using h0.ne'
  generalize ((1 - t : ℝ≥0) : ℝ≥0∞) = r at h2
  by_cases a : n = 1 <;> by_cases b : n = N <;> simp [a, b, h3, h2]

lemma GC.two_kinetic (hk1 : C₁.kinetic ≠ ∞) (hkN : CN.kinetic ≠ ∞) :
    (GC.two t C₁ CN).kinetic ≠ ∞ ∧ (GC.two t C₁ CN).kinetic.toReal ≤ t * C₁.kinetic.toReal + (1 - t : ℝ≥0) * CN.kinetic.toReal := by
  have h : ∀ (n : ℕ) (C : Comp d q s n) (c : ℝ≥0), ((GC.single n C).smul fun _ => c).kinetic = c * C.kinetic := fun n C c => by
    unfold GC.kinetic GC.smul
    simp_rw [Comp.kinetic_smul]
    rw [ENNReal.tsum_mul_left, tsum_eq_single n fun m hm => by rw [GC.single_ne hm, Comp.kinetic_zero], GC.single_same]
  have h2 := GC.kinetic_add_le ((GC.single 1 C₁).smul fun _ => t) ((GC.single N CN).smul fun _ => 1 - t)
  rw [h, h] at h2
  have h3 : (t : ℝ≥0∞) * C₁.kinetic ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hk1
  have h4 : ((1 - t : ℝ≥0) : ℝ≥0∞) * CN.kinetic ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hkN
  have h5 := ENNReal.add_ne_top.2 ⟨h3, h4⟩
  refine ⟨ne_top_of_le_ne_top h5 h2, (ENNReal.toReal_mono h5 h2).trans (le_of_eq ?_)⟩
  rw [ENNReal.toReal_add h3 h4, ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl

lemma GC.two_cost (hk1 : C₁.cost coul ≠ ∞) (hkN : CN.cost coul ≠ ∞) :
    (GC.two t C₁ CN).cost coul ≠ ∞ ∧ ((GC.two t C₁ CN).cost coul).toReal = t * (C₁.cost coul).toReal + (1 - t : ℝ≥0) * (CN.cost coul).toReal := by
  have h : ∀ (n : ℕ) (C : Comp d q s n) (c : ℝ≥0), ((GC.single n C).smul fun _ => c).cost coul = c * C.cost coul := fun n C c => by
    unfold GC.cost GC.smul
    simp_rw [Comp.cost_smul]
    rw [ENNReal.tsum_mul_left, tsum_eq_single n fun m hm => by rw [GC.single_ne hm, Comp.cost_zero], GC.single_same]
  have h2 := GC.cost_add (measurable_coul (d := d)) ((GC.single 1 C₁).smul fun _ => t) ((GC.single N CN).smul fun _ => 1 - t)
  rw [h, h] at h2
  have h3 : (t : ℝ≥0∞) * C₁.cost coul ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hk1
  have h4 : ((1 - t : ℝ≥0) : ℝ≥0∞) * CN.cost coul ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hkN
  have h5 := ENNReal.add_ne_top.2 ⟨h3, h4⟩
  have h6 : (GC.two t C₁ CN).cost coul = t * C₁.cost coul + (1 - t : ℝ≥0) * CN.cost coul := h2
  rw [h6]
  refine ⟨h5, ?_⟩
  rw [ENNReal.toReal_add h3 h4, ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl

end two

/-! ### Optimality -/

/-- The properties (i) and (ii) of `thm:necessity`. -/
def NecOpt (ħ : ℝ) (C₁ : Comp d q s 1) (CN : Comp d q s N) : Prop :=
  ∀ t : ℝ≥0, 0 < t → t < 1 →
    (GC.two t C₁ CN).kinetic ≠ ∞ ∧ (GC.two t C₁ CN).IsMinimizer ħ coul ∧ (GC.two t C₁ CN).supp = {1, N} ∧
      (∃ f, SqrtDens f (GC.two t C₁ CN).dens) ∧ (GC.two t C₁ CN).dens univ = t + (1 - t) * N ∧
      ∀ Γ : GC d q s, Γ.IsMinimizer ħ coul → Γ.dens = (GC.two t C₁ CN).dens →
        (Γ 1).trace = t ∧ (∃ n, N ≤ n ∧ n ∈ Γ.supp) ∧
        (Summable (fun n : ℕ => (Γ n).trace.toReal * ((n : ℝ) - (Γ.dens univ).toReal) ^ 2) →
          (t : ℝ) * (1 - t) * ((N : ℝ) - 1) ^ 2 ≤ ∑' n : ℕ, (Γ n).trace.toReal * ((n : ℝ) - (Γ.dens univ).toReal) ^ 2)

section opt

variable {ħ κ r₀ R δ μ₀ m : ℝ} {B γ b₀ : X d → ℝ}

/-- The energies of the competitors. -/
lemma competitors (D : NecData d ħ κ B γ r₀ R) (E : NecBump d b₀ δ) (hδ : δ ≤ r₀ / 2) (hμ : κ < μ₀) (hμδ : μ₀ < 1 / (2 * δ))
    (hopt : ∀ (n : ℕ) (C' : Comp d q s n), C'.trace = 1 → C'.dens {x | B x ≠ 0}ᶜ = 0 → C'.FinE (potT ħ B m) → -μ₀ ≤ C'.eV ħ (potT ħ B m))
    (Γ : GC d q s) (g1 : Γ.tot = 1) (hv : Integrable (potV ħ B m b₀ μ₀) Γ.dens) (hs : Γ.dens ({x | b₀ x ≠ 0} ∪ {x | B x ≠ 0})ᶜ = 0)
    (g3 : Γ.energy ħ coul ≠ ∞) :
    (∀ n, -μ₀ * (Γ n).trace.toReal ≤ (Γ n).eV ħ (potV ħ B m b₀ μ₀) ∧ ((Γ n).eV ħ (potV ħ B m b₀ μ₀) = -μ₀ * (Γ n).trace.toReal →
        (n = 0 → (Γ n).trace = 0) ∧ (n = 1 → (Γ n).dens {x | B x ≠ 0} = 0) ∧ (2 ≤ n → (Γ n).dens {x | b₀ x ≠ 0} = 0))) ∧
      HasSum (fun n => (Γ n).eV ħ (potV ħ B m b₀ μ₀) - -μ₀ * (Γ n).trace.toReal)
        ((Γ.energy ħ coul).toReal + ∫ x, potV ħ B m b₀ μ₀ x ∂Γ.dens - -μ₀ * 1) ∧
      HasSum (fun n => (Γ n).trace.toReal) 1 := by
  have hħ2 : 0 < ħ ^ 2 := pow_pos D.hħ 2
  have hħ3 : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 D.hħ.ne'
  have g4 : Γ.kinetic ≠ ∞ := fun h => g3 (by unfold GC.energy; rw [h, ENNReal.mul_top hħ3, top_add])
  have g5 : Γ.cost coul ≠ ∞ := ne_top_of_le_ne_top g3 le_add_self
  obtain ⟨e1, e2⟩ := Γ.hasSum_eV (ħ := ħ) g4 g5 hv
  have g1' : ∑' n, (Γ n).trace = 1 := g1
  have e3 : HasSum (fun n => (Γ n).trace.toReal) 1 := by
    have h0 : ∑' n, (Γ n).trace ≠ ∞ := by rw [g1']; exact ENNReal.one_ne_top
    have h5 := (ENNReal.summable_toReal h0).hasSum
    rwa [← ENNReal.tsum_toReal_eq fun n => (Γ n).trace_ne_top, g1', ENNReal.toReal_one] at h5
  have her : (Γ.energy ħ coul).toReal = ħ ^ 2 * Γ.kinetic.toReal + (Γ.cost coul).toReal := by
    unfold GC.energy
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top g4) g5, ENNReal.toReal_mul, ENNReal.toReal_ofReal hħ2.le]
  have hsn : ∀ n, (Γ n).dens ({x | b₀ x ≠ 0} ∪ {x | B x ≠ 0})ᶜ = 0 := fun n =>
    le_antisymm ((Measure.le_iff'.1 (Measure.le_sum (fun n => (Γ n).dens) n) _).trans hs.le) zero_le
  refine ⟨fun n => lower_all D E hδ hμ hμδ hopt (Γ n) (hsn n) (e1 n), ?_, e3⟩
  have e5 := e2.sub (e3.mul_left (-μ₀))
  have e6 : ħ ^ 2 * Γ.kinetic.toReal + ∫ x, potV ħ B m b₀ μ₀ x ∂Γ.dens + (Γ.cost coul).toReal - -μ₀ * 1
      = (Γ.energy ħ coul).toReal + ∫ x, potV ħ B m b₀ μ₀ x ∂Γ.dens - -μ₀ * 1 := by rw [her]; ring
  rw [e6] at e5
  exact e5

set_option maxHeartbeats 1000000 in
theorem necOpt_of (D : NecData d ħ κ B γ r₀ R) (E : NecBump d b₀ δ) (hδ : δ ≤ r₀ / 2) (hμ : κ < μ₀) (hμδ : μ₀ < 1 / (2 * δ))
    (hopt : ∀ (n : ℕ) (C' : Comp d q s n), C'.trace = 1 → C'.dens {x | B x ≠ 0}ᶜ = 0 → C'.FinE (potT ħ B m) → -μ₀ ≤ C'.eV ħ (potT ħ B m))
    {C₁ : Comp d q s 1} (a1 : C₁.trace = 1) (a2 : C₁.dens {x | b₀ x ≠ 0}ᶜ = 0) (a3 : C₁.FinE (potV ħ B m b₀ μ₀))
    (a4 : C₁.eV ħ (potV ħ B m b₀ μ₀) = -μ₀) {CN : Comp d q s N} (hN : 1 < N)
    (b1 : CN.trace = 1) (b2 : CN.dens {x | B x ≠ 0}ᶜ = 0) (b3 : CN.FinE (potV ħ B m b₀ μ₀)) (b4 : CN.eV ħ (potV ħ B m b₀ μ₀) = -μ₀) :
    NecOpt ħ C₁ CN := by
  intro t ht0 ht1
  set v := potV ħ B m b₀ μ₀ with hv
  set A : Set (X d) := {x | b₀ x ≠ 0} with hA
  set T : Set (X d) := {x | B x ≠ 0} with hT
  have hAm : MeasurableSet A := (isOpen_ne_fun E.hb.continuous continuous_const).measurableSet
  have hTm : MeasurableSet T := D.measurableSet
  set Γt := GC.two t C₁ CN with hΓt
  have hħ2 : 0 < ħ ^ 2 := pow_pos D.hħ 2
  have hs : ((1 - t : ℝ≥0) : ℝ) = 1 - t := by rw [NNReal.coe_sub ht1.le]; rfl
  have htot : Γt.tot = 1 := GC.two_tot ht1 a1 b1
  have hdens : Γt.dens = t • C₁.dens + (1 - t) • CN.dens := GC.two_dens
  obtain ⟨k1, k2⟩ := GC.two_kinetic (t := t) a3.kin b3.kin
  obtain ⟨c1, c2⟩ := GC.two_cost (t := t) a3.cost b3.cost
  have hvt : Integrable v Γt.dens := by
    rw [hdens]; exact (a3.pot.smul_measure_nnreal).add_measure (b3.pot.smul_measure_nnreal)
  have hvi : ∫ x, v x ∂Γt.dens = t * ∫ x, v x ∂C₁.dens + (1 - t) * ∫ x, v x ∂CN.dens := by
    rw [hdens, integral_add_measure a3.pot.smul_measure_nnreal b3.pot.smul_measure_nnreal, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      NNReal.smul_def, NNReal.smul_def, hs, smul_eq_mul, smul_eq_mul]
  have hun : Γt.dens univ = t + (1 - t) * N := by
    rw [hdens]
    show (t • C₁.dens) univ + ((1 - t) • CN.dens) univ = _
    rw [smul_apply, smul_apply, C₁.dens_univ, CN.dens_univ, a1, b1, ENNReal.smul_def, ENNReal.smul_def]
    simp
  have hunt : Γt.dens univ ≠ ∞ := by
    rw [hun]; exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) (ENNReal.natCast_ne_top N)⟩
  have hunr : (Γt.dens univ).toReal = t + (1 - t) * N := by
    rw [hun, ← ENNReal.coe_one, ← ENNReal.coe_sub, ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N)),
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, hs, ENNReal.toReal_natCast]
  have henfin : Γt.energy ħ coul ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top k1, c1⟩
  have her : ∀ Γ : GC d q s, Γ.kinetic ≠ ∞ → Γ.cost coul ≠ ∞ → (Γ.energy ħ coul).toReal = ħ ^ 2 * Γ.kinetic.toReal + (Γ.cost coul).toReal := fun Γ h1 h2 => by
    unfold GC.energy
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1) h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hħ2.le]
  have hupper : (Γt.energy ħ coul).toReal + ∫ x, v x ∂Γt.dens ≤ -μ₀ := by
    rw [her Γt k1 c1, hvi, c2, hs]
    rw [hs] at k2
    unfold Comp.eV at a4 b4
    have ht1' : (0 : ℝ) ≤ 1 - t := by have : (t : ℝ) < 1 := by exact_mod_cast ht1
                                      linarith
    have h1 := mul_le_mul_of_nonneg_left k2 hħ2.le
    calc _ ≤ ħ ^ 2 * (t * C₁.kinetic.toReal + (1 - t) * CN.kinetic.toReal) + (t * (C₁.cost coul).toReal + (1 - t) * (CN.cost coul).toReal)
          + (t * ∫ x, v x ∂C₁.dens + (1 - t) * ∫ x, v x ∂CN.dens) := by linarith
      _ = t * (ħ ^ 2 * C₁.kinetic.toReal + ∫ x, v x ∂C₁.dens + (C₁.cost coul).toReal)
          + (1 - t) * (ħ ^ 2 * CN.kinetic.toReal + ∫ x, v x ∂CN.dens + (CN.cost coul).toReal) := by ring
      _ = _ := by rw [a4, b4]; ring
  have hsuppt : Γt.dens (A ∪ T)ᶜ = 0 := by
    rw [hdens]
    show (t • C₁.dens) _ + ((1 - t) • CN.dens) _ = 0
    rw [smul_apply, smul_apply, measure_mono_null (compl_subset_compl.2 subset_union_left) a2, measure_mono_null (compl_subset_compl.2 subset_union_right) b2]
    simp
  have key := fun (Γ : GC d q s) (g1 : Γ.tot = 1) (g2 : Γ.dens = Γt.dens) (g3 : Γ.energy ħ coul ≠ ∞) =>
    competitors D E hδ hμ hμδ hopt Γ g1 (g2 ▸ hvt) (g2 ▸ hsuppt) g3
  have hmin : ∀ Γ : GC d q s, Γ.tot = 1 → Γ.dens = Γt.dens → Γt.energy ħ coul ≤ Γ.energy ħ coul := by
    intro Γ g1 g2
    by_cases g3 : Γ.energy ħ coul = ∞
    · rw [g3]; exact le_top
    obtain ⟨e1, e2, -⟩ := key Γ g1 g2 g3
    rw [g2] at e2
    have h1 := e2.nonneg fun n => sub_nonneg.2 (e1 n).1
    rw [← ENNReal.toReal_le_toReal henfin g3]
    linarith
  refine ⟨k1, ⟨htot, hunt, henfin, hmin⟩, GC.two_supp ht1 a1 b1 ht0, ⟨_, Γt.sqrtDens k1 hunt⟩, hun, fun Γ hΓ hd => ?_⟩
  obtain ⟨e1, e2, e3⟩ := key Γ hΓ.tot_eq hd hΓ.energy_fin
  rw [hd] at e2
  have h1 : (Γ.energy ħ coul).toReal ≤ (Γt.energy ħ coul).toReal := ENNReal.toReal_mono henfin (hΓ.min Γt htot hd.symm)
  have h2 := e2.nonneg fun n => sub_nonneg.2 (e1 n).1
  have h3 : (Γ.energy ħ coul).toReal + ∫ x, v x ∂Γt.dens - -μ₀ * 1 = 0 := by linarith
  rw [h3, hasSum_zero_iff_of_nonneg fun n => sub_nonneg.2 (e1 n).1] at e2
  have h4 := fun n => (e1 n).2 (sub_eq_zero.1 (congrFun e2 n))
  have h0 : (Γ 0).trace = 0 := (h4 0).1 rfl
  have hdA : Γ.dens A = (Γ 1).dens A := by
    unfold GC.dens
    rw [Measure.sum_apply _ hAm]
    refine tsum_eq_single 1 fun n hn => ?_
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 0 := by omega
      subst this
      rw [(Γ 0).dens_of_trace h0]; rfl
    · exact (h4 n).2.2 h
  have hd1 : (Γ 1).dens A = (Γ 1).trace := by
    have h5 : (Γ 1).dens Aᶜ = 0 := by
      refine measure_mono_null (t := T ∪ (A ∪ T)ᶜ) (fun x hx => ?_) (measure_union_null ((h4 1).2.1 rfl)
        (le_antisymm ((Measure.le_iff'.1 (Measure.le_sum (fun n => (Γ n).dens) 1) _).trans (show Γ.dens _ ≤ 0 from (hd ▸ hsuppt).le)) zero_le))
      by_cases h : x ∈ T
      · exact Or.inl h
      · exact Or.inr fun h6 => h6.elim hx h
    have h6 := measure_add_measure_compl (μ := (Γ 1).dens) hAm
    rw [h5, add_zero, (Γ 1).dens_univ] at h6
    simpa using h6
  have htA : Γt.dens A = t := by
    rw [hdens]
    show (t • C₁.dens) _ + ((1 - t) • CN.dens) _ = _
    have h5 : CN.dens A = 0 := measure_mono_null (show A ⊆ Tᶜ from fun x hx h => h (B_zero D E hδ hx)) b2
    have h6 := measure_add_measure_compl (μ := C₁.dens) hAm
    rw [a2, add_zero, C₁.dens_univ, a1] at h6
    rw [smul_apply, smul_apply, h5, h6, ENNReal.smul_def]; simp
  have ht : (Γ 1).trace = t := by rw [← hd1, ← hdA, hd, htA]
  have e4 : HasSum (fun n : ℕ => (n : ℝ) * (Γ n).trace.toReal) (t + (1 - t) * N) := by
    have h5 := Γ.dens_univ
    have h6 : ∑' n : ℕ, (n : ℝ≥0∞) * (Γ n).trace ≠ ∞ := by rw [← h5, hd]; exact hunt
    have h7 := (ENNReal.summable_toReal h6).hasSum
    rw [← ENNReal.tsum_toReal_eq fun n => ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (Γ n).trace_ne_top, ← h5, hd, hunr] at h7
    refine h7.congr_fun fun n => by rw [ENNReal.toReal_mul]; simp
  obtain ⟨f1, f2⟩ := num_lemma (fun n => ENNReal.toReal_nonneg) e3 e4 (by rw [h0]; rfl) (by rw [ht]; rfl) (by exact_mod_cast ht1) hN
  refine ⟨ht, ?_, ?_⟩
  · obtain ⟨n, hn, hn2⟩ := f1
    exact ⟨n, hn, fun h => hn2 (by rw [show (Γ n).trace = 0 from h]; rfl)⟩
  · rw [hd, hunr]; exact f2

end opt

end GCOT
