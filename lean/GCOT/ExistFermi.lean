import GCOT.Existence
import GCOT.Pauli
import GCOT.Finite

/-!
# Existence of fermionic optimizers

For fermions the kinetic energy and the Pauli principle replace the super-stability. We cover a ball by finitely many small cells. In every
cell the wave functions are close to their averages, by the Poincaré inequality, and at most `q` particles can be in the constant state of
the cell. This replaces the Lieb-Thirring inequality used in the paper.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d q : ℕ}

/-- The canonical basis. -/
noncomputable def eB (d : ℕ) : Module.Basis (Fin d) ℝ (X d) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

lemma eB_apply (c : Fin d) : eB d c = coord c := by unfold eB; simp

lemma eB_repr (x : X d) (c : Fin d) : (eB d).repr x c = x c := by unfold eB; simp

lemma measurable_cellAvg {Y : Type*} [MeasurableSpace Y] (j : ℕ) {f : Y × X d → ℂ} (hf : Measurable f) :
    Measurable (cellAvg volume (eB d) j f) := by
  have h0 : ∀ P : Fin d → ℤ, Measurable fun y : Y => ∫ x in cell (eB d) j P, f (y, x) := fun P =>
    (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (X d)).restrict (cell (eB d) j P)) hf.stronglyMeasurable).measurable
  let G : Y × (Fin d → ℤ) → ℂ := fun p => ∫ x in cell (eB d) j p.2, f (p.1, x)
  have h1 : Measurable G := measurable_from_prod_countable_left h0
  have h2 : Measurable fun z : Y × X d => (z.1, cellOf (eB d) j z.2) := measurable_fst.prodMk ((measurable_cellOf (eB d) j).comp measurable_snd)
  have h3 : Measurable fun z : Y × X d => G (z.1, cellOf (eB d) j z.2) := h1.comp h2
  exact h3.const_mul _

section one

variable {m : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]

lemma benergy_ins (i : Fin (m + 1)) {ψ : Ω × (Fin (m + 1) → Pt d q) → ℂ} (hψ : Measurable ψ) :
    benergy volume (eB d) (restM d q m μ) (ψ ∘ ins i) = kinOne μ i ψ := by
  unfold benergy kinOne
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Flow.energy_comp _ _ (measurePreserving_ins i μ) (fun t p => ?_) hψ
  show ins i (p.1, p.2 + t • eB d c) = _
  rw [eB_apply]
  exact ins_shift i p.1 p.2 (t • coord c)

/-- The constant of the Poincaré inequality. -/
noncomputable def cO (d : ℕ) : ℝ≥0∞ := 2 ^ Fintype.card (Fin d) * Fintype.card (Fin d)

lemma cO_ne_top : cO d ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.natCast_ne_top _)

/-- The normalized constant function in a cell. -/
noncomputable def uC (j : ℕ) (P : Fin d → ℤ) (x : X d) : ℝ :=
  (cell (eB d) j P).indicator (fun _ => (√(cvol (volume : Measure (X d)) (eB d) j).toReal)⁻¹) x

lemma measurable_uC (j : ℕ) (P : Fin d → ℤ) : Measurable (uC j P) := measurable_const.indicator (measurableSet_cell _ _ _)

lemma enorm_uC_const (j : ℕ) : ‖(√(cvol (volume : Measure (X d)) (eB d) j).toReal)⁻¹‖ₑ ^ 2 = (cvol (volume : Measure (X d)) (eB d) j)⁻¹ := by
  have h0 := cvol_toReal_pos (volume : Measure (X d)) (eB d) j
  rw [Flow.enorm_real_sq, inv_pow, Real.sq_sqrt h0.le, ENNReal.ofReal_inv_of_pos h0,
    ENNReal.ofReal_toReal (cvol_ne_top _ _ _)]

lemma uC_norm (j : ℕ) (P : Fin d → ℤ) : ∫⁻ x, ‖uC j P x‖ₑ ^ 2 = 1 := by
  have e : ∀ x, ‖uC j P x‖ₑ ^ 2 = (cell (eB d) j P).indicator (fun _ => (cvol (volume : Measure (X d)) (eB d) j)⁻¹) x := fun x => by
    unfold uC
    by_cases hx : x ∈ cell (eB d) j P
    · rw [indicator_of_mem hx, indicator_of_mem hx, enorm_uC_const]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
  simp only [e]
  rw [lintegral_indicator (measurableSet_cell _ _ _), setLIntegral_const, measure_cell]
  exact ENNReal.inv_mul_cancel (cvol_ne_zero _ _ _) (cvol_ne_top _ _ _)

omit [MeasurableSpace Ω] in
/-- The averages in terms of the occupation of the constant functions. -/
lemma lintegral_cellAvg (i : Fin (m + 1)) (ψ : Ω × (Fin (m + 1) → Pt d q) → ℂ) (j : ℕ) (P : Fin d → ℤ) (y : Ω × ((Fin m → Pt d q) × Fin q)) :
    ∫⁻ x in cell (eB d) j P, ‖cellAvg volume (eB d) j (ψ ∘ ins i) (y, x)‖ₑ ^ 2 = ‖compU (uC j P) ψ i y‖ₑ ^ 2 := by
  have hPm := measurableSet_cell (eB d) j P
  have hv0 := cvol_ne_zero (volume : Measure (X d)) (eB d) j
  have hvt := cvol_ne_top (volume : Measure (X d)) (eB d) j
  set I := ∫ x in cell (eB d) j P, (ψ ∘ ins i) (y, x) with hI
  have h1 : compU (uC j P) ψ i y = (((√(cvol (volume : Measure (X d)) (eB d) j).toReal)⁻¹ : ℝ) : ℂ) * I := by
    unfold compU
    rw [hI, ← integral_const_mul, ← integral_indicator hPm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold uC
    by_cases hx : x ∈ cell (eB d) j P
    · simp only [indicator_of_mem hx]; rfl
    · simp only [indicator_of_notMem hx]; simp
  have h2 : ∀ x ∈ cell (eB d) j P, ‖cellAvg volume (eB d) j (ψ ∘ ins i) (y, x)‖ₑ ^ 2
      = (cvol (volume : Measure (X d)) (eB d) j)⁻¹ ^ 2 * ‖I‖ₑ ^ 2 := by
    intro x hx
    have hx' : cellOf (eB d) j x = P := hx
    unfold cellAvg
    simp only [hx']
    rw [eNorm_mul, mul_pow, eNorm_inv (by exact_mod_cast (cvol_toReal_pos _ _ _).ne'), ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hvt]
  rw [setLIntegral_congr_fun hPm h2, setLIntegral_const, measure_cell, h1, eNorm_mul, mul_pow]
  have h3 : ‖(((√(cvol (volume : Measure (X d)) (eB d) j).toReal)⁻¹ : ℝ) : ℂ)‖ₑ ^ 2 = (cvol (volume : Measure (X d)) (eB d) j)⁻¹ := by
    rw [← enorm_uC_const, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  rw [h3, sq]
  calc _ = (cvol (volume : Measure (X d)) (eB d) j)⁻¹ * ((cvol (volume : Measure (X d)) (eB d) j)⁻¹ * cvol (volume : Measure (X d)) (eB d) j) * ‖I‖ₑ ^ 2 := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hv0 hvt, mul_one]

end one

/-- The set covered by finitely many cells. -/
noncomputable def cellU (j : ℕ) (S : Finset (Fin d → ℤ)) : Set (X d) := ⋃ P ∈ S, cell (eB d) j P

lemma measurableSet_cellU (j : ℕ) (S : Finset (Fin d → ℤ)) : MeasurableSet (cellU j S) :=
  Finset.measurableSet_biUnion _ fun P _ => measurableSet_cell _ _ P

/-- **The Pauli principle in finitely many cells.** -/
theorem Comp.dens_cells_le {n : ℕ} (C : Comp d q .fermion n) (j : ℕ) (S : Finset (Fin d → ℤ)) :
    C.dens (cellU j S) ≤ 2 * (S.card * q * C.trace) + 2 * (cO d * (1 / 4) ^ j * C.kinetic) := by
  cases n with
  | zero =>
    have h0 : C.dens univ = 0 := by rw [C.dens_univ]; simp
    rw [measure_mono_null (subset_univ _) h0]; exact zero_le
  | succ m =>
    have hUm := measurableSet_cellU j S
    have ha : ∀ i k : Fin (m + 1), i ≠ k → ∀ ω z, C.ψ (ω, z ∘ Equiv.swap i k) = - C.ψ (ω, z) := by
      intro i k hik ω z
      rw [C.symm (Equiv.swap i k) ω z]
      show ((Equiv.Perm.sign (Equiv.swap i k) : ℤ) : ℂ) * _ = _
      rw [Equiv.Perm.sign_swap hik]; simp
    have hψ2 : ∫⁻ z, ‖C.ψ z‖ₑ ^ 2 ∂(C.μ.prod (confMeas d q (Fin (m + 1)))) ≠ ∞ := C.fin
    let ν := restM d q m C.μ
    let f : Fin (m + 1) → (C.Ω × ((Fin m → Pt d q) × Fin q)) × X d → ℂ := fun i => C.ψ ∘ ins i
    have hfm : ∀ i, Measurable (f i) := fun i => C.meas.comp (measurePreserving_ins i C.μ).measurable
    have hf2 : ∀ i, ∫⁻ p, ‖f i p‖ₑ ^ 2 ∂(ν.prod volume) ≠ ∞ := fun i => by
      rw [show ∫⁻ p, ‖f i p‖ₑ ^ 2 ∂(ν.prod volume) = _ from (measurePreserving_ins i C.μ).lintegral_comp C.measurable_sq]
      exact C.fin
    let a : Fin (m + 1) → (C.Ω × ((Fin m → Pt d q) × Fin q)) × X d → ℂ := fun i => cellAvg volume (eB d) j (f i)
    -- the density of the set
    have e1 : C.dens (cellU j S) = ∑ i, ∫⁻ p, (cellU j S).indicator 1 p.2 * ‖f i p‖ₑ ^ 2 ∂(ν.prod volume) := by
      rw [C.dens_apply hUm, Comp.ex_oneSum C (measurable_one.indicator hUm)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm : Measurable fun z : C.Ω × (Fin (m + 1) → Pt d q) => (cellU j S).indicator (1 : X d → ℝ≥0∞) (z.2 i).1 * ‖C.ψ z‖ₑ ^ 2 :=
        ((measurable_one.indicator hUm).comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))).mul C.measurable_sq
      unfold Comp.ex expect
      rw [← (measurePreserving_ins i C.μ).lintegral_comp hm]
      refine lintegral_congr fun p => ?_
      rw [show ((ins i p).2 i).1 = p.2 by unfold ins; simp]; rfl
    have hgm : ∀ i, Measurable fun p => ‖f i p‖ₑ ^ 2 := fun i => (hfm i).eNorm.pow_const 2
    -- the averages
    have e2 : ∀ i, ∫⁻ p, (cellU j S).indicator 1 p.2 * ‖a i p‖ₑ ^ 2 ∂(ν.prod volume) ≤ ∑ P ∈ S, ∫⁻ y, ‖compU (uC j P) C.ψ i y‖ₑ ^ 2 ∂ν := by
      intro i
      refine (lintegral_prod_le _).trans ?_
      have hcm : ∀ P, Measurable fun y => ‖compU (uC j P) C.ψ i y‖ₑ ^ 2 := fun P => by
        have hm : Measurable fun p : (C.Ω × ((Fin m → Pt d q) × Fin q)) × X d => (uC j P p.2 : ℂ) * f i p :=
          (Complex.measurable_ofReal.comp ((measurable_uC j P).comp measurable_snd)).mul (hfm i)
        exact (hm.stronglyMeasurable.integral_prod_right').measurable.eNorm.pow_const 2
      rw [← lintegral_finsetSum _ fun P _ => hcm P]
      refine lintegral_mono fun y => ?_
      calc ∫⁻ x, (cellU j S).indicator 1 x * ‖a i (y, x)‖ₑ ^ 2 = ∫⁻ x in cellU j S, ‖a i (y, x)‖ₑ ^ 2 := by
            rw [← lintegral_indicator hUm]
            refine lintegral_congr fun x => ?_
            by_cases hx : x ∈ cellU j S
            · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, one_mul]
            · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
        _ ≤ ∑ P ∈ S, ∫⁻ x in cell (eB d) j P, ‖a i (y, x)‖ₑ ^ 2 := by
            unfold cellU
            refine le_of_eq (lintegral_biUnion_finset (fun P _ P' _ hPP => ?_) (fun P _ => measurableSet_cell _ _ _) _)
            exact Set.disjoint_left.2 fun x hx hx' => hPP ((show cellOf (eB d) j x = P from hx).symm.trans hx')
        _ = _ := Finset.sum_congr rfl fun P _ => lintegral_cellAvg i C.ψ j P y
    -- the Pauli principle
    have e3 : ∑ i, ∑ P ∈ S, ∫⁻ y, ‖compU (uC j P) C.ψ i y‖ₑ ^ 2 ∂ν ≤ S.card * q * C.trace := by
      rw [Finset.sum_comm, mul_assoc, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun P _ => ?_
      have h1 := pauli_min C.μ (measurable_uC j P) (uC_norm j P) (measurableSet_cell (eB d) j P)
        (fun x hx => indicator_of_notMem hx _) C.meas hψ2 ha
      refine h1.trans ?_
      unfold Comp.trace mass
      rw [← lintegral_const_mul _ C.measurable_sq]
      refine lintegral_mono fun z => ?_
      gcongr
      exact min_le_right _ _
    have e4 : ∀ i, ∫⁻ p, ‖f i p - a i p‖ₑ ^ 2 ∂(ν.prod volume) ≤ cO d * (1 / 4) ^ j * kinOne C.μ i C.ψ := fun i => by
      rw [← benergy_ins C.μ i C.meas]
      exact cellAvg_le volume (eB d) ν j (hfm i) (hf2 i)
    rw [e1]
    calc ∑ i, ∫⁻ p, (cellU j S).indicator 1 p.2 * ‖f i p‖ₑ ^ 2 ∂(ν.prod volume)
        ≤ ∑ i, (2 * ∑ P ∈ S, ∫⁻ y, ‖compU (uC j P) C.ψ i y‖ₑ ^ 2 ∂ν + 2 * (cO d * (1 / 4) ^ j * kinOne C.μ i C.ψ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc _ ≤ ∫⁻ p, (2 * ((cellU j S).indicator 1 p.2 * ‖a i p‖ₑ ^ 2) + 2 * ‖f i p - a i p‖ₑ ^ 2) ∂(ν.prod volume) := by
                refine lintegral_mono fun p => ?_
                by_cases hp : p.2 ∈ cellU j S
                · rw [indicator_of_mem hp, Pi.one_apply, one_mul, one_mul, ← mul_add]
                  have := Flow.enorm_add_sq_le (a i p) (f i p - a i p)
                  rwa [add_sub_cancel] at this
                · rw [indicator_of_notMem hp, zero_mul]; exact zero_le
            _ ≤ 2 * (∫⁻ p, (cellU j S).indicator 1 p.2 * ‖a i p‖ₑ ^ 2 ∂(ν.prod volume)) + 2 * ∫⁻ p, ‖f i p - a i p‖ₑ ^ 2 ∂(ν.prod volume) := by
                have hm1 : Measurable fun p => 2 * ‖f i p - a i p‖ₑ ^ 2 :=
                  (((hfm i).sub (measurable_cellAvg j (hfm i))).eNorm.pow_const 2).const_mul _
                rw [lintegral_add_right _ hm1, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
            _ ≤ _ := by gcongr; exacts [e2 i, e4 i]
      _ = 2 * ∑ i, ∑ P ∈ S, ∫⁻ y, ‖compU (uC j P) C.ψ i y‖ₑ ^ 2 ∂ν + 2 * (cO d * (1 / 4) ^ j * C.kinetic) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
      _ ≤ _ := by gcongr

/-- The balls are covered by finitely many cells. -/
lemma exists_cellU (j R : ℕ) : ∃ S : Finset (Fin d → ℤ), Metric.ball (0 : X d) R ⊆ cellU j S := by
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-(2 ^ j * R : ℤ)) (2 ^ j * R), fun x hx => ?_⟩
  have hx' : ‖x‖ < R := by simpa using hx
  refine mem_iUnion₂.2 ⟨cellOf (eB d) j x, ?_, mem_cell _ _ _⟩
  rw [Fintype.mem_piFinset]
  intro c
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have h1 : |x c| ≤ R := (PiLp.norm_apply_le x c).trans hx'.le
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  rw [Finset.mem_Icc]
  unfold cellOf
  rw [eB_repr]
  constructor
  · refine Int.le_floor.2 ?_
    push_cast
    nlinarith
  · have h3 : (⌊(2 : ℝ) ^ j * x c⌋ : ℝ) ≤ ((2 ^ j * R : ℤ) : ℝ) := (Int.floor_le _).trans (by push_cast; nlinarith)
    exact_mod_cast h3

/-- **Tightness of the fermionic states with a bounded kinetic energy.** -/
theorem GC.tail_fermion' {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {T : ℝ≥0∞} (hT : T ≠ ∞) {Γ : ℕ → GC d q .fermion}
    (hd : ∀ k, (Γ k).dens ≤ ρ) (hk : ∀ k, (Γ k).kinetic ≤ T) : GC.Tail ρ Γ := by
  intro R η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  -- the scale of the cells
  have hlim : Tendsto (fun j : ℕ => 2 * (cO d * (1 / 4 : ℝ≥0∞) ^ j * T)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℕ => (1 / 4 : ℝ≥0∞) ^ j) atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [one_div]; exact ENNReal.inv_lt_one.2 (by norm_num))
    have h3 := ENNReal.Tendsto.const_mul (a := 2 * (cO d * T)) h2 (Or.inr (by have := cO_ne_top (d := d); finiteness))
    rw [mul_zero] at h3
    exact h3.congr fun j => by ring
  obtain ⟨j, hj⟩ := ((tendsto_order.1 hlim).2 _ hη2).exists
  obtain ⟨S, hS⟩ := exists_cellU (d := d) j R
  -- the number of particles
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top (show 2 * (S.card * q * ρ univ) ≠ ∞ by finiteness) hη2.ne').ne
  refine ⟨M, fun k => ?_⟩
  have hM0 : (M : ℝ≥0∞) ≠ 0 := (zero_le.trans_lt hM).ne'
  have htail := ((Γ k).tail_trace M).trans (hd k univ)
  have hsh : ∑' n, (Γ k (n + M)).kinetic ≤ T :=
    ((CompleteLattice.summable.sum_add_tsum_nat_add' (f := fun n => (Γ k n).kinetic) (k := M)) ▸ le_add_self :
      ∑' n, (Γ k (n + M)).kinetic ≤ ∑' n, (Γ k n).kinetic).trans (hk k)
  have h1 : 2 * (S.card * q * ∑' n, (Γ k (n + M)).trace) ≤ η / 2 := by
    by_cases hηt : η / 2 = ∞
    · rw [hηt]; exact le_top
    have h3 := (ENNReal.div_le_iff hη2.ne' hηt).1 hM.le
    refine (ENNReal.mul_le_mul_iff_right hM0 (ENNReal.natCast_ne_top M)).1 (le_trans ?_ h3)
    calc (M : ℝ≥0∞) * (2 * (S.card * q * ∑' n, (Γ k (n + M)).trace)) = 2 * (S.card * q * (M * ∑' n, (Γ k (n + M)).trace)) := by ring
      _ ≤ _ := by gcongr
  calc ∑' n, (Γ k (n + M)).dens (Metric.ball 0 R)
      ≤ ∑' n, (2 * (S.card * q * (Γ k (n + M)).trace) + 2 * (cO d * (1 / 4) ^ j * (Γ k (n + M)).kinetic)) :=
        tsum_le_tsum fun n => (measure_mono hS).trans ((Γ k (n + M)).dens_cells_le j S)
    _ = 2 * (S.card * q * ∑' n, (Γ k (n + M)).trace) + 2 * (cO d * (1 / 4) ^ j * ∑' n, (Γ k (n + M)).kinetic) := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ η / 2 + η / 2 := by
        refine add_le_add h1 (le_trans ?_ hj.le)
        gcongr
    _ = η := ENNReal.add_halves η

theorem GC.tail_fermion {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {T : ℝ≥0∞} (hT : T ≠ ∞) {Γ : ℕ → GC d q .fermion}
    (hd : ∀ k, (Γ k).dens = ρ) (hk : ∀ k, (Γ k).kinetic ≤ T) : GC.Tail ρ Γ := GC.tail_fermion' hρ hT (fun k => (hd k).le) hk

/-- **Existence of optimizers for fermions** (`thm:existence`): all the costs `c ≥ 0` are allowed, and after a shift all the stable costs. -/
theorem exists_minimizer_fermion {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {ħ : ℝ} (hħ : ħ ≠ 0) {c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞}
    (hcm : ∀ n, Measurable (c n)) (hF : universalE d q .fermion ħ c ρ ≠ ∞) :
    ∃ Γ : GC d q .fermion, Γ.tot = 1 ∧ Γ.dens = ρ ∧ Γ.energyE ħ c = universalE d q .fermion ħ c ρ := by
  have hħ2 : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hħ
  refine exists_minimizer_of_tail hρ hħ hcm hF fun E hE Γ _ h2 h3 => ?_
  refine GC.tail_fermion hρ (ENNReal.div_ne_top hE hħ2) h2 fun k => ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl hħ2) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact le_self_add.trans (h3 k)

end GCOT
