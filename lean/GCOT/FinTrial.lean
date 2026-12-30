import GCOT.FinProb
import GCOT.Poisson
import GCOT.TransferCore

/-!
# Trial states for the strongly quantum limit of bosons

For every probability `m` on `ℕ^L` with the averages `λ_l = ρ(U_l)` there is a bosonic state with density `ρ`, with the kinetic energy
`∫ |∇√ρ|²` and with the cost `∑ m_ν A(ν)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

variable {d q L : ℕ} {f : X d → ℝ} {ρ : Measure (X d)} {U : Fin L → Set (X d)}

namespace IsComps

variable (hU : IsComps f ρ U)
include hU

lemma sfin : SFinite ρ := by rw [hU.sq.dens]; infer_instance

lemma lintegral_rho {φ : X d → ℝ≥0∞} (hφ : Measurable φ) : ∫⁻ x, φ x ∂ρ = ∫⁻ x, φ x * ‖f x‖ₑ ^ 2 := by
  rw [hU.sq.dens, lintegral_withDensity_eq_lintegral_mul _ (by have := hU.sq.meas; fun_prop) hφ]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, Flow.enorm_real_sq, mul_comm]

lemma rho_ne_top : ρ univ ≠ ∞ := hU.sq.dens_ne_top

lemma lam_ne_top (l : Fin L) : ρ (U l) ≠ ∞ := ne_top_of_le_ne_top hU.rho_ne_top (measure_mono (subset_univ _))

lemma mem_pos {l : Fin L} {x : X d} (hx : x ∈ U l) : 0 < f x := by
  have : x ∈ ⋃ l, U l := mem_iUnion.2 ⟨l, hx⟩
  rwa [hU.union] at this

lemma lam_ne_zero (l : Fin L) : ρ (U l) ≠ 0 := by
  intro h0
  have h1 : ∫⁻ x, (U l).indicator 1 x ∂ρ = 0 := by rw [lintegral_indicator_one (hU.op l).measurableSet, h0]
  have hm : Measurable fun x => (U l).indicator (1 : X d → ℝ≥0∞) x * ‖f x‖ₑ ^ 2 :=
    (measurable_one.indicator (hU.op l).measurableSet).mul (hU.sq.meas.eNorm.pow_const 2)
  rw [hU.lintegral_rho (measurable_one.indicator (hU.op l).measurableSet), lintegral_eq_zero_iff hm] at h1
  have h2 : volume (U l) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h1)
    show ¬ ((U l).indicator (1 : X d → ℝ≥0∞) x * ‖f x‖ₑ ^ 2 = 0)
    rw [indicator_of_mem hx, Pi.one_apply, one_mul, Flow.enorm_real_sq, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos (hU.mem_pos hx) 2
  exact ((hU.op l).measure_pos volume (hU.ne l)).ne' h2

lemma frontier_zero (l : Fin L) {y : X d} (hy : y ∈ frontier (U l)) : f y = 0 := by
  by_contra h0
  have h1 : 0 < f y := lt_of_le_of_ne (hU.sq.nonneg y) (Ne.symm h0)
  have h2 : y ∈ ⋃ l, U l := by rw [hU.union]; exact h1
  obtain ⟨m, hm⟩ := mem_iUnion.1 h2
  rw [(hU.op l).frontier_eq] at hy
  have hlm : m ≠ l := fun h => hy.2 (h ▸ hm)
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hy.1 (U m) (hU.op m) hm
  exact (hU.disj hlm).le_bot ⟨hz1, hz2⟩

lemma compl_zero : ρ (⋃ l, U l)ᶜ = 0 := by
  have hm : MeasurableSet (⋃ l, U l) := MeasurableSet.iUnion fun l => (hU.op l).measurableSet
  rw [← lintegral_indicator_one hm.compl, hU.lintegral_rho (measurable_one.indicator hm.compl)]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ (⋃ l, U l)ᶜ
  · have h1 : f x = 0 := by
      have : ¬ (0 < f x) := fun h => hx (by rw [hU.union]; exact h)
      exact le_antisymm (not_lt.1 this) (hU.sq.nonneg x)
    simp [h1]
  · show (⋃ l, U l)ᶜ.indicator (1 : X d → ℝ≥0∞) x * ‖f x‖ₑ ^ 2 = 0
    rw [indicator_of_notMem hx, zero_mul]

/-- Decomposition of the integrals. -/
lemma lintegral_split {φ : X d → ℝ≥0∞} : ∫⁻ x, φ x ∂ρ = ∑ l, ∫⁻ x in U l, φ x ∂ρ := by
  have h1 : ∫⁻ x, φ x ∂ρ = ∫⁻ x in ⋃ l, U l, φ x ∂ρ := by
    have h2 : ρ.restrict (⋃ l, U l) = ρ := by
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hU.compl_zero)
    rw [h2]
  rw [h1, lintegral_iUnion (fun l => (hU.op l).measurableSet) hU.disj, tsum_fintype]

lemma weiz_le : ∑ l, weiz ((U l).indicator f) ≤ weiz f :=
  weiz_components hU.cont hU.sq.nonneg hU.op hU.disj (fun l _ hy => hU.frontier_zero l hy) hU.sq.sq

/-- The normalized one-particle wave functions. -/
lemma waves [NeZero q] : ∃ u : Fin L → Pt d q → ℝ, (∀ l, Measurable (u l)) ∧ (∀ l, ∫⁻ p, ‖u l p‖ₑ ^ 2 ∂(ptMeas d q) = 1) ∧
    (∀ l (φ : X d → ℝ≥0∞), Measurable φ → ∫⁻ p, φ p.1 ∂(ptLaw (u l)) = (ρ (U l))⁻¹ * ∫⁻ x in U l, φ x ∂ρ) ∧
    ∀ l, ∑ c, (ptFlow d q (coord c)).energy (u l) = (ρ (U l))⁻¹ * weiz ((U l).indicator f) := by
  set a : Fin L → ℝ := fun l => √((ρ (U l))⁻¹).toReal with ha
  have ha2 : ∀ l, ‖a l‖ₑ ^ 2 = (ρ (U l))⁻¹ := fun l => by
    rw [ha, Flow.enorm_real_sq, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 (hU.lam_ne_zero l))]
  have hi : ∀ l, Measurable ((U l).indicator f) := fun l => hU.sq.meas.indicator (hU.op l).measurableSet
  have hg : ∀ l, Measurable fun x => a l * (U l).indicator f x := fun l => (hi l).const_mul _
  have hφ : ∀ l (φ : X d → ℝ≥0∞), Measurable φ → ∫⁻ x, φ x * ‖a l * (U l).indicator f x‖ₑ ^ 2 = (ρ (U l))⁻¹ * ∫⁻ x in U l, φ x ∂ρ := by
    intro l φ hφ
    have hm3 : Measurable fun x => (U l).indicator φ x * ‖f x‖ₑ ^ 2 := (hφ.indicator (hU.op l).measurableSet).mul (hU.sq.meas.eNorm.pow_const 2)
    rw [← lintegral_indicator (hU.op l).measurableSet, hU.lintegral_rho (hφ.indicator (hU.op l).measurableSet), ← lintegral_const_mul _ hm3]
    refine lintegral_congr fun x => ?_
    rw [eNorm_mul, mul_pow, ha2]
    by_cases hx : x ∈ U l
    · simp only [indicator_of_mem hx]; ring
    · simp only [indicator_of_notMem hx]; simp
  have h1 : ∀ l, ∫⁻ x, ‖a l * (U l).indicator f x‖ₑ ^ 2 = 1 := fun l => by
    have := hφ l 1 measurable_one
    simp only [Pi.one_apply, one_mul] at this
    rw [this, setLIntegral_one, ENNReal.inv_mul_cancel (hU.lam_ne_zero l) (hU.lam_ne_top l)]
  choose u h2 h3 h4 h5 using fun l => exists_wave (q := q) (hg l) (h1 l)
  refine ⟨u, h2, h3, fun l φ hm => (h4 l φ hm).trans (hφ l φ hm), fun l => (h5 l).trans ?_⟩
  unfold weiz
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Flow.Reg.energy_const_mul, ha2]

omit hU in
lemma dirD_symm [SFinite ρ] {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (A B : Set (X d)) :
    dirD w (ρ.restrict A) (ρ.restrict B) = dirD w (ρ.restrict B) (ρ.restrict A) := by
  unfold dirD
  rw [lintegral_lintegral_swap (f := fun x y => w (x - y)) (hw.comp (measurable_fst.sub measurable_snd)).aemeasurable]
  refine lintegral_congr fun y => lintegral_congr fun x => ?_
  rw [← hwe, neg_sub]

lemma Acomp_symm {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (l k : Fin L) : Acomp w ρ U l k = Acomp w ρ U k l := by
  have := hU.sfin
  unfold Acomp
  rw [dirD_symm hw hwe, mul_comm (ρ (U l))⁻¹]

omit hU in
/-- Averages of linear functions of `ν`. -/
lemma _root_.GCOT.AdmM.lin {lam : Fin L → ℝ≥0∞} {m : (Fin L → ℕ) → ℝ≥0∞} (hm : AdmM lam m) (b : Fin L → ℝ≥0∞) :
    ∑' ν, m ν * ∑ l, (ν l : ℝ≥0∞) * b l = ∑ l, lam l * b l := by
  have h1 : ∀ ν : Fin L → ℕ, m ν * ∑ l, (ν l : ℝ≥0∞) * b l = ∑ l, m ν * ν l * b l := fun ν => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  simp only [h1]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ENNReal.tsum_mul_right, hm.mean]

omit hU in
/-- Sums over the number of particles. -/
lemma _root_.GCOT.tsum_sectors (a : (Fin L → ℕ) → ℝ≥0∞) : ∑' n, ∑' ν : {ν : Fin L → ℕ // ∑ l, ν l = n}, a ν.1 = ∑' ν, a ν := by
  rw [← (Equiv.sigmaFiberEquiv fun ν : Fin L → ℕ => ∑ l, ν l).tsum_eq a]
  exact (tsum_sigma (f := fun (n : ℕ) (ν : {ν : Fin L → ℕ // ∑ l, ν l = n}) => a ν.1)).symm

omit hU in
lemma _root_.GCOT.lintegral_pair_pi {α : Type*} [MeasurableSpace α] {n : ℕ} (ν : Fin n → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    {i j : Fin n} (hij : i ≠ j) {φ : α × α → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ (z i, z j) ∂(Measure.pi ν) = ∫⁻ x, ∫⁻ y, φ (x, y) ∂(ν j) ∂(ν i) := by
  rw [← lintegral_prod _ hφ.aemeasurable, ← map_pair_pi ν hij, lintegral_map hφ ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]

omit hU in
/-- The cost of independent particles. -/
lemma lintegral_pairSum_pi [SFinite ρ] {u : Fin L → Pt d q → ℝ} (hum : ∀ l, Measurable (u l)) (hu1 : ∀ l, ∫⁻ p, ‖u l p‖ₑ ^ 2 ∂(ptMeas d q) = 1)
    (hulaw : ∀ l (φ : X d → ℝ≥0∞), Measurable φ → ∫⁻ p, φ p.1 ∂(ptLaw (u l)) = (ρ (U l))⁻¹ * ∫⁻ x in U l, φ x ∂ρ)
    {w : X d → ℝ≥0∞} (hw : Measurable w) {n : ℕ} (τ : Fin n → Fin L) :
    ∫⁻ z, pairSum w Finset.univ z ∂(Measure.pi fun i => ptLaw (u (τ i))) = costTwo (Acomp w ρ U) (cntT τ) := by
  have hpr : ∀ l, IsProbabilityMeasure (ptLaw (u l)) := fun l => isProb_ptLaw (hum l) (hu1 l)
  have hwm : Measurable fun p : Pt d q × Pt d q => w (p.1.1 - p.2.1) := hw.comp (by fun_prop)
  have hm1 : ∀ i j : Fin n, Measurable fun z : Fin n → Pt d q => w ((z i).1 - (z j).1) := fun i j => hw.comp (by fun_prop)
  have e1 : ∀ x, Measurable fun y => w (x - y) := fun x => hw.comp (measurable_const.sub measurable_id)
  have h2 : ∀ i j : Fin n, i ≠ j → ∫⁻ z, w ((z i).1 - (z j).1) ∂(Measure.pi fun i => ptLaw (u (τ i))) = Acomp w ρ U (τ i) (τ j) := by
    intro i j hij
    have h4 := lintegral_pair_pi (fun i => ptLaw (u (τ i))) hij hwm
    have e2 : Measurable fun x => ∫⁻ y in U (τ j), w (x - y) ∂ρ := (hw.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
    refine h4.trans ?_
    have h5 : ∀ p : Pt d q, ∫⁻ p' : Pt d q, w (p.1 - p'.1) ∂(ptLaw (u (τ j))) = (ρ (U (τ j)))⁻¹ * ∫⁻ y in U (τ j), w (p.1 - y) ∂ρ :=
      fun p => hulaw _ _ (e1 p.1)
    simp only [h5]
    rw [hulaw _ (fun x => (ρ (U (τ j)))⁻¹ * ∫⁻ y in U (τ j), w (x - y) ∂ρ) (e2.const_mul _), lintegral_const_mul _ e2, ← mul_assoc]
    rfl
  unfold pairSum
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hm1 i j, ← sum_pairs_cnt]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ fun j _ => hm1 i j]
  exact Finset.sum_congr rfl fun j hj => h2 i j (Finset.ne_of_mem_erase hj).symm

set_option maxHeartbeats 1000000 in
/-- **The trial states.** -/
theorem exists_trial_fin [NeZero q] {m : (Fin L → ℕ) → ℝ≥0∞} (hm : AdmM (fun l => ρ (U l)) m) :
    ∃ Γ : GC d q .boson, Γ.tot = 1 ∧ Γ.dens = ρ ∧ Γ.kinetic ≤ weiz f ∧
      ∀ w : X d → ℝ≥0∞, Measurable w → (∀ x, w (-x) = w x) → Γ.cost w = ∑' ν, m ν * costNu (Acomp w ρ U) ν := by
  classical
  have hsf := hU.sfin
  obtain ⟨u, hum, hu1, hulaw, huk⟩ := hU.waves (q := q)
  have hpr : ∀ l, IsProbabilityMeasure (ptLaw (u l)) := fun l => isProb_ptLaw (hum l) (hu1 l)
  have hmt : ∀ ν, m ν ≠ ∞ := fun ν => ne_top_of_le_ne_top ENNReal.one_ne_top (hm.tot ▸ le_tsum m ν)
  have hτ : ∀ n, ∀ ν : {ν : Fin L → ℕ // ∑ l, ν l = n}, ∃ τ : Fin n → Fin L, cntT τ = ν.1 := by
    rintro n ⟨ν, rfl⟩; exact exists_cnt ν
  choose τ hτ using hτ
  let R : (n : ℕ) → {ν : Fin L → ℕ // ∑ l, ν l = n} × (Fin n → Pt d q) → ℝ := fun n z =>
    √(m z.1.1).toReal * prodW (fun i => u (τ n z.1 i)) z.2
  let G : (n : ℕ) → {ν : Fin L → ℕ // ∑ l, ν l = n} × (Fin n → Pt d q) → ℂ := fun n z => (R n z : ℂ)
  have hPm : ∀ n ν, Measurable (prodW fun i => u (τ n ν i)) := fun n ν => measurable_prodW fun i => hum _
  have hRm : ∀ n, Measurable (R n) := fun n => measurable_from_prod_countable_right fun ν =>
    show Measurable fun z => √(m ν.1).toReal * prodW (fun i => u (τ n ν i)) z from (hPm n ν).const_mul _
  have hGm : ∀ n, Measurable (G n) := fun n => Complex.measurable_ofReal.comp (hRm n)
  let Q : (n : ℕ) → {ν : Fin L → ℕ // ∑ l, ν l = n} → Measure (Fin n → Pt d q) := fun n ν => Measure.pi fun i => ptLaw (u (τ n ν i))
  -- the averages
  have hE : ∀ n (F : (Fin n → Pt d q) → ℝ≥0∞), Measurable F → expect Measure.count (G n) F = ∑' ν, m ν.1 * ∫⁻ z, F z ∂(Q n ν) := by
    intro n F hF
    unfold expect
    have hm1 : Measurable fun z : {ν : Fin L → ℕ // ∑ l, ν l = n} × (Fin n → Pt d q) => F z.2 * ‖G n z‖ₑ ^ 2 :=
      (hF.comp measurable_snd).mul ((hGm n).eNorm.pow_const 2)
    rw [lintegral_countable_prod _ hm1]
    refine tsum_congr fun ν => ?_
    have hm2 : Measurable fun z => ‖prodW (fun i => u (τ n ν i)) z‖ₑ ^ 2 := (hPm n ν).eNorm.pow_const 2
    show _ = m ν.1 * ∫⁻ z, F z ∂(Measure.pi fun i => ptLaw (u (τ n ν i)))
    rw [← law_prodW (fun i => hum _) (fun i => by rw [hu1]; exact ENNReal.one_ne_top), lintegral_withDensity_eq_lintegral_mul _ hm2 hF,
      ← lintegral_const_mul _ (hm2.mul hF)]
    refine lintegral_congr fun z => ?_
    show F z * ‖((√(m ν.1).toReal * prodW (fun i => u (τ n ν i)) z : ℝ) : ℂ)‖ₑ ^ 2 = _
    rw [enorm_ofReal_sq, eNorm_mul, mul_pow, Flow.enorm_real_sq (√_), Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hmt _), Pi.mul_apply]
    ring
  have hQp : ∀ n ν, IsProbabilityMeasure (Q n ν) := fun n ν => by
    show IsProbabilityMeasure (Measure.pi fun i => ptLaw (u (τ n ν i))); infer_instance
  have hmass : ∀ n, mass Measure.count (G n) = ∑' ν : {ν : Fin L → ℕ // ∑ l, ν l = n}, m ν.1 := fun n => by
    rw [mass_eq_expect, hE n 1 measurable_one]
    refine tsum_congr fun ν => ?_
    simp
  have hmass_fin : ∀ n, mass Measure.count (G n) ≠ ∞ := fun n => by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [hmass, ← hm.tot, ← tsum_sectors m]
    exact le_tsum (fun n => ∑' ν : {ν : Fin L → ℕ // ∑ l, ν l = n}, m ν.1) n
  choose C hC1 hC2 using fun n => exists_boson (Measure.count : Measure {ν : Fin L → ℕ // ∑ l, ν l = n}) (hGm n) (hmass_fin n)
  refine ⟨C, ?_, ?_, ?_, fun w hw hwe => ?_⟩
  · -- the trace
    show ∑' n, (C n).trace = 1
    rw [← hm.tot, ← tsum_sectors m]
    refine tsum_congr fun n => ?_
    rw [Comp.trace_eq_ex, hC1 n 1 measurable_one fun _ _ => rfl, ← mass_eq_expect, hmass]
  · -- the density
    refine Comp.measure_ext_lintegral fun φ hφ => ?_
    refine (GC.lintegral_dens C φ).trans ?_
    simp only [Comp.lintegral_dens _ hφ]
    have h1 : ∀ n, (C n).ex (oneSum φ Finset.univ) = ∑' ν : {ν : Fin L → ℕ // ∑ l, ν l = n},
        m ν.1 * ∑ l, (ν.1 l : ℝ≥0∞) * ((ρ (U l))⁻¹ * ∫⁻ x in U l, φ x ∂ρ) := by
      intro n
      rw [hC1 n _ (measurable_oneSum hφ _) fun π x => Equiv.sum_comp π fun i => φ (x i).1, hE n _ (measurable_oneSum hφ _)]
      refine tsum_congr fun ν => ?_
      congr 1
      unfold oneSum
      have hm1 : ∀ i : Fin n, Measurable fun z : Fin n → Pt d q => φ (z i).1 := fun i => hφ.comp (by fun_prop)
      rw [lintegral_finsetSum _ fun i _ => hm1 i]
      have h2 : ∀ i, ∫⁻ z, φ (z i).1 ∂(Q n ν) = (ρ (U (τ n ν i)))⁻¹ * ∫⁻ x in U (τ n ν i), φ x ∂ρ := fun i => by
        rw [← hulaw _ φ hφ]
        exact (measurePreserving_eval (fun i => ptLaw (u (τ n ν i))) i).lintegral_comp (hφ.comp measurable_fst)
      simp only [h2]
      rw [sum_comp_cnt (τ n ν) fun l => (ρ (U l))⁻¹ * ∫⁻ x in U l, φ x ∂ρ, hτ]
    simp only [h1]
    rw [tsum_sectors fun ν => m ν * ∑ l, (ν l : ℝ≥0∞) * ((ρ (U l))⁻¹ * ∫⁻ x in U l, φ x ∂ρ), hm.lin, hU.lintegral_split]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, ENNReal.mul_inv_cancel (hU.lam_ne_zero l) (hU.lam_ne_top l), one_mul]
  · -- the kinetic energy
    have h1 : ∀ n, (C n).kinetic ≤ ∑' ν : {ν : Fin L → ℕ // ∑ l, ν l = n}, m ν.1 * ∑ l, (ν.1 l : ℝ≥0∞) * ((ρ (U l))⁻¹ * weiz ((U l).indicator f)) := by
      intro n
      refine (hC2 n).trans ?_
      have h2 : ∀ i c, ((partFlow d q (Fin n) i (coord c)).prodRight (Measure.count : Measure {ν : Fin L → ℕ // ∑ l, ν l = n})).energy (G n)
          ≤ ∑' ν : {ν : Fin L → ℕ // ∑ l, ν l = n}, m ν.1 * (ptFlow d q (coord c)).energy (u (τ n ν i)) := by
        intro i c
        refine (Flow.energy_ofReal _ (R n)).le.trans ?_
        refine (energy_countable_prod_le _ (hRm n)).trans (tsum_le_tsum fun ν => le_of_eq ?_)
        show (partFlow d q (Fin n) i (coord c)).energy (fun z => √(m ν.1).toReal * prodW (fun i => u (τ n ν i)) z) = _
        rw [Flow.Reg.energy_const_mul, energy_prodW (fun i => hum _), Flow.enorm_real_sq, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hmt _)]
        simp only [hu1, Finset.prod_const_one, one_mul]
      unfold kin kinOne
      calc ∑ i, ∑ c, ((partFlow d q (Fin n) i (coord c)).prodRight (Measure.count : Measure {ν : Fin L → ℕ // ∑ l, ν l = n})).energy (G n)
          ≤ ∑ i, ∑ c, ∑' ν : {ν : Fin L → ℕ // ∑ l, ν l = n}, m ν.1 * (ptFlow d q (coord c)).energy (u (τ n ν i)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => h2 i c
        _ = ∑' ν : {ν : Fin L → ℕ // ∑ l, ν l = n}, ∑ i, ∑ c, m ν.1 * (ptFlow d q (coord c)).energy (u (τ n ν i)) := by
            rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        _ = _ := by
            refine tsum_congr fun ν => ?_
            rw [← hτ n ν, ← sum_comp_cnt (τ n ν) fun l => (ρ (U l))⁻¹ * weiz ((U l).indicator f), Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← huk, Finset.mul_sum]
    show ∑' n, (C n).kinetic ≤ _
    refine (tsum_le_tsum h1).trans ?_
    rw [tsum_sectors fun ν => m ν * ∑ l, (ν l : ℝ≥0∞) * ((ρ (U l))⁻¹ * weiz ((U l).indicator f)), hm.lin]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) hU.weiz_le
    rw [← mul_assoc, ENNReal.mul_inv_cancel (hU.lam_ne_zero l) (hU.lam_ne_top l), one_mul]
  · -- the cost
    have h1 : ∀ n, 2 * (C n).cost w = ∑' ν : {ν : Fin L → ℕ // ∑ l, ν l = n}, m ν.1 * (2 * costNu (Acomp w ρ U) ν.1) := by
      intro n
      have hwm : Measurable fun p : Pt d q × Pt d q => w (p.1.1 - p.2.1) := hw.comp (by fun_prop)
      have e1 := hC1 n _ (measurable_pairSum (q := q) hw Finset.univ) fun π x => pairSum_comp w (by simp) x
      have e2 := hE n _ (measurable_pairSum (q := q) hw Finset.univ)
      rw [(C n).two_mul_cost hw hwe, e1, e2]
      refine tsum_congr fun ν => ?_
      rw [two_mul_costNu (hU.Acomp_symm hw hwe), ← hτ n ν]
      congr 1
      exact lintegral_pairSum_pi hum hu1 hulaw hw (τ n ν)
    have h3 : 2 * ∑' n, (C n).cost w = 2 * ∑' ν, m ν * costNu (Acomp w ρ U) ν := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      simp only [h1]
      rw [tsum_sectors fun ν => m ν * (2 * costNu (Acomp w ρ U) ν)]
      exact tsum_congr fun ν => by ring
    exact (ENNReal.mul_right_inj two_ne_zero (by norm_num)).1 h3

end IsComps

end GCOT
