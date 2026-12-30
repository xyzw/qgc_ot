import GCOT.Master
import GCOT.Tensor
import GCOT.Localize

/-!
# Exchange monotonicity for bosons

The theorem `thm:qmonot` of the paper, for bosons: for two components `N`, `K` of a minimizer and for
every Lipschitz function `θ`,

`½ ∬ w m_θ (ρ⁽²⁾_N + ρ⁽²⁾_K) ≤ ∬ w m_θ ρ_N ⊗ ρ_K + ħ² ∫ |∇θ|² (ρ_N + ρ_K)`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- `m_θ(x,y) = cos²θ(x) sin²θ(y) + sin²θ(x) cos²θ(y)`: the probability that two particles of the
same system are separated. -/
noncomputable def mTh {d : ℕ} (θ : X d → ℝ) (x y : X d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.cos (θ x) ^ 2 * Real.sin (θ y) ^ 2 + Real.sin (θ x) ^ 2 * Real.cos (θ y) ^ 2)

/-- `1 - m_θ`. -/
noncomputable def nTh {d : ℕ} (θ : X d → ℝ) (x y : X d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.cos (θ x) ^ 2 * Real.cos (θ y) ^ 2 + Real.sin (θ x) ^ 2 * Real.sin (θ y) ^ 2)

lemma mTh_add_nTh {d : ℕ} (θ : X d → ℝ) (x y : X d) : mTh θ x y + nTh θ x y = 1 := by
  unfold mTh nTh
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
  congr 1
  have h1 := Real.sin_sq_add_cos_sq (θ x)
  have h2 := Real.sin_sq_add_cos_sq (θ y)
  linear_combination (Real.sin (θ y) ^ 2 + Real.cos (θ y) ^ 2) * h1 + h2

lemma measurable_mTh {d : ℕ} {θ : X d → ℝ} (hθ : Measurable θ) :
    Measurable fun p : X d × X d => mTh θ p.1 p.2 := by
  unfold mTh; fun_prop

lemma measurable_nTh {d : ℕ} {θ : X d → ℝ} (hθ : Measurable θ) :
    Measurable fun p : X d × X d => nTh θ p.1 p.2 := by
  unfold nTh; fun_prop

/-! ### Sums over the sets of selected particles -/

section sums

variable {d q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma pairSum_eq (w : X d → ℝ≥0∞) (S : Finset ι) (z : ι → Pt d q) :
    pairSum w S z = ∑ i, ∑ j ∈ Finset.univ.erase i,
      (if i ∈ S ∧ j ∈ S then 1 else 0) * w ((z i).1 - (z j).1) := by
  unfold pairSum
  have h : ∀ i, ∑ j ∈ Finset.univ.erase i,
      (if i ∈ S ∧ j ∈ S then 1 else 0) * w ((z i).1 - (z j).1)
      = if i ∈ S then ∑ j ∈ S.erase i, w ((z i).1 - (z j).1) else 0 := by
    intro i
    by_cases hi : i ∈ S
    · have e : (Finset.univ.erase i) ∩ S = S.erase i := by ext j; simp
      simp only [hi, true_and, ite_true, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_mem, e]
    · simp [hi]
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The total interaction of the two new systems, averaged over the exchange. -/
lemma sum_loc_pairSum (w : X d → ℝ≥0∞) (A B : ι → ℝ≥0∞) (hAB : ∀ i, A i + B i = 1)
    (z : ι → Pt d q) :
    ∑ S, loc S A B * (pairSum w S z + pairSum w Sᶜ z)
      = ∑ i, ∑ j ∈ Finset.univ.erase i, (A i * A j + B i * B j) * w ((z i).1 - (z j).1) := by
  have h : ∀ S, loc S A B * (pairSum w S z + pairSum w Sᶜ z)
      = ∑ i, ∑ j ∈ Finset.univ.erase i,
        (loc S A B * (if i ∈ S ∧ j ∈ S then 1 else 0)
          + loc S A B * (if i ∈ Sᶜ ∧ j ∈ Sᶜ then 1 else 0)) * w ((z i).1 - (z j).1) := by
    intro S
    rw [pairSum_eq, pairSum_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_loc_mem A B hAB hij,
    sum_loc_not_mem A B hAB hij]

variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]

/-- Expectations of observables depending on the selected set. -/
lemma sum_expect_partU (σ : ι → Bool) {θ : X d → ℝ} (hθ : Measurable θ)
    {f : P × (ι → Pt d q) → ℂ} (hf : Measurable f) {F : Finset ι → (ι → Pt d q) → ℝ≥0∞}
    (hF : ∀ S, Measurable (F S)) :
    ∑ S, expect μ (fun z => (partU σ θ S z.2 : ℂ) * f z) (F S)
      = expect μ f fun z => ∑ S, ENNReal.ofReal (partU σ θ S z ^ 2) * F S z := by
  unfold expect
  have hm : ∀ S, Measurable fun z : P × (ι → Pt d q) =>
      ENNReal.ofReal (partU σ θ S z.2 ^ 2) * F S z.2 * ‖f z‖ₑ ^ 2 := by
    intro S
    have h1 : Measurable fun z : P × (ι → Pt d q) => partU σ θ S z.2 :=
      (measurable_partU σ hθ S).comp measurable_snd
    have h2 : Measurable fun z : P × (ι → Pt d q) => F S z.2 := (hF S).comp measurable_snd
    fun_prop
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum _ fun S _ => hm S]
  refine Finset.sum_congr rfl fun S _ => lintegral_congr fun z => ?_
  have : ‖(partU σ θ S z.2 : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (partU σ θ S z.2 ^ 2) := by
    rw [Flow.enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [eNorm_mul, mul_pow, this]; ring

lemma ofReal_partU_sq (σ : ι → Bool) (θ : X d → ℝ) (S : Finset ι) (z : ι → Pt d q) :
    ENNReal.ofReal (partU σ θ S z ^ 2)
      = loc S (fun i => ENNReal.ofReal (ampA (σ i) (θ (z i).1) ^ 2))
          (fun i => ENNReal.ofReal (ampB (σ i) (θ (z i).1) ^ 2)) := by
  unfold partU
  rw [loc_pow]
  unfold loc
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => sq_nonneg _),
    ENNReal.ofReal_prod_of_nonneg fun _ _ => sq_nonneg _,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => sq_nonneg _]

lemma ofReal_amp_sq (σ : Bool) (t : ℝ) :
    ENNReal.ofReal (ampA σ t ^ 2) + ENNReal.ofReal (ampB σ t ^ 2) = 1 := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), amp_sq, ENNReal.ofReal_one]

lemma sum_ofReal_partU_sq (σ : ι → Bool) (θ : X d → ℝ) (z : ι → Pt d q) :
    ∑ S, ENNReal.ofReal (partU σ θ S z ^ 2) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, sum_partU_sq, ENNReal.ofReal_one]

end sums

/-- The interaction of two particles of the same system which are not separated. -/
noncomputable def sameSum {d q n : ℕ} (w : X d → ℝ≥0∞) (θ : X d → ℝ) (x : Fin n → Pt d q) : ℝ≥0∞ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, w ((x i).1 - (x j).1) * nTh θ (x i).1 (x j).1

/-- The interaction of the two new systems, in terms of the original ones. -/
lemma exchange_cost {d q N K : ℕ} {w : X d → ℝ≥0∞} (hwe : ∀ x, w (-x) = w x) (θ : X d → ℝ)
    (z : Fin N ⊕ Fin K → Pt d q) :
    ∑ S, ENNReal.ofReal (partU Sum.isLeft θ S z ^ 2) * (pairSum w S z + pairSum w Sᶜ z)
      = (sameSum w θ (z ∘ Sum.inl) + sameSum w θ (z ∘ Sum.inr))
        + 2 * ∑ j, ∑ k, w ((z (Sum.inl j)).1 - (z (Sum.inr k)).1)
          * mTh θ (z (Sum.inl j)).1 (z (Sum.inr k)).1 := by
  simp_rw [ofReal_partU_sq]
  rw [sum_loc_pairSum w _ _ (fun i => ofReal_amp_sq _ _)]
  have he : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (i : κ) (g : κ → ℝ≥0∞),
      ∑ j ∈ Finset.univ.erase i, g j = ∑ j, if j ≠ i then g j else 0 := by
    intro κ _ _ i g
    rw [← Finset.filter_ne' , Finset.sum_filter]
  have hc : ∀ t, ENNReal.ofReal (ampA true t ^ 2) = ENNReal.ofReal (Real.cos t ^ 2)
      ∧ ENNReal.ofReal (ampB true t ^ 2) = ENNReal.ofReal (Real.sin t ^ 2)
      ∧ ENNReal.ofReal (ampA false t ^ 2) = ENNReal.ofReal (Real.sin t ^ 2)
      ∧ ENNReal.ofReal (ampB false t ^ 2) = ENNReal.ofReal (Real.cos t ^ 2) := by
    intro t; simp [ampA, ampB]
  have hn : ∀ x y : X d, nTh θ x y
      = ENNReal.ofReal (Real.cos (θ x) ^ 2) * ENNReal.ofReal (Real.cos (θ y) ^ 2)
        + ENNReal.ofReal (Real.sin (θ x) ^ 2) * ENNReal.ofReal (Real.sin (θ y) ^ 2) := by
    intro x y
    unfold nTh
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
  have hm : ∀ x y : X d, mTh θ x y
      = ENNReal.ofReal (Real.cos (θ x) ^ 2) * ENNReal.ofReal (Real.sin (θ y) ^ 2)
        + ENNReal.ofReal (Real.sin (θ x) ^ 2) * ENNReal.ofReal (Real.cos (θ y) ^ 2) := by
    intro x y
    unfold mTh
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
  unfold sameSum
  simp_rw [he, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, (hc _).1, (hc _).2.1, (hc _).2.2.1, (hc _).2.2.2,
    ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, ite_true,
    Function.comp_apply, hn, hm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap : ∑ k : Fin K, ∑ j : Fin N,
      (ENNReal.ofReal (Real.sin (θ (z (Sum.inr k)).1) ^ 2)
          * ENNReal.ofReal (Real.cos (θ (z (Sum.inl j)).1) ^ 2)
        + ENNReal.ofReal (Real.cos (θ (z (Sum.inr k)).1) ^ 2)
          * ENNReal.ofReal (Real.sin (θ (z (Sum.inl j)).1) ^ 2))
        * w ((z (Sum.inr k)).1 - (z (Sum.inl j)).1)
      = ∑ j : Fin N, ∑ k : Fin K, w ((z (Sum.inl j)).1 - (z (Sum.inr k)).1)
        * (ENNReal.ofReal (Real.cos (θ (z (Sum.inl j)).1) ^ 2)
            * ENNReal.ofReal (Real.sin (θ (z (Sum.inr k)).1) ^ 2)
          + ENNReal.ofReal (Real.sin (θ (z (Sum.inl j)).1) ^ 2)
            * ENNReal.ofReal (Real.cos (θ (z (Sum.inr k)).1) ^ 2)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← hwe ((z (Sum.inl j)).1 - (z (Sum.inr k)).1), neg_sub]; ring
  have hinr : ∑ k : Fin K, ∑ j : Fin K, (if ¬ j = k then
      (ENNReal.ofReal (Real.sin (θ (z (Sum.inr k)).1) ^ 2)
          * ENNReal.ofReal (Real.sin (θ (z (Sum.inr j)).1) ^ 2)
        + ENNReal.ofReal (Real.cos (θ (z (Sum.inr k)).1) ^ 2)
          * ENNReal.ofReal (Real.cos (θ (z (Sum.inr j)).1) ^ 2))
        * w ((z (Sum.inr k)).1 - (z (Sum.inr j)).1) else 0)
      = ∑ k : Fin K, ∑ j : Fin K, (if ¬ j = k then
      (ENNReal.ofReal (Real.cos (θ (z (Sum.inr k)).1) ^ 2)
          * ENNReal.ofReal (Real.cos (θ (z (Sum.inr j)).1) ^ 2)
        + ENNReal.ofReal (Real.sin (θ (z (Sum.inr k)).1) ^ 2)
          * ENNReal.ofReal (Real.sin (θ (z (Sum.inr j)).1) ^ 2))
        * w ((z (Sum.inr k)).1 - (z (Sum.inr j)).1) else 0) := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · rw [add_comm (_ * _)]
  rw [hswap, hinr, two_mul]
  simp_rw [mul_comm (w _)]
  ring

/-! ### The exchange monotonicity -/

/-- The last step of the proof of the exchange monotonicity, for both statistics: the part of the
interaction which is not affected by the exchange is subtracted on both sides. -/
theorem exchange_conclusion {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q s} (h : Γ.IsMinimizer ħ w) (N K : ℕ)
    {θ : X d → ℝ} (hθm : Measurable θ) {a T U G : ℝ≥0∞}
    (key : 2 * ((Γ K).trace * (Γ N).energy ħ w + (Γ N).trace * (Γ K).energy ħ w)
      ≤ 2 * (ENNReal.ofReal (ħ ^ 2) * T) + U)
    (hkin : T ≤ ((Γ K).trace * (Γ N).kinetic + (Γ N).trace * (Γ K).kinetic) + G)
    (hcost : U ≤ ((Γ K).trace * ∫⁻ p, w (p.1 - p.2) * nTh θ p.1 p.2 ∂(Γ N).pair
          + (Γ N).trace * ∫⁻ p, w (p.1 - p.2) * nTh θ p.1 p.2 ∂(Γ K).pair)
        + a * (2 * ∫⁻ x, ∫⁻ y, w (x - y) * mTh θ x y ∂(Γ K).dens ∂(Γ N).dens)) :
    (Γ K).trace * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ N).pair
        + (Γ N).trace * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ K).pair
      ≤ 2 * (ENNReal.ofReal (ħ ^ 2) * G)
        + a * (2 * ∫⁻ x, ∫⁻ y, w (x - y) * mTh θ x y ∂(Γ K).dens ∂(Γ N).dens) := by
  set C := Γ N
  set C' := Γ K
  have hwm : Measurable fun p : X d × X d => w (p.1 - p.2) * mTh θ p.1 p.2 :=
    (hw.comp (by fun_prop)).mul (measurable_mTh hθm)
  have hsplit : ∀ {n : ℕ} (D : Comp d q s n), 2 * D.cost w
      = ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂D.pair
        + ∫⁻ p, w (p.1 - p.2) * nTh θ p.1 p.2 ∂D.pair := by
    intro n D
    rw [D.two_mul_cost_eq_pair hw hwe, ← lintegral_add_left hwm]
    refine lintegral_congr fun p => ?_
    rw [← mul_add, mTh_add_nTh, mul_one]
  have hE : C.energy ħ w ≠ ∞ := h.comp_energy_ne_top N
  have hE' : C'.energy ħ w ≠ ∞ := h.comp_energy_ne_top K
  have hfinite : 2 * (C'.trace * C.energy ħ w + C.trace * C'.energy ħ w) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top C'.trace_ne_top hE, ENNReal.mul_ne_top C.trace_ne_top hE'⟩)
  set R := 2 * (ENNReal.ofReal (ħ ^ 2) * (C'.trace * C.kinetic + C.trace * C'.kinetic))
    + (C'.trace * ∫⁻ p, w (p.1 - p.2) * nTh θ p.1 p.2 ∂C.pair
        + C.trace * ∫⁻ p, w (p.1 - p.2) * nTh θ p.1 p.2 ∂C'.pair) with hR
  have hlhs : 2 * (C'.trace * C.energy ħ w + C.trace * C'.energy ħ w)
      = R + (C'.trace * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂C.pair
        + C.trace * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂C'.pair) := by
    unfold Comp.energy
    calc _ = 2 * (ENNReal.ofReal (ħ ^ 2) * (C'.trace * C.kinetic + C.trace * C'.kinetic))
          + (C'.trace * (2 * C.cost w) + C.trace * (2 * C'.cost w)) := by ring
      _ = _ := by rw [hsplit, hsplit, hR]; ring
  have hRfin : R ≠ ∞ := fun hh => hfinite (by rw [hlhs, hh, top_add])
  rw [hlhs] at key
  refine (ENNReal.add_le_add_iff_left hRfin).1 (key.trans ?_)
  calc _ ≤ 2 * (ENNReal.ofReal (ħ ^ 2) * ((C'.trace * C.kinetic + C.trace * C'.kinetic) + G))
        + ((C'.trace * ∫⁻ p, w (p.1 - p.2) * nTh θ p.1 p.2 ∂C.pair
          + C.trace * ∫⁻ p, w (p.1 - p.2) * nTh θ p.1 p.2 ∂C'.pair)
        + a * (2 * ∫⁻ x, ∫⁻ y, w (x - y) * mTh θ x y ∂C'.dens ∂C.dens)) := by gcongr
    _ = _ := by rw [hR]; ring

/-- Exchange monotonicity for bosons, before normalizing the components. -/
theorem exchange_monotonicity_aux {d q : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .boson} (h : Γ.IsMinimizer ħ w) (N K : ℕ)
    {θ : X d → ℝ} {L : ℝ≥0} (hθ : LipschitzWith L θ) :
    (Γ K).trace * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ N).pair
        + (Γ N).trace * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ K).pair
      ≤ 2 * (ENNReal.ofReal (ħ ^ 2) * ((Γ K).trace * ∫⁻ x, gradSq θ x ∂(Γ N).dens
          + (Γ N).trace * ∫⁻ x, gradSq θ x ∂(Γ K).dens))
        + 2 * ∫⁻ x, ∫⁻ y, w (x - y) * mTh θ x y ∂(Γ K).dens ∂(Γ N).dens := by
  have hθm := hθ.continuous.measurable
  set C := Γ N with hC
  set C' := Γ K with hC'
  set μ := C.μ.prod C'.μ
  set f := tens C.ψ C'.ψ with hf
  have hfm : Measurable f := measurable_tens C.meas C'.meas
  have hfmass : mass μ f = C.trace * C'.trace := mass_tens C C'
  have hffin : mass μ f ≠ ∞ := by
    rw [hfmass]; exact ENNReal.mul_ne_top C.trace_ne_top C'.trace_ne_top
  set g : Finset (Fin N ⊕ Fin K) → (C.Ω × C'.Ω) × (Fin N ⊕ Fin K → Pt d q) → ℂ :=
    fun S z => (partU Sum.isLeft θ S z.2 : ℂ) * f z with hg
  have hgm : ∀ S, Measurable (g S) := fun S =>
    (Complex.measurable_ofReal.comp ((measurable_partU _ hθm S).comp measurable_snd)).mul hfm
  -- the variational inequality
  have key := h.master hw hwe N K μ (fun S : Finset (Fin N ⊕ Fin K) => S) (f := g) hgm
    (fun _ => trivial) (fun _ => trivial)
    (by
      simp_rw [mass_eq_expect]
      rw [sum_expect_partU μ Sum.isLeft hθm hfm (F := fun _ => 1) (fun _ => measurable_one)]
      simp only [Pi.one_apply, mul_one, sum_ofReal_partU_sq]
      rw [mul_comm, ← hfmass, mass_eq_expect]; rfl)
    (by
      intro φ hφ
      rw [sum_expect_partU μ Sum.isLeft hθm hfm (F := fun _ => oneSum φ Finset.univ)
        (fun _ => measurable_oneSum hφ _)]
      simp_rw [← Finset.sum_mul, sum_ofReal_partU_sq, one_mul]
      exact expect_tens_oneSum C C' hφ)
  -- the kinetic energy
  have hkin : ∑ S, kin μ (g S) ≤ (C'.trace * C.kinetic + C.trace * C'.kinetic)
      + (C'.trace * ∫⁻ x, gradSq θ x ∂C.dens + C.trace * ∫⁻ x, gradSq θ x ∂C'.dens) := by
    have hgr := measurable_gradSq hθ.continuous
    have e1 : kin μ f = C'.trace * C.kinetic + C.trace * C'.kinetic := by
      rw [hf, kin_tens C.μ C'.μ C.meas C'.meas, mul_comm]; rfl
    rw [← expect_tens_oneSum C C' hgr, ← e1]
    unfold kin
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ =>
      sum_kinOne_partU_le μ Sum.isLeft hθ hfm hffin i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]; congr 1
    unfold expect oneSum
    simp_rw [Finset.sum_mul]
    rw [lintegral_finsetSum]
    intro i _
    exact (hgr.comp (f := fun z : (C.Ω × C'.Ω) × (Fin N ⊕ Fin K → Pt d q) => (z.2 i).1)
      (by fun_prop)).mul (hfm.eNorm.pow_const 2)
  -- the interaction
  have hnm := measurable_nTh hθm
  have hmm := measurable_mTh hθm
  have hsm : ∀ n : ℕ, Measurable (sameSum (q := q) (n := n) w θ) := by
    intro n
    have h1 : ∀ i j : Fin n, Measurable fun x : Fin n → Pt d q => nTh θ (x i).1 (x j).1 :=
      fun i j => hnm.comp (f := fun x : Fin n → Pt d q => ((x i).1, (x j).1)) (by fun_prop)
    unfold sameSum
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      (hw.comp (by fun_prop)).mul (h1 i j)
  have hwn : Measurable fun p : X d × X d => w (p.1 - p.2) * nTh θ p.1 p.2 :=
    (hw.comp (by fun_prop)).mul hnm
  have hwm : Measurable fun p : X d × X d => w (p.1 - p.2) * mTh θ p.1 p.2 :=
    (hw.comp (by fun_prop)).mul hmm
  have hsame : ∀ {n : ℕ} (D : Comp d q .boson n),
      D.ex (sameSum w θ) = ∫⁻ p, w (p.1 - p.2) * nTh θ p.1 p.2 ∂D.pair := fun D =>
    (D.lintegral_pair hwn).symm
  have hcost : ∑ S, (expect μ (g S) (pairSum w S) + expect μ (g S) (pairSum w Sᶜ))
      = (C'.trace * ∫⁻ p, w (p.1 - p.2) * nTh θ p.1 p.2 ∂C.pair
          + C.trace * ∫⁻ p, w (p.1 - p.2) * nTh θ p.1 p.2 ∂C'.pair)
        + 2 * ∫⁻ x, ∫⁻ y, w (x - y) * mTh θ x y ∂C'.dens ∂C.dens := by
    have e1 : ∀ S, expect μ (g S) (pairSum w S) + expect μ (g S) (pairSum w Sᶜ)
        = expect μ (g S) (fun z => pairSum w S z + pairSum w Sᶜ z) := fun S =>
      (expect_add μ (hgm S) (measurable_pairSum hw S)).symm
    simp_rw [e1]
    rw [sum_expect_partU μ Sum.isLeft hθm hfm
      (F := fun S z => pairSum w S z + pairSum w Sᶜ z)
      (fun S => (measurable_pairSum hw S).add (measurable_pairSum hw Sᶜ))]
    simp_rw [exchange_cost hwe θ]
    have m1 : Measurable fun z : Fin N ⊕ Fin K → Pt d q => sameSum w θ (z ∘ Sum.inl) :=
      (hsm N).comp (by fun_prop)
    have m2 : Measurable fun z : Fin N ⊕ Fin K → Pt d q => sameSum w θ (z ∘ Sum.inr) :=
      (hsm K).comp (by fun_prop)
    rw [expect_add μ hfm (F := fun z => sameSum w θ (z ∘ Sum.inl) + sameSum w θ (z ∘ Sum.inr))
      (m1.add m2), expect_add μ hfm m1, expect_tens_left C C' (hsm N),
      expect_tens_right C C' (hsm K), hsame, hsame, mul_comm C'.trace]
    congr 1
    rw [← expect_tens_cross C C' hwm]
    unfold expect
    simp_rw [mul_assoc]
    rw [lintegral_const_mul']
    simp
  -- conclusion
  rw [Finset.sum_add_distrib, hcost, ← Finset.mul_sum, ← Finset.mul_sum] at key
  have := exchange_conclusion hw hwe h N K hθm (a := 1) key hkin (by rw [one_mul])
  simpa only [one_mul] using this

/-! ### Normalized components -/

/-- The density of a component is absolutely continuous. -/
lemma Comp.dens_ac {d q n : ℕ} {s : Stat} (D : Comp d q s n) : D.dens ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have hm : Measurable (A.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hA
  rw [← lintegral_indicator_one hA, D.lintegral_dens hm]
  unfold Comp.ex expect
  have hae : ∀ᵐ x : X d, x ∉ A := measure_eq_zero_iff_ae_notMem.1 h0
  have h1 : ∀ᵐ z ∂(D.μ.prod (confMeas d q (Fin n))), ∀ i, (z.2 i).1 ∉ A :=
    ae_all_iff.2 fun i => ae_particle D.μ hae i
  rw [← lintegral_zero (μ := D.μ.prod (confMeas d q (Fin n)))]
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with z hz
  simp [oneSum, hz]

/-- The density `ρₙ` of the normalized component `Γ̂ₙ = Γₙ / Tr(Γₙ)`. -/
noncomputable def GC.ndens {d q : ℕ} {s : Stat} (Γ : GC d q s) (n : ℕ) : Measure (X d) :=
  (Γ n).trace⁻¹ • (Γ n).dens

/-- The pair density `ρₙ⁽²⁾` of the normalized component `Γ̂ₙ = Γₙ / Tr(Γₙ)`. -/
noncomputable def GC.npair {d q : ℕ} {s : Stat} (Γ : GC d q s) (n : ℕ) : Measure (X d × X d) :=
  (Γ n).trace⁻¹ • (Γ n).pair

/-- Normalization of the components in the exchange inequality. -/
theorem exchange_normalize {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {Γ : GC d q s} {a₀ : ℝ≥0∞}
    {N K : ℕ}
    (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) {θ : X d → ℝ} {L : ℝ≥0} (hθ : LipschitzWith L θ)
    (key : (Γ K).trace * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ N).pair
        + (Γ N).trace * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ K).pair
      ≤ 2 * (ENNReal.ofReal (ħ ^ 2) * ((Γ K).trace * ∫⁻ x, gradSq θ x ∂(Γ N).dens
          + (Γ N).trace * ∫⁻ x, gradSq θ x ∂(Γ K).dens))
        + a₀ * (2 * ∫⁻ x, ∫⁻ y, w (x - y) * mTh θ x y ∂(Γ K).dens ∂(Γ N).dens)) :
    2⁻¹ * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ.npair N + Γ.npair K)
      ≤ a₀ * ∫⁻ x, ∫⁻ y, w (x - y) * mTh θ x y ∂(Γ.ndens K) ∂(Γ.ndens N)
        + ENNReal.ofReal (ħ ^ 2) * ∫⁻ x, ‖fderiv ℝ θ x‖ₑ ^ 2 ∂(Γ.ndens N + Γ.ndens K) := by
  have hg : ∀ n, ∫⁻ x, gradSq θ x ∂(Γ n).dens = ∫⁻ x, ‖fderiv ℝ θ x‖ₑ ^ 2 ∂(Γ n).dens := fun n =>
    lintegral_congr_ae ((Γ n).dens_ac.ae_le (gradSq_ae_eq hθ))
  rw [hg, hg] at key
  unfold GC.npair GC.ndens
  have hbt : (Γ K).trace⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hK
  simp_rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ hbt]
  have ha : (Γ N).trace⁻¹ * (Γ N).trace = 1 := ENNReal.inv_mul_cancel hN (Γ N).trace_ne_top
  have hb : (Γ K).trace⁻¹ * (Γ K).trace = 1 := ENNReal.inv_mul_cancel hK (Γ K).trace_ne_top
  have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  generalize (Γ N).trace = a at *
  generalize (Γ K).trace = b at *
  generalize ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ N).pair = PN at *
  generalize ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ K).pair = PK at *
  generalize ∫⁻ x, ‖fderiv ℝ θ x‖ₑ ^ 2 ∂(Γ N).dens = GN at *
  generalize ∫⁻ x, ‖fderiv ℝ θ x‖ₑ ^ 2 ∂(Γ K).dens = GK at *
  generalize ∫⁻ x, ∫⁻ y, w (x - y) * mTh θ x y ∂(Γ K).dens ∂(Γ N).dens = J at *
  generalize ENNReal.ofReal (ħ ^ 2) = e at *
  calc 2⁻¹ * (a⁻¹ * PN + b⁻¹ * PK)
      = 2⁻¹ * (a⁻¹ * (b⁻¹ * b) * PN + (a⁻¹ * a) * b⁻¹ * PK) := by rw [ha, hb]; ring
    _ = (2⁻¹ * a⁻¹ * b⁻¹) * (b * PN + a * PK) := by ring
    _ ≤ (2⁻¹ * a⁻¹ * b⁻¹) * (2 * (e * (b * GN + a * GK)) + a₀ * (2 * J)) := by gcongr
    _ = (2⁻¹ * 2) * (a₀ * (a⁻¹ * (b⁻¹ * J)) + e * (a⁻¹ * (b⁻¹ * b) * GN + (a⁻¹ * a) * b⁻¹ * GK)) := by ring
    _ = a₀ * (a⁻¹ * (b⁻¹ * J)) + e * (a⁻¹ * GN + b⁻¹ * GK) := by rw [h2, ha, hb]; ring

/-- **Exchange monotonicity** (`thm:qmonot`) for bosons. Let `Γ` be a minimizer for a pairwise cost
given by an even `w ≥ 0`, and let `N` and `K` be in its support. Then

`½ ∬ w(x-y) m_θ(x,y) (ρ⁽²⁾_N + ρ⁽²⁾_K)(x,y) dx dy
    ≤ ∬ w(x-y) m_θ(x,y) ρ_N(x) ρ_K(y) dx dy + ħ² ∫ |∇θ|² (ρ_N + ρ_K)`

for every Lipschitz function `θ`. All the terms are in `[0, ∞]`. -/
theorem exchange_monotonicity_boson {d q : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .boson} (h : Γ.IsMinimizer ħ w) {N K : ℕ}
    (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) {θ : X d → ℝ} {L : ℝ≥0} (hθ : LipschitzWith L θ) :
    2⁻¹ * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ.npair N + Γ.npair K)
      ≤ ∫⁻ x, ∫⁻ y, w (x - y) * mTh θ x y ∂(Γ.ndens K) ∂(Γ.ndens N)
        + ENNReal.ofReal (ħ ^ 2) * ∫⁻ x, ‖fderiv ℝ θ x‖ₑ ^ 2 ∂(Γ.ndens N + Γ.ndens K) := by
  have key := exchange_monotonicity_aux hw hwe h N K hθ
  have := exchange_normalize hN hK hθ (by rw [one_mul]; exact key)
  rwa [one_mul] at this

/-- **Exchange inequality** with the constant `a`, for all the pairs of components of a state. This
is the common form of the exchange monotonicity used in the applications: `a = 1` for bosons and for
fermions when `w` is of positive type, and `a = 2` for fermions in general. -/
def GC.ExchangeBound {d q : ℕ} {s : Stat} (ħ : ℝ) (w : X d → ℝ≥0∞) (a : ℝ≥0∞) (Γ : GC d q s) :
    Prop :=
  ∀ N ∈ Γ.supp, ∀ K ∈ Γ.supp, ∀ (θ : X d → ℝ) (L : ℝ≥0), LipschitzWith L θ →
    2⁻¹ * ∫⁻ p, w (p.1 - p.2) * mTh θ p.1 p.2 ∂(Γ.npair N + Γ.npair K)
      ≤ a * ∫⁻ x, ∫⁻ y, w (x - y) * mTh θ x y ∂(Γ.ndens K) ∂(Γ.ndens N)
        + ENNReal.ofReal (ħ ^ 2) * ∫⁻ x, ‖fderiv ℝ θ x‖ₑ ^ 2 ∂(Γ.ndens N + Γ.ndens K)

theorem exchangeBound_boson {d q : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .boson} (h : Γ.IsMinimizer ħ w) :
    Γ.ExchangeBound ħ w 1 := fun N hN K hK θ L hθ => by
  rw [one_mul]; exact exchange_monotonicity_boson hw hwe h hN hK hθ

end GCOT
