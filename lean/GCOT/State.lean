import GCOT.Conf

/-!
# Grand-canonical quantum states

An `n`-particle component `Γₙ ≥ 0` (a trace-class operator on the `n`-particle space) is
represented by a *purification*: a square-integrable function `ψ(ω, z)` of an auxiliary parameter
`ω ∈ Ω` and of the configuration `z` of the `n` particles, (anti)symmetric in `z`, such that

  `Γₙ(z, z') = ∫_Ω ψ(ω, z) conj(ψ(ω, z')) dμ(ω)`.

Every non-negative trace-class operator is of this form (take `Ω = ℕ` and the spectral
decomposition `Γₙ = ∑ⱼ μⱼ |Ψⱼ⟩⟨Ψⱼ|`, `ψ(j, ·) = √μⱼ Ψⱼ`), and every such function defines one. The
trace, the density, the interaction energy and the kinetic energy `Tr(-Δ Γₙ)` only depend on `Γₙ`.
Arbitrary auxiliary spaces make partial traces and mixtures trivial operations.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- Statistics of the particles. -/
inductive Stat
  | boson
  | fermion
  deriving DecidableEq

/-- The character of the permutation group corresponding to the statistics. -/
def Stat.sgn (s : Stat) {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι) : ℂ :=
  match s with
  | .boson => 1
  | .fermion => ((Equiv.Perm.sign π : ℤ) : ℂ)

lemma Stat.enorm_sgn (s : Stat) {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι) :
    ‖s.sgn π‖ₑ = 1 := by
  cases s
  · simp [Stat.sgn]
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [Stat.sgn, h]

/-- An `n`-particle component of a grand-canonical state (see the header of this file). -/
structure Comp (d q : ℕ) (s : Stat) (n : ℕ) where
  /-- the auxiliary space -/
  Ω : Type
  /-- its measurable structure -/
  mΩ : MeasurableSpace Ω
  /-- its measure -/
  μ : Measure Ω
  sf : SFinite μ
  /-- the purified wave function -/
  ψ : Ω × (Fin n → Pt d q) → ℂ
  meas : Measurable ψ
  symm : ∀ (π : Equiv.Perm (Fin n)) ω z, ψ (ω, z ∘ π) = s.sgn π * ψ (ω, z)
  fin : mass μ ψ ≠ ∞

attribute [instance] Comp.mΩ Comp.sf

namespace Comp

variable {d q : ℕ} {s : Stat} {n : ℕ}

/-- The trace `Tr(Γₙ)`. -/
noncomputable def trace (C : Comp d q s n) : ℝ≥0∞ := mass C.μ C.ψ

/-- The kinetic energy `Tr(-Δ Γₙ)`. -/
noncomputable def kinetic (C : Comp d q s n) : ℝ≥0∞ := kin C.μ C.ψ

/-- Expectation of a non-negative observable depending on the positions and spins. -/
noncomputable def ex (C : Comp d q s n) (F : (Fin n → Pt d q) → ℝ≥0∞) : ℝ≥0∞ := expect C.μ C.ψ F

/-- The law of the configuration: the diagonal of the kernel of `Γₙ`, as a measure. -/
noncomputable def law (C : Comp d q s n) : Measure (Fin n → Pt d q) :=
  ((C.μ.prod (confMeas d q (Fin n))).withDensity fun z => ‖C.ψ z‖ₑ ^ 2).map Prod.snd

/-- The density `ρ_{Γₙ}`, as a measure on `ℝ^d`. -/
noncomputable def dens (C : Comp d q s n) : Measure (X d) :=
  ∑ i, C.law.map fun z => (z i).1

/-- The pair density `ρ⁽²⁾`, as a measure on `ℝ^d × ℝ^d`, of total mass `n (n-1) Tr(Γₙ)`. -/
noncomputable def pair (C : Comp d q s n) : Measure (X d × X d) :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, C.law.map fun z => ((z i).1, (z j).1)

/-- The interaction energy `Tr(cₙ Γₙ)` with `cₙ = ∑_{j<k} w(xⱼ - xₖ)`. -/
noncomputable def cost (w : X d → ℝ≥0∞) (C : Comp d q s n) : ℝ≥0∞ :=
  C.ex fun z => ∑ j, ∑ k ∈ Finset.Ioi j, w ((z j).1 - (z k).1)

lemma measurable_sq (C : Comp d q s n) : Measurable fun z => ‖C.ψ z‖ₑ ^ 2 :=
  C.meas.eNorm.pow_const 2

lemma lintegral_law (C : Comp d q s n) {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂C.law = C.ex F := by
  unfold law ex expect
  have hF2 : Measurable fun z : C.Ω × (Fin n → Pt d q) => F z.2 := hF.comp measurable_snd
  rw [lintegral_map hF measurable_snd, lintegral_withDensity_eq_lintegral_mul _ C.measurable_sq hF2]
  refine lintegral_congr fun z => ?_
  simp [mul_comm]

lemma trace_eq_ex (C : Comp d q s n) : C.trace = C.ex 1 := mass_eq_expect _ _

lemma trace_eq_law (C : Comp d q s n) : C.trace = C.law Set.univ := by
  rw [trace_eq_ex, ← C.lintegral_law measurable_one]; simp

lemma lintegral_dens (C : Comp d q s n) {φ : X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂C.dens = C.ex (oneSum φ Finset.univ) := by
  unfold dens
  rw [lintegral_finsetSum_measure, ← C.lintegral_law (measurable_oneSum hφ _)]
  unfold oneSum
  rw [lintegral_finsetSum _ fun i _ => by fun_prop]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_map hφ (by fun_prop)]

lemma lintegral_pair (C : Comp d q s n) {φ : X d × X d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p, φ p ∂C.pair
      = C.ex (fun z => ∑ i, ∑ j ∈ Finset.univ.erase i, φ ((z i).1, (z j).1)) := by
  unfold pair
  rw [lintegral_finsetSum_measure, ← C.lintegral_law (by fun_prop)]
  rw [lintegral_finsetSum _ fun i _ => by fun_prop]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum_measure, lintegral_finsetSum _ fun i _ => by fun_prop]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_map hφ (by fun_prop)]

lemma dens_univ (C : Comp d q s n) : C.dens Set.univ = n * C.trace := by
  have h := C.lintegral_dens (φ := 1) measurable_one
  simp only [Pi.one_apply, lintegral_one] at h
  rw [h, trace_eq_ex, ← C.lintegral_law (measurable_oneSum measurable_one _),
    ← C.lintegral_law measurable_one]
  simp [oneSum]

lemma pair_univ (C : Comp d q s n) : C.pair Set.univ = n * (n - 1 : ℕ) * C.trace := by
  have h := C.lintegral_pair (φ := 1) measurable_one
  simp only [Pi.one_apply, lintegral_one] at h
  rw [h, trace_eq_ex, ← C.lintegral_law (by fun_prop), ← C.lintegral_law measurable_one]
  simp [Finset.card_erase_of_mem, mul_assoc]

/-- For an even `w`, the interaction energy is half of the integral of `w(x-y)` against the pair
density. -/
lemma two_mul_sum_Ioi {w : X d → ℝ≥0∞} (hw : ∀ x, w (-x) = w x) (z : Fin n → Pt d q) :
    2 * ∑ j, ∑ k ∈ Finset.Ioi j, w ((z j).1 - (z k).1) = pairSum w Finset.univ z := by
  have h1 : pairSum w Finset.univ z = (∑ j, ∑ k ∈ Finset.Ioi j, w ((z j).1 - (z k).1))
      + ∑ j, ∑ k ∈ Finset.Iio j, w ((z j).1 - (z k).1) := by
    unfold pairSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Ioi, Finset.mem_Iio]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim (fun h => h.ne') fun h => h.ne⟩
    · rw [Finset.disjoint_left]
      intro k h1 h2
      exact absurd (Finset.mem_Ioi.1 h1) (not_lt.2 (Finset.mem_Iio.1 h2).le)
  have h2 : ∑ j, ∑ k ∈ Finset.Iio j, w ((z j).1 - (z k).1)
      = ∑ j, ∑ k ∈ Finset.Ioi j, w ((z j).1 - (z k).1) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun k => Finset.Ioi k) (by simp)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← hw, neg_sub]
  rw [h1, h2, two_mul]

lemma two_mul_cost {w : X d → ℝ≥0∞} (hwm : Measurable w) (hw : ∀ x, w (-x) = w x)
    (C : Comp d q s n) : 2 * C.cost w = C.ex (pairSum w Finset.univ) := by
  unfold cost
  rw [← C.lintegral_law (by fun_prop), ← C.lintegral_law (measurable_pairSum hwm _),
    ← lintegral_const_mul _ (by fun_prop)]
  simp_rw [two_mul_sum_Ioi hw]

lemma two_mul_cost_eq_pair {w : X d → ℝ≥0∞} (hwm : Measurable w) (hw : ∀ x, w (-x) = w x)
    (C : Comp d q s n) : 2 * C.cost w = ∫⁻ p, w (p.1 - p.2) ∂C.pair := by
  rw [two_mul_cost hwm hw, C.lintegral_pair (by fun_prop)]; rfl

/-! ### Operations on components -/

/-- The zero component. -/
noncomputable def zero (d q : ℕ) (s : Stat) (n : ℕ) : Comp d q s n where
  Ω := Unit
  mΩ := inferInstance
  μ := Measure.dirac ()
  sf := inferInstance
  ψ := fun _ => 0
  meas := measurable_const
  symm := by simp
  fin := by simp [mass]

@[simp] lemma ex_zero (F : (Fin n → Pt d q) → ℝ≥0∞) : (zero d q s n).ex F = 0 := by
  have h : ∀ z : Unit × (Fin n → Pt d q), F z.2 * ‖(0 : ℂ)‖ₑ ^ 2 = 0 := by simp
  simp only [ex, zero, expect]
  exact (lintegral_congr h).trans lintegral_zero

@[simp] lemma kinetic_zero : (zero d q s n).kinetic = 0 := by
  simp only [kinetic, zero, kin, kinOne]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun c _ => Flow.energy_zero _

/-- Multiplication of a component by a non-negative number. -/
noncomputable def smul (c : ℝ≥0) (C : Comp d q s n) : Comp d q s n where
  Ω := C.Ω
  mΩ := C.mΩ
  μ := C.μ
  sf := C.sf
  ψ := fun z => (Real.sqrt c : ℂ) * C.ψ z
  meas := C.meas.const_mul _
  symm := by intro π ω z; rw [C.symm]; ring
  fin := by
    have h := C.fin
    unfold mass at h ⊢
    simp_rw [eNorm_mul, mul_pow]
    rw [lintegral_const_mul _ C.measurable_sq]
    exact ENNReal.mul_ne_top (by simp) h

lemma enorm_sqrt_sq (c : ℝ≥0) : ‖((Real.sqrt c : ℝ) : ℂ)‖ₑ ^ 2 = c := by
  rw [Flow.enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h : (Real.sqrt (c : ℝ)) ^ 2 = c := Real.sq_sqrt c.2
  rw [h, ENNReal.ofReal_coe_nnreal]

lemma ex_smul (c : ℝ≥0) (C : Comp d q s n) (F : (Fin n → Pt d q) → ℝ≥0∞) :
    (C.smul c).ex F = c * C.ex F := by
  unfold ex expect smul
  have h : ∀ z, F z.2 * ‖(Real.sqrt c : ℂ) * C.ψ z‖ₑ ^ 2 = c * (F z.2 * ‖C.ψ z‖ₑ ^ 2) := by
    intro z; rw [eNorm_mul, mul_pow, enorm_sqrt_sq]; ring
  simp_rw [h]
  rw [lintegral_const_mul' _ _ (by simp)]

lemma kinetic_smul (c : ℝ≥0) (C : Comp d q s n) : (C.smul c).kinetic = c * C.kinetic := by
  unfold kinetic kin kinOne smul
  simp_rw [Flow.energy_const_mul, enorm_sqrt_sq, Finset.mul_sum]

/-- Integration over a direct sum of two auxiliary spaces. -/
lemma lintegral_sum_prod {Ω Ω' Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Y] (μ : Measure Ω) (μ' : Measure Ω') (ν : Measure Y) [SFinite μ] [SFinite μ']
    [SFinite ν] {F : (Ω ⊕ Ω') × Y → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂((μ.map Sum.inl + μ'.map Sum.inr).prod ν)
      = ∫⁻ z, F (Sum.inl z.1, z.2) ∂(μ.prod ν) + ∫⁻ z, F (Sum.inr z.1, z.2) ∂(μ'.prod ν) := by
  have h1 : (μ.map (Sum.inl : Ω → Ω ⊕ Ω')).prod ν = (μ.prod ν).map (Prod.map Sum.inl id) := by
    have := Measure.map_prod_map μ ν (measurable_inl (α := Ω) (β := Ω')) measurable_id
    rwa [Measure.map_id] at this
  have h2 : (μ'.map (Sum.inr : Ω' → Ω ⊕ Ω')).prod ν = (μ'.prod ν).map (Prod.map Sum.inr id) := by
    have := Measure.map_prod_map μ' ν (measurable_inr (α := Ω) (β := Ω')) measurable_id
    rwa [Measure.map_id] at this
  rw [Measure.add_prod, lintegral_add_measure, h1, h2,
    lintegral_map hF (measurable_inl.prodMap measurable_id),
    lintegral_map hF (measurable_inr.prodMap measurable_id)]
  rfl

lemma measurable_sumElim_prod {Ω Ω' Y E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Y] [MeasurableSpace E] {f : Ω × Y → E} {f' : Ω' × Y → E} (hf : Measurable f)
    (hf' : Measurable f') : Measurable fun z : (Ω ⊕ Ω') × Y =>
      Sum.elim (fun ω => f (ω, z.2)) (fun ω => f' (ω, z.2)) z.1 := by
  have h := (measurable_fun_sum (f := Sum.elim f f') hf hf').comp
    (MeasurableEquiv.sumProdDistrib Ω Ω' Y).measurable
  convert h using 1
  ext1 ⟨ω, y⟩
  rcases ω with ω | ω <;> rfl

/-- The direct sum of two components: the operator `Γₙ + Γₙ'`. -/
noncomputable def add (C C' : Comp d q s n) : Comp d q s n where
  Ω := C.Ω ⊕ C'.Ω
  mΩ := inferInstance
  μ := C.μ.map Sum.inl + C'.μ.map Sum.inr
  sf := inferInstance
  ψ := fun z => Sum.elim (fun ω => C.ψ (ω, z.2)) (fun ω => C'.ψ (ω, z.2)) z.1
  meas := measurable_sumElim_prod C.meas C'.meas
  symm := by rintro π (ω | ω) z <;> simp [C.symm, C'.symm]
  fin := by
    unfold mass
    rw [lintegral_sum_prod _ _ _ ((measurable_sumElim_prod C.meas C'.meas).eNorm.pow_const 2)]
    exact ENNReal.add_ne_top.2 ⟨C.fin, C'.fin⟩

lemma ex_add (C C' : Comp d q s n) {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F) :
    (C.add C').ex F = C.ex F + C'.ex F := by
  have hm : Measurable (C.add C').ψ := (C.add C').meas
  exact lintegral_sum_prod C.μ C'.μ (confMeas d q (Fin n))
    (F := fun z => F z.2 * ‖(C.add C').ψ z‖ₑ ^ 2)
    ((hF.comp measurable_snd).fun_mul (hm.eNorm.pow_const 2))

lemma kinetic_add_le (C C' : Comp d q s n) :
    (C.add C').kinetic ≤ C.kinetic + C'.kinetic := by
  unfold kinetic kin kinOne
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  refine iSup_le fun k => ?_
  refine le_trans (le_of_eq ?_) (add_le_add (Flow.quot_le_energy _ C.ψ k)
    (Flow.quot_le_energy _ C'.ψ k))
  unfold Flow.quot Flow.incr
  rw [← mul_add]
  congr 1
  have hm : Measurable (C.add C').ψ := (C.add C').meas
  have h := lintegral_sum_prod C.μ C'.μ (confMeas d q (Fin n))
    (F := fun z => ‖(C.add C').ψ (((partFlow d q (Fin n) i (coord c)).prodRight
      (C.add C').μ).act (step k) z) - (C.add C').ψ z‖ₑ ^ 2)
    (((hm.comp (((partFlow d q (Fin n) i (coord c)).prodRight (C.add C').μ).mp _).measurable).sub
      hm).eNorm.pow_const 2)
  exact h

/-! Consequences for the trace, the density and the cost. -/

lemma trace_smul (c : ℝ≥0) (C : Comp d q s n) : (C.smul c).trace = c * C.trace := by
  simp only [trace_eq_ex, ex_smul]

lemma trace_add (C C' : Comp d q s n) : (C.add C').trace = C.trace + C'.trace := by
  simp only [trace_eq_ex, ex_add _ _ measurable_one]

@[simp] lemma trace_zero : (zero d q s n).trace = 0 := by simp [trace_eq_ex]

lemma measurable_cost {w : X d → ℝ≥0∞} (hw : Measurable w) :
    Measurable fun z : Fin n → Pt d q => ∑ j, ∑ k ∈ Finset.Ioi j, w ((z j).1 - (z k).1) := by
  fun_prop

lemma cost_smul (w : X d → ℝ≥0∞) (c : ℝ≥0) (C : Comp d q s n) :
    (C.smul c).cost w = c * C.cost w := ex_smul _ _ _

lemma cost_add {w : X d → ℝ≥0∞} (hw : Measurable w) (C C' : Comp d q s n) :
    (C.add C').cost w = C.cost w + C'.cost w := ex_add _ _ (measurable_cost hw)

@[simp] lemma cost_zero (w : X d → ℝ≥0∞) : (zero d q s n).cost w = 0 := ex_zero _

/-- Two measures on `ℝ^d` are equal if they have the same integrals. -/
lemma measure_ext_lintegral {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y}
    (h : ∀ φ : Y → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂μ = ∫⁻ x, φ x ∂ν) : μ = ν := by
  ext A hA
  have := h (A.indicator 1) (measurable_one.indicator hA)
  simpa [lintegral_indicator hA] using this

lemma dens_smul (c : ℝ≥0) (C : Comp d q s n) : (C.smul c).dens = c • C.dens := by
  refine measure_ext_lintegral fun φ hφ => ?_
  rw [lintegral_dens _ hφ, ex_smul, lintegral_smul_measure, lintegral_dens _ hφ]; rfl

lemma dens_add (C C' : Comp d q s n) : (C.add C').dens = C.dens + C'.dens := by
  refine measure_ext_lintegral fun φ hφ => ?_
  rw [lintegral_dens _ hφ, ex_add _ _ (measurable_oneSum hφ _), lintegral_add_measure,
    lintegral_dens _ hφ, lintegral_dens _ hφ]

@[simp] lemma dens_zero : (zero d q s n).dens = 0 := by
  refine measure_ext_lintegral fun φ hφ => ?_
  rw [lintegral_dens _ hφ]; simp

lemma trace_ne_top (C : Comp d q s n) : C.trace ≠ ∞ := C.fin

end Comp

/-! ### Grand-canonical states -/

/-- A sequence of `n`-particle components `(Γₙ)_{n ≥ 0}`. It is a *state* if `tot = 1`. -/
def GC (d q : ℕ) (s : Stat) := (n : ℕ) → Comp d q s n

namespace GC

variable {d q : ℕ} {s : Stat}

/-- The probability `Tr(Γₙ)` to have `n` particles. -/
noncomputable def prob (Γ : GC d q s) (n : ℕ) : ℝ≥0∞ := (Γ n).trace

/-- The total mass `∑ₙ Tr(Γₙ)`. -/
noncomputable def tot (Γ : GC d q s) : ℝ≥0∞ := ∑' n, (Γ n).trace

/-- The density `ρ_Γ = ∑ₙ ρ_{Γₙ}`. -/
noncomputable def dens (Γ : GC d q s) : Measure (X d) := Measure.sum fun n => (Γ n).dens

/-- The kinetic energy `𝒯(Γ)`. -/
noncomputable def kinetic (Γ : GC d q s) : ℝ≥0∞ := ∑' n, (Γ n).kinetic

/-- The interaction energy `Γ(𝐜)` for the pairwise cost associated with `w`. -/
noncomputable def cost (w : X d → ℝ≥0∞) (Γ : GC d q s) : ℝ≥0∞ := ∑' n, (Γ n).cost w

/-- The energy `ħ² 𝒯(Γ) + Γ(𝐜)`. -/
noncomputable def energy (ħ : ℝ) (w : X d → ℝ≥0∞) (Γ : GC d q s) : ℝ≥0∞ :=
  ENNReal.ofReal (ħ ^ 2) * Γ.kinetic + Γ.cost w

/-- The support in `n` of a state. -/
def supp (Γ : GC d q s) : Set ℕ := {n | (Γ n).trace ≠ 0}

/-- The energy of one component. -/
noncomputable def _root_.GCOT.Comp.energy (ħ : ℝ) (w : X d → ℝ≥0∞) {n : ℕ}
    (C : Comp d q s n) : ℝ≥0∞ := ENNReal.ofReal (ħ ^ 2) * C.kinetic + C.cost w

lemma energy_eq_tsum (ħ : ℝ) (w : X d → ℝ≥0∞) (Γ : GC d q s) :
    Γ.energy ħ w = ∑' n, (Γ n).energy ħ w := by
  unfold energy kinetic cost Comp.energy
  rw [tsum_add, ENNReal.tsum_mul_left]

/-- Componentwise multiplication by non-negative numbers. -/
noncomputable def smul (c : ℕ → ℝ≥0) (Γ : GC d q s) : GC d q s := fun n => (Γ n).smul (c n)

/-- Sum of two families of components. -/
noncomputable def add (Γ Γ' : GC d q s) : GC d q s := fun n => (Γ n).add (Γ' n)

/-- The zero family. -/
noncomputable def zero (d q : ℕ) (s : Stat) : GC d q s := fun n => Comp.zero d q s n

/-- The family having only one component. -/
noncomputable def single (n : ℕ) (C : Comp d q s n) : GC d q s := fun m =>
  if h : n = m then h ▸ C else Comp.zero d q s m

lemma single_same (n : ℕ) (C : Comp d q s n) : single n C n = C := by simp [single]

lemma single_ne {n m : ℕ} (h : m ≠ n) (C : Comp d q s n) : single n C m = Comp.zero d q s m := by
  simp [single, h.symm]

lemma tot_add (Γ Γ' : GC d q s) : (Γ.add Γ').tot = Γ.tot + Γ'.tot := by
  unfold tot add; simp_rw [Comp.trace_add]; exact tsum_add

lemma cost_add {w : X d → ℝ≥0∞} (hw : Measurable w) (Γ Γ' : GC d q s) :
    (Γ.add Γ').cost w = Γ.cost w + Γ'.cost w := by
  unfold cost add; simp_rw [Comp.cost_add hw]; exact tsum_add

lemma kinetic_add_le (Γ Γ' : GC d q s) : (Γ.add Γ').kinetic ≤ Γ.kinetic + Γ'.kinetic := by
  unfold kinetic add
  rw [← tsum_add]
  exact tsum_le_tsum fun n => Comp.kinetic_add_le _ _

lemma energy_add_le (ħ : ℝ) {w : X d → ℝ≥0∞} (hw : Measurable w) (Γ Γ' : GC d q s) :
    (Γ.add Γ').energy ħ w ≤ Γ.energy ħ w + Γ'.energy ħ w := by
  unfold energy
  rw [cost_add hw]
  calc _ ≤ ENNReal.ofReal (ħ ^ 2) * (Γ.kinetic + Γ'.kinetic) + (Γ.cost w + Γ'.cost w) := by
        gcongr; exact kinetic_add_le _ _
    _ = _ := by ring

lemma dens_add (Γ Γ' : GC d q s) : (Γ.add Γ').dens = Γ.dens + Γ'.dens := by
  unfold dens add; simp_rw [Comp.dens_add]; exact (Measure.sum_add_sum _ _).symm

lemma lintegral_dens (Γ : GC d q s) (φ : X d → ℝ≥0∞) :
    ∫⁻ x, φ x ∂Γ.dens = ∑' n, ∫⁻ x, φ x ∂(Γ n).dens := lintegral_sum_measure _ _

lemma dens_univ (Γ : GC d q s) : Γ.dens Set.univ = ∑' n : ℕ, (n : ℝ≥0∞) * (Γ n).trace := by
  unfold dens
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Comp.dens_univ]

@[simp] lemma tot_zero : (zero d q s).tot = 0 := by simp [tot, zero]
@[simp] lemma dens_zero : (zero d q s).dens = 0 := by simp [dens, zero]
@[simp] lemma energy_zero (ħ : ℝ) (w : X d → ℝ≥0∞) : (zero d q s).energy ħ w = 0 := by
  simp [energy, kinetic, cost, zero]

lemma tot_single (n : ℕ) (C : Comp d q s n) : (single n C).tot = C.trace := by
  unfold tot
  rw [tsum_eq_single n fun m hm => by simp [single_ne hm], single_same]

lemma energy_single (ħ : ℝ) (w : X d → ℝ≥0∞) (n : ℕ) (C : Comp d q s n) :
    (single n C).energy ħ w = C.energy ħ w := by
  rw [energy_eq_tsum, tsum_eq_single n fun m hm => by simp [single_ne hm, Comp.energy],
    single_same]

lemma dens_single (n : ℕ) (C : Comp d q s n) : (single n C).dens = C.dens := by
  refine Comp.measure_ext_lintegral fun φ _ => ?_
  rw [lintegral_dens, tsum_eq_single n fun m hm => by simp [single_ne hm], single_same]

/-- Finite sums of components with possibly different numbers of particles. -/
lemma exists_finite_sum (ħ : ℝ) {w : X d → ℝ≥0∞} (hw : Measurable w) {A : Type*} [DecidableEq A]
    (T : Finset A) (n : A → ℕ) (C : (a : A) → Comp d q s (n a)) :
    ∃ R : GC d q s, R.tot = ∑ a ∈ T, (C a).trace ∧ R.dens = ∑ a ∈ T, (C a).dens ∧
      R.energy ħ w ≤ ∑ a ∈ T, (C a).energy ħ w := by
  induction T using Finset.induction_on with
  | empty => exact ⟨zero d q s, by simp, by simp, by simp⟩
  | insert a T ha ih =>
    obtain ⟨R, h1, h2, h3⟩ := ih
    refine ⟨(single (n a) (C a)).add R, ?_, ?_, ?_⟩
    · rw [tot_add, tot_single, h1, Finset.sum_insert ha]
    · rw [dens_add, dens_single, h2, Finset.sum_insert ha]
    · refine (energy_add_le ħ hw _ _).trans ?_
      rw [energy_single, Finset.sum_insert ha]
      gcongr

/-! ### Minimizers -/

/-- `Γ` is a minimizer for `F^ħ(ρ)` with `ρ = ρ_Γ ∈ L¹` and `F^ħ(ρ) < ∞`. -/
structure IsMinimizer (ħ : ℝ) (w : X d → ℝ≥0∞) (Γ : GC d q s) : Prop where
  tot_eq : Γ.tot = 1
  dens_fin : Γ.dens Set.univ ≠ ∞
  energy_fin : Γ.energy ħ w ≠ ∞
  min : ∀ Γ' : GC d q s, Γ'.tot = 1 → Γ'.dens = Γ.dens → Γ.energy ħ w ≤ Γ'.energy ħ w

/-- The universal functional `F^ħ(ρ)`. -/
noncomputable def universalF (d q : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞)
    (ρ : Measure (X d)) : ℝ≥0∞ :=
  ⨅ (Γ : GC d q s) (_ : Γ.tot = 1) (_ : Γ.dens = ρ), Γ.energy ħ w

lemma IsMinimizer.energy_eq {ħ : ℝ} {w : X d → ℝ≥0∞} {Γ : GC d q s} (h : Γ.IsMinimizer ħ w) :
    Γ.energy ħ w = universalF d q s ħ w Γ.dens :=
  le_antisymm (le_iInf fun Γ' => le_iInf fun h1 => le_iInf fun h2 => h.min Γ' h1 h2)
    (iInf_le_of_le Γ (iInf_le_of_le h.tot_eq (iInf_le_of_le rfl le_rfl)))

/-- **Joint optimality of the components** (the mechanism of Prop. 2.6). If a part
`(1-cₙ) Γₙ` of a minimizer is replaced by a family `R` of the same total mass and density, then the
energy does not decrease. -/
theorem IsMinimizer.replace {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ : GC d q s}
    (h : Γ.IsMinimizer ħ w) {c e : ℕ → ℝ≥0} (hce : ∀ n, c n + e n = 1) {R : GC d q s}
    (h1 : R.tot = (Γ.smul e).tot) (h2 : R.dens = (Γ.smul e).dens) :
    (Γ.smul e).energy ħ w ≤ R.energy ħ w := by
  have hce' : ∀ n, (c n : ℝ≥0∞) + e n = 1 := fun n => by exact_mod_cast hce n
  have e1 : (Γ.smul c).tot + (Γ.smul e).tot = Γ.tot := by
    unfold tot smul
    rw [← tsum_add]
    simp_rw [Comp.trace_smul, ← add_mul, hce', one_mul]
  have e2 : (Γ.smul c).dens + (Γ.smul e).dens = Γ.dens := by
    unfold dens smul
    rw [Measure.sum_add_sum]
    simp_rw [Comp.dens_smul, ← add_smul, hce, one_smul]
  have e3 : (Γ.smul c).energy ħ w + (Γ.smul e).energy ħ w = Γ.energy ħ w := by
    simp_rw [energy_eq_tsum, smul]
    rw [← tsum_add]
    refine tsum_congr fun n => ?_
    unfold Comp.energy
    rw [Comp.kinetic_smul, Comp.kinetic_smul, Comp.cost_smul, Comp.cost_smul]
    calc _ = ((c n : ℝ≥0∞) + e n) * (ENNReal.ofReal (ħ ^ 2) * (Γ n).kinetic + (Γ n).cost w) := by
          ring
      _ = _ := by rw [hce', one_mul]
  have h3 := h.min ((Γ.smul c).add R) (by rw [tot_add, h1, e1, h.tot_eq])
    (by rw [dens_add, h2, e2])
  have h4 := h3.trans (energy_add_le ħ hw _ _)
  rw [← e3] at h4
  refine (ENNReal.add_le_add_iff_left ?_).1 h4
  intro htop
  apply h.energy_fin
  rw [← e3, htop, top_add]

lemma IsMinimizer.trace_le_one {ħ : ℝ} {w : X d → ℝ≥0∞} {Γ : GC d q s} (h : Γ.IsMinimizer ħ w)
    (n : ℕ) : (Γ n).trace ≤ 1 := h.tot_eq ▸ le_tsum (fun n => (Γ n).trace) n

lemma IsMinimizer.comp_energy_ne_top {ħ : ℝ} {w : X d → ℝ≥0∞} {Γ : GC d q s}
    (h : Γ.IsMinimizer ħ w) (n : ℕ) : (Γ n).energy ħ w ≠ ∞ := by
  have := h.energy_fin
  rw [energy_eq_tsum] at this
  exact ne_top_of_le_ne_top this (le_tsum (fun n => (Γ n).energy ħ w) n)

end GC
end GCOT
