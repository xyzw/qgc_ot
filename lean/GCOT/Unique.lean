import GCOT.Purity

/-!
# Positivity, uniqueness and purity for bosons (`thm:str_unique`)

Let `ρ` be a continuous density with `√ρ ∈ H¹`, `D_w(ρ, ρ) < ∞`, such that `U = {ρ > 0}` is connected.

* `GC.IsMinimizer.zero_or_pos`: for given spins, `P_n` vanishes almost everywhere or is positive almost everywhere on `Uⁿ`;
* `GC.IsMinimizer.positive`: part (i), for particles without spin;
* `str_unique`: part (ii): there is one function `Ψ_n` such that `Γ_n = λ_n |Ψ_n⟩⟨Ψ_n|` for all the minimizers;
* `str_unique_weights`: part (iii).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {f : X d → ℝ} {ρ : Measure (X d)} {n : ℕ}

/-- The configurations in `Uⁿ`. -/
def powO (U : Set (X d)) (n : ℕ) : Set (Fin n → X d) := Set.univ.pi fun _ => U

lemma mem_powO {U : Set (X d)} {x : Fin n → X d} : x ∈ powO U n ↔ ∀ j, x j ∈ U := by simp [powO]

lemma isOpen_powO {U : Set (X d)} (h : IsOpen U) : IsOpen (powO U n) := isOpen_set_pi finite_univ fun _ _ => h

lemma isPreconnected_powO {U : Set (X d)} (h : IsPreconnected U) : IsPreconnected (powO U n) :=
  isPreconnected_univ_pi fun _ => h

/-- The coherent state is locally bounded below. -/
lemma GC.IsCoherent.local_pos {G : GC d q .boson} (hG : G.IsCoherent f ρ) (hc : Continuous f)
    (σ : Fin n → Fin q) : ∀ x ∈ powO {x | 0 < f x} n, ∃ r > 0, ∃ δ > 0, ∀ᵐ y : Fin n → X d,
      y ∈ Metric.ball x r → δ < (G n).amp (withSpin σ y) := by
  intro x hx
  set α := √(pois (ρ univ).toNNReal n) * √(((ρ univ).toNNReal * q)⁻¹ : ℝ≥0) ^ n with hα
  have hprod : Continuous fun y : Fin n → X d => ∏ j, f (y j) :=
    continuous_finsetProd _ fun j _ => hc.comp (continuous_apply j)
  have hcont : Continuous fun y : Fin n → X d => α * ∏ j, f (y j) := hprod.const_mul α
  have h0 : 0 < α * ∏ j, f (x j) := mul_pos (hG.pos n) (Finset.prod_pos fun j _ => mem_powO.1 hx j)
  have h1 : ∀ᶠ y in 𝓝 x, (α * ∏ j, f (x j)) / 2 < α * ∏ j, f (y j) :=
    hcont.continuousAt.eventually (lt_mem_nhds (half_lt_self h0))
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨r, hr, _, half_pos h0, Eventually.of_forall fun y hy => ?_⟩
  rw [hG.amp]
  exact h2 y hy

lemma tsum_eq_of_le {ι : Type*} {a b : ι → ℝ≥0∞} (h : ∀ i, a i ≤ b i) (hb : ∑' i, b i ≠ ∞)
    (he : ∑' i, b i ≤ ∑' i, a i) (i : ι) : a i = b i := by
  have h1 : ∑' i, (b i - a i) + ∑' i, a i = ∑' i, b i := by
    rw [← tsum_add]
    exact tsum_congr fun i => tsub_add_cancel_of_le (h i)
  have ha : ∑' i, a i ≠ ∞ := ne_top_of_le_ne_top hb (tsum_le_tsum h)
  have h2 : ∑' i, (b i - a i) ≤ 0 := by
    refine (ENNReal.add_le_add_iff_right ha).1 ?_
    rw [h1, zero_add]; exact he
  have h3 := (tsum_eq_zero_iff.1 (le_antisymm h2 zero_le)) i
  exact le_antisymm (h i) (tsub_eq_zero_iff_le.1 h3)

lemma GC.IsMinimizer.kinetic_ne_top {s : Stat} {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} {Γ : GC d q s}
    (h : Γ.IsMinimizer ħ w) : Γ.kinetic ≠ ∞ := by
  intro h3
  apply h.energy_fin
  unfold GC.energy
  rw [h3, ENNReal.mul_top (by simpa using hħ), top_add]

/-- For a bosonic minimizer there is equality in the Hoffmann-Ostenhof inequality. -/
lemma GC.IsMinimizer.kinetic_amp {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ : GC d q .boson}
    (h : Γ.IsMinimizer ħ w) (n : ℕ) : (Γ n).amp_wave.comp.kinetic = (Γ n).kinetic := by
  have hk := h.kinetic_ne_top hħ
  have h1 := h.min Γ.ampS (by rw [Γ.ampS_tot, h.tot_eq]) Γ.ampS_dens
  have hc : Γ.cost w ≠ ∞ := fun h3 => h.energy_fin (by unfold GC.energy; rw [h3, add_top])
  have h2 : Γ.kinetic ≤ Γ.ampS.kinetic := by
    unfold GC.energy at h1
    rw [Γ.ampS_cost hw] at h1
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hħ) ENNReal.ofReal_ne_top).1
      ((ENNReal.add_le_add_iff_right hc).1 h1)
  exact tsum_eq_of_le (fun m => (Γ m).amp_kinetic_le) hk h2 n

/-- The assumptions of the theorem: `ρ = f²` with `f ≥ 0` continuous and in `H¹(ℝ^d)`, `ρ ≠ 0`, `D_w(ρ, ρ) < ∞` and
`{ρ > 0}` is connected. -/
structure StrH (f : X d → ℝ) (ρ : Measure (X d)) (w : X d → ℝ≥0∞) : Prop where
  sqrt : SqrtDens f ρ
  cont : Continuous f
  ne : ρ univ ≠ 0
  fin : dirD w ρ ρ ≠ ∞
  conn : IsPreconnected {x | 0 < f x}

section thm

variable [NeZero q] {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
include hħ hw hwe

/-- The Fisher information of the coherent state relative to a minimizer is finite. -/
lemma GC.IsMinimizer.fisher_coherent (hH : StrH f ρ w) {G : GC d q .boson} (hG : G.IsCoherent f ρ) {Γ : GC d q .boson}
    (h : Γ.IsMinimizer ħ w) (hd : Γ.dens = ρ) (n : ℕ) (i : Fin n) (c : Fin d) :
    ∫⁻ z, ENNReal.ofReal (((Γ n).amp z * pd i c (G n).amp z - (G n).amp z * pd i c (Γ n).amp z) ^ 2
      / (Γ n).amp z ^ 2) ∂(confMeas d q (Fin n)) ≠ ∞ := by
  have h1 := h.str_Poisson hħ hw hwe hH.sqrt hd hG
  have h2 : G.fisher Γ ≠ ∞ := by
    intro h3
    rw [h3, add_top, ENNReal.mul_top (by simpa using hħ), top_add, ENNReal.mul_top two_ne_zero] at h1
    exact hH.fin (top_le_iff.1 h1)
  intro h3
  refine h2 (tsum_eq_top_of_eq_top ⟨n, ?_⟩)
  exact ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ _, ENNReal.sum_eq_top.2 ⟨c, Finset.mem_univ _, h3⟩⟩

/-- For given spins, `P_n` vanishes almost everywhere on `Uⁿ` or is positive almost everywhere on `Uⁿ`. -/
theorem GC.IsMinimizer.zero_or_pos (hH : StrH f ρ w) {Γ : GC d q .boson} (h : Γ.IsMinimizer ħ w) (hd : Γ.dens = ρ)
    (n : ℕ) (σ : Fin n → Fin q) :
    (∀ᵐ x : Fin n → X d, x ∈ powO {x | 0 < f x} n → (Γ n).amp (withSpin σ x) = 0) ∨
      ∀ᵐ x : Fin n → X d, x ∈ powO {x | 0 < f x} n → 0 < (Γ n).amp (withSpin σ x) := by
  obtain ⟨G, hG⟩ := exists_coherent (q := q) hH.sqrt hH.ne
  have hU : IsOpen {x | 0 < f x} := isOpen_lt continuous_const hH.cont
  refine zero_one ((Γ n).amp_reg (Comp.kinetic_ne_top_of_energy hħ (h.comp_energy_ne_top n)))
    (hG.amp_reg hH.sqrt n) (Γ n).amp_nonneg (isOpen_powO hU) (isPreconnected_powO hH.conn)
    (hG.local_pos hH.cont σ) fun i c => ?_
  refine ne_top_of_le_ne_top (h.fisher_coherent hħ hw hwe hH hG hd n i c) ?_
  refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z => ?_)
  rw [← neg_sub, neg_sq]

/-- `P_n` vanishes outside of `Uⁿ`. -/
lemma GC.amp_outside (hf : SqrtDens f ρ) {s : Stat} {Γ : GC d q s} (hd : Γ.dens = ρ) (n : ℕ) :
    ∀ᵐ z ∂(confMeas d q (Fin n)), (fun i => (z i).1) ∉ powO {x | 0 < f x} n → (Γ n).amp z = 0 := by
  have hT : MeasurableSet {x | f x = 0} := hf.meas (measurableSet_singleton 0)
  have h0 : ρ {x | f x = 0} = 0 := by
    rw [hf.dens, withDensity_apply _ hT, setLIntegral_congr_fun hT (g := fun _ => 0)]
    · simp
    · intro x hx
      have : f x = 0 := hx
      simp [this]
  have h1 : (Γ n).dens {x | f x = 0} = 0 := by
    refine le_antisymm (le_trans ?_ h0.le) zero_le
    rw [← hd]
    exact (Measure.le_iff'.1 (Measure.le_sum (fun n => (Γ n).dens) n)) _
  filter_upwards [(Γ n).amp_zero hT h1] with z hz h2
  apply hz
  rw [mem_powO] at h2
  push Not at h2
  obtain ⟨j, hj⟩ := h2
  exact ⟨j, le_antisymm (not_lt.1 hj) (hf.nonneg _)⟩

/-- Two minimizers have parallel amplitudes. -/
lemma GC.IsMinimizer.amp_parallel {Γ Γ' : GC d q .boson} (h : Γ.IsMinimizer ħ w) (h' : Γ'.IsMinimizer ħ w)
    (hd : Γ'.dens = Γ.dens) (n : ℕ) (i : Fin n) (c : Fin d) : ∀ᵐ z ∂(confMeas d q (Fin n)),
      (Γ n).amp z ≠ 0 → (Γ n).amp z * pd i c (Γ' n).amp z = (Γ' n).amp z * pd i c (Γ n).amp z := by
  have h1 := h.stability hħ hw h'.tot_eq hd
  have h2 : Γ'.energy ħ w ≤ Γ.energy ħ w := h'.min Γ h.tot_eq hd.symm
  have h3 : Γ'.fisher Γ = 0 := by
    have h4 : Γ.energy ħ w + ENNReal.ofReal (ħ ^ 2) * Γ'.fisher Γ ≤ Γ.energy ħ w + 0 := by
      rw [add_zero]; exact h1.trans h2
    have h5 := le_antisymm ((ENNReal.add_le_add_iff_left h.energy_fin).1 h4) zero_le
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact absurd h6 (by simpa using hħ)
    · exact h6
  unfold GC.fisher at h3
  have h4 := tsum_eq_zero_iff.1 h3 n
  unfold GCOT.fisher at h4
  have h5 := (Finset.sum_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 h4) i (Finset.mem_univ _))) c (Finset.mem_univ _)
  replace h5 := (lintegral_eq_zero_iff (measurable_fisherI (Γ' n).amp_wave.meas (Γ n).amp_wave.meas i c)).1 h5
  filter_upwards [h5] with z hz h0
  have h6 := ENNReal.ofReal_eq_zero.1 hz
  have h7 : 0 < (Γ n).amp z ^ 2 := by positivity
  have h8 := (div_le_iff₀ h7).1 h6
  rw [zero_mul] at h8
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h8 (sq_nonneg _)))

/-- For given spins, the amplitudes of two minimizers are proportional. -/
theorem GC.IsMinimizer.amp_proportional (hH : StrH f ρ w) {Γ Γ' : GC d q .boson} (h : Γ.IsMinimizer ħ w)
    (h' : Γ'.IsMinimizer ħ w) (hd : Γ.dens = ρ) (hd' : Γ'.dens = ρ) (n : ℕ) (σ : Fin n → Fin q)
    (hpos : ∀ᵐ x : Fin n → X d, x ∈ powO {x | 0 < f x} n → 0 < (Γ n).amp (withSpin σ x)) :
    ∃ a, ∀ᵐ x : Fin n → X d, (Γ' n).amp (withSpin σ x) = a * (Γ n).amp (withSpin σ x) := by
  obtain ⟨G, hG⟩ := exists_coherent (q := q) hH.sqrt hH.ne
  have hU : IsOpen {x | 0 < f x} := isOpen_lt continuous_const hH.cont
  have hu := (Γ n).amp_reg (Comp.kinetic_ne_top_of_energy hħ (h.comp_energy_ne_top n))
  have hu' := (Γ' n).amp_reg (Comp.kinetic_ne_top_of_energy hħ (h'.comp_energy_ne_top n))
  have hpos' : ∀ᵐ z ∂(confMeas d q (Fin n)), z ∈ overSet σ (powO {x | 0 < f x} n) → 0 < (Γ n).amp z := by
    refine ae_conf.2 fun τ => ?_
    by_cases hτ : τ = σ
    · subst hτ
      filter_upwards [hpos] with x hx hx2
      exact hx (withSpin_mem.1 hx2)
    · exact Eventually.of_forall fun x hx => absurd hx.1 hτ
  obtain ⟨a, ha⟩ := proportional hu' hu (hG.amp_reg hH.sqrt n) (isOpen_powO hU)
    (isPreconnected_powO hH.conn) (hG.local_pos hH.cont σ) hpos
    (fun i c => by
      refine ne_top_of_le_ne_top (h.fisher_coherent hħ hw hwe hH hG hd n i c) ?_
      refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z => ?_)
      rw [← neg_sub, neg_sq])
    (fun i c => by
      filter_upwards [h.amp_parallel hħ hw hwe h' (hd'.trans hd.symm) n i c, hpos'] with z a1 a2 hz
      exact a1 (a2 hz).ne')
  refine ⟨a, ?_⟩
  filter_upwards [ha, ae_conf.1 (GC.amp_outside hħ hw hwe hH.sqrt hd n) σ,
    ae_conf.1 (GC.amp_outside hħ hw hwe hH.sqrt hd' n) σ] with x a1 a2 a3
  by_cases hx : x ∈ powO {x | 0 < f x} n
  · exact a1 hx
  · rw [a2 hx, a3 hx, mul_zero]

/-- The wave functions of a minimizer are proportional to its amplitude, for given spins. -/
theorem GC.IsMinimizer.ψ_proportional (hH : StrH f ρ w) {Γ : GC d q .boson} (h : Γ.IsMinimizer ħ w)
    (hd : Γ.dens = ρ) (n : ℕ) (σ : Fin n → Fin q)
    (hpos : ∀ᵐ x : Fin n → X d, x ∈ powO {x | 0 < f x} n → 0 < (Γ n).amp (withSpin σ x)) :
    ∀ᵐ ω ∂(Γ n).μ, ∃ a : ℂ, ∀ᵐ x : Fin n → X d, (Γ n).ψ (ω, withSpin σ x) = a * (Γ n).amp (withSpin σ x) := by
  obtain ⟨G, hG⟩ := exists_coherent (q := q) hH.sqrt hH.ne
  have hU : IsOpen {x | 0 < f x} := isOpen_lt continuous_const hH.cont
  have hk := Comp.kinetic_ne_top_of_energy hħ (h.comp_energy_ne_top n)
  have hu := (Γ n).amp_reg hk
  have hpar := fun i c => Measure.ae_ae_of_ae_prod ((Γ n).parallel hk (h.kinetic_amp hħ hw n).ge i c)
  have hsl := fun i c => ((Γ n).kinetic_reg hk i c).slice
  have hz := Measure.ae_ae_of_ae_prod (Γ n).ψ_zero
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hpar i), ae_all_iff.2 fun i => ae_all_iff.2 (hsl i), hz]
    with ω b1 b2 b3
  -- the real and imaginary parts
  have key : ∀ L : ℂ →L[ℝ] ℝ, ∃ a, ∀ᵐ x : Fin n → X d, x ∈ powO {x | 0 < f x} n →
      L ((Γ n).ψ (ω, withSpin σ x)) = a * (Γ n).amp (withSpin σ x) := by
    intro L
    have hL : ∀ i c, (partFlow d q (Fin n) i (coord c)).Reg (L ∘ fun z => (Γ n).ψ (ω, z)) := fun i c =>
      (b2 i c).1.comp L.measurable (S := univ) (fun _ => mem_univ _) (mem_univ _) (map_zero L)
        L.lipschitzWith.lipschitzOnWith
    refine proportional (f := L ∘ fun z => (Γ n).ψ (ω, z)) hL hu (hG.amp_reg hH.sqrt n) (isOpen_powO hU)
      (isPreconnected_powO hH.conn) (hG.local_pos hH.cont σ) hpos (fun i c => ?_) (fun i c => ?_)
    · refine ne_top_of_le_ne_top (h.fisher_coherent hħ hw hwe hH hG hd n i c) ?_
      refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z => ?_)
      rw [← neg_sub, neg_sq]
    · filter_upwards [b1 i c, (b2 i c).2, Flow.deriv_comp (S := univ) (b2 i c).1 (fun _ => mem_univ _) (hL i c)]
        with z a1 a2 a3 _
      have a4 := a3 L L.hasFDerivAt.hasFDerivWithinAt
      have a5 := congrArg L a1
      rw [map_smul, map_smul] at a5
      rw [a2, ← a4] at a5
      refine (show _ = _ from a5).trans ?_
      exact mul_comm _ _
  obtain ⟨a, ha⟩ := key Complex.reCLM
  obtain ⟨b, hb⟩ := key Complex.imCLM
  refine ⟨⟨a, b⟩, ?_⟩
  filter_upwards [ha, hb, ae_conf.1 (GC.amp_outside hħ hw hwe hH.sqrt hd n) σ, ae_conf.1 b3 σ] with x a1 a2 a3 a4
  by_cases hx : x ∈ powO {x | 0 < f x} n
  · refine Complex.ext ?_ ?_
    · rw [Complex.re_mul_ofReal]; exact a1 hx
    · rw [Complex.im_mul_ofReal]; exact a2 hx
  · have a5 := a3 hx
    rw [a4 a5, a5]; simp

end thm

/-! ### Particles without spin -/

section spinless

variable {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
include hħ hw hwe

/-- **Positivity** (`thm:str_unique` (i)): if `n` is in the support of a bosonic minimizer, then `P_n > 0` almost
everywhere on `Uⁿ`. -/
theorem GC.IsMinimizer.positive (hH : StrH f ρ w) {Γ : GC d 1 .boson} (h : Γ.IsMinimizer ħ w) (hd : Γ.dens = ρ)
    (hn : n ∈ Γ.supp) (σ : Fin n → Fin 1) :
    ∀ᵐ x : Fin n → X d, x ∈ powO {x | 0 < f x} n → 0 < (Γ n).amp (withSpin σ x) := by
  rcases h.zero_or_pos hħ hw hwe hH hd n σ with h0 | h0
  swap
  · exact h0
  exfalso
  refine hn ?_
  rw [(Γ n).trace_eq_amp]
  have h1 : ∀ᵐ z ∂(confMeas d 1 (Fin n)), (Γ n).amp z = 0 := by
    refine ae_conf.2 fun τ => ?_
    rw [Subsingleton.elim τ σ]
    filter_upwards [h0, ae_conf.1 (GC.amp_outside hħ hw hwe hH.sqrt hd n) σ] with x a1 a2
    by_cases hx : x ∈ powO {x | 0 < f x} n
    · exact a1 hx
    · exact a2 hx
  rw [lintegral_congr_ae (g := fun _ => 0) (by filter_upwards [h1] with z hz; rw [hz]; simp)]
  simp

/-- The density of the `n`-particle component of a minimizer charges all the sets of positive measure in `U`. -/
theorem GC.IsMinimizer.dens_pos (hH : StrH f ρ w) {Γ : GC d 1 .boson} (h : Γ.IsMinimizer ħ w) (hd : Γ.dens = ρ)
    (hn : n ∈ Γ.supp) (hn0 : n ≠ 0) {A : Set (X d)} (hA : MeasurableSet A) (hAU : A ⊆ {x | 0 < f x})
    (hA0 : volume A ≠ 0) : (Γ n).dens A ≠ 0 := by
  intro h0
  have h1 := ae_conf.1 ((Γ n).amp_zero hA h0) 0
  have h2 := h.positive hħ hw hwe hH hd hn 0
  have h3 : ∀ᵐ x : Fin n → X d, x ∉ powO A n := by
    filter_upwards [h1, h2] with x a1 a2 hx
    have hx' := mem_powO.1 hx
    have := a1 ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, hx' _⟩
    exact (a2 (mem_powO.2 fun j => hAU (hx' j))).ne' this
  have h4 : volume (powO A n) = 0 := by simpa [ae_iff] using h3
  unfold powO at h4
  rw [volume_pi_pi, Finset.prod_eq_zero_iff] at h4
  obtain ⟨_, _, h5⟩ := h4
  exact hA0 h5

/-- **Purity and uniqueness** (`thm:str_unique` (ii)): there is one non-negative function `Ψ`, normalized if it is of any
use, such that the `n`-particle component of every minimizer with the density `ρ` is `λ_n |Ψ⟩⟨Ψ|`. -/
theorem str_unique (hH : StrH f ρ w) (n : ℕ) : ∃ Ψ : (Fin n → Pt d 1) → ℝ, Measurable Ψ ∧ (∀ z, 0 ≤ Ψ z) ∧
    ((∃ Γ : GC d 1 .boson, Γ.IsMinimizer ħ w ∧ Γ.dens = ρ ∧ n ∈ Γ.supp) →
      ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂(confMeas d 1 (Fin n)) = 1) ∧
    ∀ Γ : GC d 1 .boson, Γ.IsMinimizer ħ w → Γ.dens = ρ → (Γ n).RankOne Ψ := by
  by_cases hex : ∃ Γ : GC d 1 .boson, Γ.IsMinimizer ħ w ∧ Γ.dens = ρ ∧ n ∈ Γ.supp
  swap
  · refine ⟨fun _ => 0, measurable_const, fun _ => le_rfl, fun h => absurd h hex, fun Γ h hd => ⟨fun _ => 0,
      measurable_const, ?_⟩⟩
    have h0 : (Γ n).trace = 0 := by
      by_contra h1
      exact hex ⟨Γ, h, hd, h1⟩
    filter_upwards [(Γ n).ψ_of_trace_zero h0] with z hz
    rw [hz]; simp
  obtain ⟨Γ₀, h₀, hd₀, hn₀⟩ := hex
  set t := (Γ₀ n).trace.toReal with ht
  have ht0 : 0 < t := ENNReal.toReal_pos hn₀ (Γ₀ n).trace_ne_top
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  have hΨm : Measurable fun z => (√t)⁻¹ * (Γ₀ n).amp z := (Γ₀ n).amp_wave.meas.const_mul _
  have hΨ1 : ∫⁻ z, ‖(√t)⁻¹ * (Γ₀ n).amp z‖ₑ ^ 2 ∂(confMeas d 1 (Fin n)) = 1 := by
    simp only [eNorm_mul, mul_pow]
    rw [lintegral_const_mul _ ((Γ₀ n).amp_wave.meas.eNorm.pow_const 2), ← (Γ₀ n).trace_eq_amp, Flow.enorm_real_sq,
      inv_pow, Real.sq_sqrt ht0.le, ← ENNReal.ofReal_toReal (Γ₀ n).trace_ne_top, ← ht,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ ht0.ne', ENNReal.ofReal_one]
  refine ⟨fun z => (√t)⁻¹ * (Γ₀ n).amp z, hΨm, fun z => mul_nonneg (by positivity) ((Γ₀ n).amp_nonneg z),
    fun _ => hΨ1, fun Γ h hd => ?_⟩
  refine (Γ n).rankOne_of_ae hΨm hΨ1 ?_
  by_cases hn : n ∈ Γ.supp
  · obtain ⟨b, hb⟩ := h₀.amp_proportional hħ hw hwe hH h hd₀ hd n 0 (h₀.positive hħ hw hwe hH hd₀ hn₀ 0)
    filter_upwards [h.ψ_proportional hħ hw hwe hH hd n 0 (h.positive hħ hw hwe hH hd hn 0)] with ω hω
    obtain ⟨a, ha⟩ := hω
    refine ⟨a * b * √t, ?_⟩
    have ha' : ∀ᵐ z ∂(confMeas d 1 (Fin n)), (Γ n).ψ (ω, z) = a * (Γ n).amp z :=
      ae_conf.2 fun τ => by rw [Subsingleton.elim τ 0]; exact ha
    have hb' : ∀ᵐ z ∂(confMeas d 1 (Fin n)), (Γ n).amp z = b * (Γ₀ n).amp z :=
      ae_conf.2 fun τ => by rw [Subsingleton.elim τ 0]; exact hb
    filter_upwards [ha', hb'] with z a1 a2
    rw [a1, a2]
    push_cast
    have : ((√t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hst.ne'
    field_simp
  · have h0 : (Γ n).trace = 0 := by_contra hn
    filter_upwards [Measure.ae_ae_of_ae_prod ((Γ n).ψ_of_trace_zero h0)] with ω hω
    refine ⟨0, ?_⟩
    filter_upwards [hω] with z hz
    rw [hz]; simp

/-- The density of a wave function. -/
noncomputable def waveDens (Ψ : (Fin n → Pt d q) → ℝ) : Measure (X d) :=
  ∑ i, ((confMeas d q (Fin n)).withDensity fun z => ‖Ψ z‖ₑ ^ 2).map fun z => (z i).1

omit hħ hw hwe in
/-- Part (iii) of `thm:str_unique`. Independence is needed only when the two
series of nonnegative measures have the same finite sum. -/
theorem str_unique_weights_finite {Ψ : ∀ n, (Fin n → Pt d 1) → ℝ} (hΨm : ∀ n, Measurable (Ψ n))
    (hΨ1 : ∀ n, (∃ Γ : GC d 1 .boson, Γ.IsMinimizer ħ w ∧ Γ.dens = ρ ∧ n ∈ Γ.supp) →
      ∫⁻ z, ‖Ψ n z‖ₑ ^ 2 ∂(confMeas d 1 (Fin n)) = 1)
    (hΨ : ∀ n, ∀ Γ : GC d 1 .boson, Γ.IsMinimizer ħ w → Γ.dens = ρ → (Γ n).RankOne (Ψ n))
    (hli : ∀ a b : ℕ → ℝ≥0∞,
      (∀ n, (n = 0 ∨ ¬ ∃ Γ : GC d 1 .boson, Γ.IsMinimizer ħ w ∧ Γ.dens = ρ ∧ n ∈ Γ.supp) → a n = 0 ∧ b n = 0) →
      (Measure.sum (fun n => a n • waveDens (Ψ n))) univ ≠ ∞ →
      Measure.sum (fun n => a n • waveDens (Ψ n)) = Measure.sum (fun n => b n • waveDens (Ψ n)) → a = b)
    {Γ Γ' : GC d 1 .boson} (h : Γ.IsMinimizer ħ w) (h' : Γ'.IsMinimizer ħ w) (hd : Γ.dens = ρ) (hd' : Γ'.dens = ρ) :
    ∀ n, (Γ n).trace = (Γ' n).trace ∧ ∀ᵐ z ∂(confMeas d 1 (Fin n)), ∀ᵐ z' ∂(confMeas d 1 (Fin n)),
      (Γ n).kernel z z' = (Γ' n).kernel z z' := by
  classical
  -- the density of a minimizer
  have hden : ∀ Γ : GC d 1 .boson, Γ.IsMinimizer ħ w → Γ.dens = ρ →
      Measure.sum (fun n => (if n = 0 then 0 else (Γ n).trace) • waveDens (Ψ n)) = ρ := by
    intro Γ h hd
    rw [← hd]
    unfold GC.dens
    congr 1; ext1 n
    by_cases hn0 : n = 0
    · subst hn0
      rw [ite_eq_left rfl, zero_smul]
      unfold Comp.dens; simp
    rw [ite_eq_right hn0]
    by_cases hn : n ∈ Γ.supp
    · unfold Comp.dens waveDens
      rw [(hΨ n Γ h hd).law (hΨm n) (hΨ1 n ⟨Γ, h, hd, hn⟩), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.map_smul (R := ℝ≥0∞)]
      exact (measurable_fst.comp (measurable_pi_apply i)).aemeasurable
    · have h0 : (Γ n).trace = 0 := by_contra hn
      rw [h0, zero_smul]
      refine (Measure.measure_univ_eq_zero.1 ?_).symm
      rw [(Γ n).dens_univ, h0, mul_zero]
  have hz : ∀ Γ : GC d 1 .boson, Γ.IsMinimizer ħ w → Γ.dens = ρ → ∀ n,
      (n = 0 ∨ ¬ ∃ Γ : GC d 1 .boson, Γ.IsMinimizer ħ w ∧ Γ.dens = ρ ∧ n ∈ Γ.supp) →
        (if n = 0 then 0 else (Γ n).trace) = 0 := by
    intro Γ h hd n hn
    rcases hn with hn | hn
    · rw [ite_eq_left hn]
    · split_ifs
      · rfl
      · by_contra h1
        exact hn ⟨Γ, h, hd, h1⟩
  have hab := hli (fun n => if n = 0 then 0 else (Γ n).trace) (fun n => if n = 0 then 0 else (Γ' n).trace)
    (fun n hn => ⟨hz Γ h hd n hn, hz Γ' h' hd' n hn⟩)
    (by rw [hden Γ h hd, ← hd]; exact h.dens_fin)
    ((hden Γ h hd).trans (hden Γ' h' hd').symm)
  have htr : ∀ n, (Γ n).trace = (Γ' n).trace := by
    have h1 : ∀ n, n ≠ 0 → (Γ n).trace = (Γ' n).trace := fun n hn => by
      have := congrFun hab n
      simpa [hn] using this
    intro n
    by_cases hn : n = 0
    swap
    · exact h1 n hn
    subst hn
    have e : ∀ Γ : GC d 1 .boson, Γ.tot = (Γ 0).trace + ∑' n, (Γ (n + 1)).trace := fun Γ =>
      tsum_eq_zero_add' CompleteLattice.summable
    have h2 : (Γ 0).trace + ∑' n, (Γ (n + 1)).trace = (Γ' 0).trace + ∑' n, (Γ (n + 1)).trace := by
      rw [← e, h.tot_eq, ← h'.tot_eq, e Γ']
      congr 1
      exact tsum_congr fun n => (h1 (n + 1) (Nat.succ_ne_zero n)).symm
    refine (ENNReal.add_left_inj ?_).1 h2
    refine ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_
    rw [← h.tot_eq, e]; exact le_add_self
  intro n
  refine ⟨htr n, ?_⟩
  by_cases hn : n ∈ Γ.supp
  · have hN := hΨ1 n ⟨Γ, h, hd, hn⟩
    filter_upwards [(hΨ n Γ h hd).kernel (hΨm n) hN, (hΨ n Γ' h' hd').kernel (hΨm n) hN] with z a1 a2
    filter_upwards [a1, a2] with z' b1 b2
    rw [b1, b2, htr n]
  · have h0 : (Γ n).trace = 0 := by_contra hn
    have h0' : (Γ' n).trace = 0 := by rw [← htr n, h0]
    have e : ∀ Γ : GC d 1 .boson, (Γ n).trace = 0 → ∀ᵐ z ∂(confMeas d 1 (Fin n)), ∀ z', (Γ n).kernel z z' = 0 := by
      intro Γ h0
      have h1 := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        ((Γ n).ψ_of_trace_zero h0))
      filter_upwards [h1] with z hz z'
      unfold Comp.kernel
      rw [integral_congr_ae (g := fun _ => 0)]
      · simp
      · filter_upwards [hz] with ω hω
        have : (Γ n).ψ (ω, z) = 0 := hω
        rw [this, zero_mul]
    filter_upwards [e Γ h0, e Γ' h0'] with z a1 a2
    exact Eventually.of_forall fun z' => by rw [a1, a2]

/-- Version with independence for all nonnegative measure sums. -/
theorem str_unique_weights (_hH : StrH f ρ w) {Ψ : ∀ n, (Fin n → Pt d 1) → ℝ} (hΨm : ∀ n, Measurable (Ψ n))
    (hΨ1 : ∀ n, (∃ Γ : GC d 1 .boson, Γ.IsMinimizer ħ w ∧ Γ.dens = ρ ∧ n ∈ Γ.supp) →
      ∫⁻ z, ‖Ψ n z‖ₑ ^ 2 ∂(confMeas d 1 (Fin n)) = 1)
    (hΨ : ∀ n, ∀ Γ : GC d 1 .boson, Γ.IsMinimizer ħ w → Γ.dens = ρ → (Γ n).RankOne (Ψ n))
    (hli : ∀ a b : ℕ → ℝ≥0∞,
      (∀ n, (n = 0 ∨ ¬ ∃ Γ : GC d 1 .boson, Γ.IsMinimizer ħ w ∧ Γ.dens = ρ ∧ n ∈ Γ.supp) → a n = 0 ∧ b n = 0) →
      Measure.sum (fun n => a n • waveDens (Ψ n)) = Measure.sum (fun n => b n • waveDens (Ψ n)) → a = b)
    {Γ Γ' : GC d 1 .boson} (h : Γ.IsMinimizer ħ w) (h' : Γ'.IsMinimizer ħ w) (hd : Γ.dens = ρ) (hd' : Γ'.dens = ρ) :
    ∀ n, (Γ n).trace = (Γ' n).trace ∧ ∀ᵐ z ∂(confMeas d 1 (Fin n)), ∀ᵐ z' ∂(confMeas d 1 (Fin n)),
      (Γ n).kernel z z' = (Γ' n).kernel z z' :=
  str_unique_weights_finite hΨm hΨ1 hΨ (fun a b hs _ => hli a b hs) h h' hd hd'

end spinless

end GCOT
