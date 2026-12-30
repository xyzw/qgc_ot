import GCOT.ExcKin
import GCOT.LocScale
import GCOT.Multipliers

/-!
# Removal and insertion of a particle (`lem:exc_transfer`)

For a finite set `S` of sectors, `Δ = Γ.res S` is the part of the minimizer `Γ` in these sectors and `ρ_S`, `Θ_S` are its
density and the excess of its kinetic energy density. We remove from `Δ` the particle `i` at the rate `t a(xᵢ)²`, and insert
into the component `K` a new particle of density `ρ_S`, at the rate `t α(x, Y)²`. If `a(x)² = ∫ α(x, Y)² dP_K(Y)` then the
density does not change, and the variational principle gives `GC.IsMinimizer.exc_core`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q K : ℕ} {s : Stat}

/-! ### The part of a state in finitely many sectors -/

/-- The part of `Γ` in the sectors of `S`. -/
noncomputable def GC.res (Γ : GC d q s) (S : Finset ℕ) : GC d q s := Γ.smul fun n => if n ∈ S then 1 else 0

section res

variable (Γ : GC d q s) (S : Finset ℕ)

lemma res_coef_tsum (g : ℕ → ℝ≥0∞) : ∑' n, ((if n ∈ S then 1 else 0 : ℝ≥0) : ℝ≥0∞) * g n = ∑ n ∈ S, g n := by
  rw [tsum_eq_sum (s := S) fun n hn => by simp [hn]]
  exact Finset.sum_congr rfl fun n hn => by simp [hn]

lemma GC.res_trace (n : ℕ) : (Γ.res S n).trace = ((if n ∈ S then 1 else 0 : ℝ≥0) : ℝ≥0∞) * (Γ n).trace :=
  Comp.trace_smul _ _

lemma GC.res_kinetic (n : ℕ) : (Γ.res S n).kinetic = ((if n ∈ S then 1 else 0 : ℝ≥0) : ℝ≥0∞) * (Γ n).kinetic :=
  Comp.kinetic_smul _ _

lemma GC.res_cost (w : X d → ℝ≥0∞) (n : ℕ) :
    (Γ.res S n).cost w = ((if n ∈ S then 1 else 0 : ℝ≥0) : ℝ≥0∞) * (Γ n).cost w := Comp.cost_smul _ _ _

lemma GC.res_energy (ħ : ℝ) (w : X d → ℝ≥0∞) (n : ℕ) :
    (Γ.res S n).energy ħ w = ((if n ∈ S then 1 else 0 : ℝ≥0) : ℝ≥0∞) * (Γ n).energy ħ w := Comp.energy_smul _ _ _ _

lemma GC.res_ex (n : ℕ) (F : (Fin n → Pt d q) → ℝ≥0∞) :
    (Γ.res S n).ex F = ((if n ∈ S then 1 else 0 : ℝ≥0) : ℝ≥0∞) * (Γ n).ex F := Comp.ex_smul _ _ _

lemma GC.res_lintegral_dens (n : ℕ) (φ : X d → ℝ≥0∞) :
    ∫⁻ x, φ x ∂(Γ.res S n).dens = ((if n ∈ S then 1 else 0 : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, φ x ∂(Γ n).dens := by
  have : (Γ.res S n).dens = (if n ∈ S then 1 else 0 : ℝ≥0) • (Γ n).dens := Comp.dens_smul _ _
  rw [this, lintegral_smul_measure]; rfl

lemma GC.lintegral_res_dens (φ : X d → ℝ≥0∞) :
    ∫⁻ x, φ x ∂(Γ.res S).dens = ∑ n ∈ S, ∫⁻ x, φ x ∂(Γ n).dens := by
  rw [GC.lintegral_dens]
  simp_rw [Γ.res_lintegral_dens]
  exact res_coef_tsum S _

lemma GC.res_dens_le : (Γ.res S).dens ≤ Γ.dens := by
  refine Measure.le_iff.2 fun B hB => ?_
  have hm : Measurable (B.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hB
  rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB, Γ.lintegral_res_dens, GC.lintegral_dens]
  exact sum_le_tsum _

lemma GC.res_kinetic_le : (Γ.res S).kinetic ≤ Γ.kinetic := by
  unfold GC.kinetic
  simp_rw [Γ.res_kinetic]
  rw [res_coef_tsum]
  exact sum_le_tsum _

lemma GC.res_dens_ne_top (hd : Γ.dens univ ≠ ∞) : (Γ.res S).dens univ ≠ ∞ :=
  ne_top_of_le_ne_top hd (Measure.le_iff'.1 (Γ.res_dens_le S) _)

lemma GC.res_kinetic_ne_top (hk : Γ.kinetic ≠ ∞) : (Γ.res S).kinetic ≠ ∞ := ne_top_of_le_ne_top hk (Γ.res_kinetic_le S)

/-- The kinetic energy of the removed particles is a finite sum. -/
lemma GC.res_kinOne (a : X d → ℝ) :
    ∑' n, ∑ i, kinOne (Γ.res S n).μ i (fun z => (a (z.2 i).1 : ℂ) * (Γ.res S n).ψ z)
      = ∑ n ∈ S, ∑ i, kinOne (Γ.res S n).μ i (fun z => (a (z.2 i).1 : ℂ) * (Γ.res S n).ψ z) := by
  refine tsum_eq_sum fun n hn => Finset.sum_eq_zero fun i _ => ?_
  have e : (fun z : (Γ.res S n).Ω × (Fin n → Pt d q) => (a (z.2 i).1 : ℂ) * (Γ.res S n).ψ z) = fun z => (0 : ℂ) * 0 := by
    ext1 z
    have : (Γ.res S n).ψ z = (Real.sqrt ((if n ∈ S then 1 else 0 : ℝ≥0) : ℝ) : ℂ) * (Γ n).ψ z := rfl
    rw [this, ite_eq_right hn]; simp
  rw [e, kinOne_const_mul]; simp

end res

/-! ### The inserted wave function -/

/-- The wave function `F` after the insertion of a particle with the amplitude `α`: an admissible function with the same
expectations as `α (ψ₁ ⊗ ψ)` and which has not more kinetic energy. -/
structure InsF (C₁ : Comp d q s 1) (C : Comp d q s K) (α : (Fin 1 ⊕ Fin K → X d) → ℝ)
    (F : (C₁.Ω × C.Ω) × (Fin 1 ⊕ Fin K → Pt d q) → ℂ) : Prop where
  meas : Measurable F
  adm₀ : ∀ t, s.Adm (leftS 1 K)ᶜ fun z : (C₁.Ω × C.Ω) × (Fin 1 ⊕ Fin K → Pt d q) =>
    (smallG (fun _ : Unit => α) t none (pos z.2) : ℂ) * tens C₁.ψ C.ψ z
  adm : s.Adm Finset.univ F
  exp : ∀ O : (Fin 1 ⊕ Fin K → Pt d q) → ℝ≥0∞, Measurable O →
      (∀ (π : Equiv.Perm (Fin 1 ⊕ Fin K)) z, O (z ∘ π) = O z) →
      expect (C₁.μ.prod C.μ) F O = expect (C₁.μ.prod C.μ) (fun z => (α (pos z.2) : ℂ) * tens C₁.ψ C.ψ z) O
  kin : kin (C₁.μ.prod C.μ) F ≤ kin (C₁.μ.prod C.μ) (fun z => (α (pos z.2) : ℂ) * tens C₁.ψ C.ψ z)

lemma insF_boson (C₁ : Comp d q .boson 1) (C : Comp d q .boson K) {α : (Fin 1 ⊕ Fin K → X d) → ℝ} (hα : Measurable α) :
    InsF C₁ C α fun z => (α (pos z.2) : ℂ) * tens C₁.ψ C.ψ z where
  meas := (Complex.measurable_ofReal.comp (hα.comp (measurable_pos.comp measurable_snd))).mul (measurable_tens C₁.meas C.meas)
  adm₀ _ := trivial
  adm := trivial
  exp _ _ _ := rfl
  kin := le_rfl

/-- For fermions the inserted particle is located in a region `U` which contains no other particle. -/
lemma insF_fermion (C₁ : Comp d q .fermion 1) (C : Comp d q .fermion K) {α : (Fin 1 ⊕ Fin K → X d) → ℝ} (hα : Measurable α)
    (hsym : ∀ (σ : Equiv.Perm (Fin K)) x, α (x ∘ Equiv.Perm.sumCongr 1 σ) = α x) {U : X d → Prop}
    (hU : ∀ x, α x ≠ 0 → U (x (Sum.inl 0)) ∧ ∀ k, ¬ U (x (Sum.inr k))) :
    InsF C₁ C α (asym Finset.univ (Sum.inl 0) fun z => (α (pos z.2) : ℂ) * tens C₁.ψ C.ψ z) := by
  have hsym' : ∀ (π : Equiv.Perm (Fin 1)) (σ : Equiv.Perm (Fin K)) x, α (x ∘ Equiv.Perm.sumCongr π σ) = α x := by
    intro π σ x; rw [Subsingleton.elim π 1]; exact hsym σ x
  have hgm : Measurable fun z : (C₁.Ω × C.Ω) × (Fin 1 ⊕ Fin K → Pt d q) => (α (pos z.2) : ℂ) * tens C₁.ψ C.ψ z :=
    (Complex.measurable_ofReal.comp (hα.comp (measurable_pos.comp measurable_snd))).mul (measurable_tens C₁.meas C.meas)
  have hexcl : Excl Finset.univ (Sum.inl 0) (fun p : Pt d q => U p.1)
      (fun z : (C₁.Ω × C.Ω) × (Fin 1 ⊕ Fin K → Pt d q) => (α (pos z.2) : ℂ) * tens C₁.ψ C.ψ z) := by
    intro z hz
    have h1 : α (pos z.2) ≠ 0 := by
      have := left_ne_zero_of_mul hz
      exact_mod_cast this
    obtain ⟨h2, h3⟩ := hU _ h1
    refine ⟨h2, ?_⟩
    rintro (j | j) _ hji
    · exact absurd (by rw [Subsingleton.elim j 0]) hji
    · exact h3 j
  refine ⟨measurable_asym hgm, fun t => ?_, ?_, fun O hO hOs => ?_, ?_⟩
  · refine adm_mul_tens _ _ (Or.inr subset_rfl) fun π σ _ x => ?_
    simp only [smallG, hsym']
  · refine adm_asym (Finset.mem_univ _) (adm_mul_tens _ _ (Or.inr ?_) fun π σ _ x => hsym' π σ x)
    rintro (j | j) hj
    · exact absurd (by rw [Subsingleton.elim j 0]) (Finset.ne_of_mem_erase hj)
    · simp
  · exact expect_asym _ hexcl (Finset.mem_univ _) hgm hO fun p _ z => hOs _ z
  · exact kin_asym_le _ hexcl (Finset.mem_univ _) hgm

/-! ### The variational inequality -/

/-- **Removal and insertion of a particle**, when the wave function after the insertion is given. -/
theorem GC.IsMinimizer.exc_core {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {Γ : GC d q s} (h : Γ.IsMinimizer ħ w) (S : Finset ℕ) (K : ℕ) (σ₀ : Fin q) {r : X d → ℝ} (hr : Measurable r)
    (hr2 : ∫⁻ x, ‖r x‖ₑ ^ 2 ≠ ∞) (hrΔ : r = (Γ.res S).sqrtD) {α : (Fin 1 ⊕ Fin K → X d) → ℝ} {L : ℝ≥0} {M : ℝ}
    (hL : LipschitzWith L α) (hM : ∀ x, |α x| ≤ M)
    {F : ((oneComp s hr hr2 σ₀).Ω × (Γ K).Ω) × (Fin 1 ⊕ Fin K → Pt d q) → ℂ}
    (hF : InsF (oneComp s hr hr2 σ₀) (Γ K) α F) :
    ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, ENNReal.ofReal (ampA' (Γ K).plaw α x ^ 2) * (Γ.res S).theta x)
        + ∑ n ∈ S, ∑ i, (Γ n).ex (fun z => ENNReal.ofReal (ampA' (Γ K).plaw α (z i).1 ^ 2) * selfP w i (pos z))
      ≤ ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, (∫⁻ Y, gradSqP α (atP x Y) ∂(Γ K).plaw) * ‖r x‖ₑ ^ 2)
        + ∫⁻ x, (∫⁻ Y, ENNReal.ofReal (α (atP x Y) ^ 2) * mutP w x Y ∂(Γ K).plaw) * ‖r x‖ₑ ^ 2 := by
  classical
  set C₁ := oneComp s hr hr2 σ₀ with hC₁
  set μ := C₁.μ.prod (Γ K).μ with hμ
  set f := tens C₁.ψ (Γ K).ψ with hf
  have hk := h.kinetic_ne_top hħ
  have hΔk := Γ.res_kinetic_ne_top S hk
  have hΔd := Γ.res_dens_ne_top S h.dens_fin
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set a := ampA' (Γ K).plaw α with ha
  have haL := ampA'_lip (Γ K).plaw hL hM
  have haM := ampA'_le (Γ K).plaw hL hM hM0
  set La : ℝ≥0 := L * (√((Γ K).plaw univ).toReal).toNNReal
  set Ma : ℝ := M * √((Γ K).plaw univ).toReal
  have hMa0 : 0 ≤ Ma := by positivity
  have hreg : ∀ c, (trFlow d (coord c)).Reg r := fun c => hrΔ ▸ (Γ.res S).reg_sqrtD hΔk hΔd c
  have hr0 : ∀ x, 0 ≤ r x := fun x => hrΔ ▸ (Γ.res S).sqrtD_nonneg x
  -- the density of the inserted particle
  have hdens : ∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x * ‖r x‖ₑ ^ 2 = ∑ n ∈ S, ∫⁻ x, φ x ∂(Γ n).dens := by
    intro φ hφ
    rw [← Γ.lintegral_res_dens, (Γ.res S).dens_eq hΔd, lintegral_withDensity_eq_lintegral_mul _
      (by have := (Γ.res S).measurable_sqrtD; fun_prop) hφ]
    refine lintegral_congr fun x => ?_
    rw [hrΔ, Flow.enorm_real_sq, mul_comm]; rfl
  have hC₁t : C₁.trace = ∫⁻ x, ‖r x‖ₑ ^ 2 := oneComp_trace hr hr2 σ₀
  -- the weights
  set m : ℝ≥0 := C₁.trace.toNNReal with hm
  have hmC : (m : ℝ≥0∞) = C₁.trace := ENNReal.coe_toNNReal C₁.trace_ne_top
  set e : ℕ → ℝ≥0 := fun n => (if n ∈ S then 1 else 0) + (if n = K then m else 0) with he
  have heM : ∀ n, e n ≤ 1 + m := fun n => by
    refine add_le_add ?_ ?_ <;> split_ifs <;> simp
  have hesum : ∀ g : ℕ → ℝ≥0∞, ∑' n, (e n : ℝ≥0∞) * g n = ∑ n ∈ S, g n + C₁.trace * g K := by
    intro g
    simp only [he, ENNReal.coe_add, add_mul]
    rw [tsum_add, res_coef_tsum, tsum_eq_single K fun n hn => by simp [hn]]
    simp [hmC]
  -- the quantities
  set E := ENNReal.ofReal (ħ ^ 2) with hE
  set X₁ := ∫⁻ x, ENNReal.ofReal (a x ^ 2) * (Γ.res S).theta x with hX₁
  set W := weiz fun x => a x * r x with hW
  set S₁ := ∑ n ∈ S, ∑ i, (Γ n).ex (fun z => ENNReal.ofReal (a (z i).1 ^ 2) * selfP w i (pos z)) with hS₁
  set G₁ := ∫⁻ x, (∫⁻ Y, gradSqP α (atP x Y) ∂(Γ K).plaw) * ‖r x‖ₑ ^ 2 with hG₁
  set V₁ := ∫⁻ x, (∫⁻ Y, ENNReal.ofReal (α (atP x Y) ^ 2) * mutP w x Y ∂(Γ K).plaw) * ‖r x‖ₑ ^ 2 with hV₁
  have hWfin : W ≠ ∞ := by
    refine ENNReal.sum_ne_top.2 fun c _ => ?_
    exact ((hreg c).smul_bl haL.continuous.measurable haM fun t x => bl_shift haL c t x).en
  have hαm := hL.continuous.measurable
  have hVeq : expect μ f (fun z => ENNReal.ofReal (α (pos z) ^ 2) * mutInt w 0 z) = V₁ := by
    have hH : Measurable fun x : Fin 1 ⊕ Fin K → X d =>
        ENNReal.ofReal (α x ^ 2) * mutP w (x (Sum.inl 0)) (x ∘ Sum.inr) :=
      ((hαm.pow_const 2).ennreal_ofReal).mul ((measurable_mutP (K := K) hw).comp
        (f := fun x : Fin 1 ⊕ Fin K → X d => (x (Sum.inl 0), x ∘ Sum.inr)) (by fun_prop))
    exact expect_insert hr hr2 σ₀ (Γ K) hH
  have hGeq : ∑ k, expect μ f (fun z => gradOne α (Sum.inr k) (pos z)) + expect μ f (fun z => gradOne α (Sum.inl 0) (pos z))
      = G₁ := by
    have hfm : Measurable f := measurable_tens C₁.meas (Γ K).meas
    have hgm : ∀ i, Measurable fun z : Fin 1 ⊕ Fin K → Pt d q => gradOne α i (pos z) := fun i =>
      (measurable_gradOne hL.continuous i).comp measurable_pos
    rw [← expect_sum μ hfm fun k => hgm (Sum.inr k), ← expect_add μ hfm (Finset.measurable_fun_sum _ fun k _ => hgm (Sum.inr k))]
    refine Eq.trans ?_ (expect_insert hr hr2 σ₀ (Γ K) (measurable_gradSqP hL.continuous))
    congr 1; ext1 z
    rw [← sum_gradOne, Fintype.sum_sum_type, Fin.sum_univ_one, add_comm]
  have hgradW : kinOne μ (Sum.inl 0) (fun z => (α (pos z.2) : ℂ) * f z) + ∑ n ∈ S, ∫⁻ x, gradSq a x ∂(Γ n).dens
      = W + expect μ f fun z => gradOne α (Sum.inl 0) (pos z) := by
    rw [← hdens _ (measurable_gradSq haL.continuous)]
    exact insert_identity hr hr2 σ₀ (Γ K) hreg hr0 hL hM
  have hrem : ∑ n ∈ S, ∑ i, kinOne (Γ.res S n).μ i (fun z => (a (z.2 i).1 : ℂ) * (Γ.res S n).ψ z) = X₁ + W := by
    rw [← Γ.res_kinOne S a, (Γ.res S).sum_kinOne_loc hΔk hΔd haL haM, hW, hrΔ]
  have hKfin : (∑ n ∈ S, (Γ n).kinetic + C₁.trace * (Γ K).kinetic) ≠ ∞ := by
    have h1 : ∀ n, (Γ n).kinetic ≠ ∞ := fun n => ne_top_of_le_ne_top hk (le_tsum (fun n => (Γ n).kinetic) n)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun n _ => h1 n, ENNReal.mul_ne_top C₁.trace_ne_top (h1 K)⟩
  have hcfin : (∑ n ∈ S, (Γ n).cost w + C₁.trace * (Γ K).cost w) ≠ ∞ := by
    have h1 : ∀ n, (Γ n).cost w ≠ ∞ := fun n =>
      ne_top_of_le_ne_top (h.comp_energy_ne_top n) (by unfold Comp.energy; exact le_add_self)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun n _ => h1 n, ENNReal.mul_ne_top C₁.trace_ne_top (h1 K)⟩
  set Kin₀ := ∑ n ∈ S, (Γ n).kinetic + C₁.trace * (Γ K).kinetic with hKin₀
  set cost₀ := ∑ n ∈ S, (Γ n).cost w + C₁.trace * (Γ K).cost w with hcost₀
  -- the remainder
  set R₁ : ℝ≥0∞ := ∑ n ∈ S, ((n * d : ℕ) * ENNReal.ofReal ((2 * n * Ma * La) ^ 2) * (Γ n).trace) with hR₁
  set R₂ : ℝ≥0∞ := K * (d * ENNReal.ofReal ((2 * M * L) ^ 2) * (C₁.trace * (Γ K).trace)) with hR₂
  have hRfin : E * (R₁ + R₂) ≠ ∞ := by
    have h1 : ∀ n, (Γ n).trace ≠ ∞ := fun n => (Γ n).trace_ne_top
    have h2 := C₁.trace_ne_top
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun n _ => ?_, ?_⟩)
    · exact ENNReal.mul_ne_top (by finiteness) (h1 n)
    · exact ENNReal.mul_ne_top (by finiteness) (ENNReal.mul_ne_top (by finiteness) (ENNReal.mul_ne_top h2 (h1 K)))
  -- the rates
  obtain ⟨t₀, ht₀, ht₀M, ht₀S⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ * M ^ 2 ≤ 1 / 2 ∧ ∀ n ∈ S, t₀ * (n * Ma ^ 2) ≤ 1 / 2 := by
    set D : ℝ := 2 * (1 + M ^ 2 + ∑ n ∈ S, (n : ℝ) * Ma ^ 2) with hD
    have hs : 0 ≤ ∑ n ∈ S, (n : ℝ) * Ma ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have hDpos : 0 < D := by rw [hD]; nlinarith [sq_nonneg M]
    refine ⟨1 / D, by positivity, ?_, fun n hn => ?_⟩
    · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hDpos (by norm_num), hD]; linarith
    · have h1 := Finset.single_le_sum (f := fun n : ℕ => (n : ℝ) * Ma ^ 2) (fun _ _ => by positivity) hn
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hDpos (by norm_num), hD]
      nlinarith [sq_nonneg M]
  refine le_of_small hRfin ht₀ fun t ht htt₀ => ?_
  set T := ENNReal.ofReal t with hT
  have hT0 : T ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  have hTtop : T ≠ ∞ := ENNReal.ofReal_ne_top
  have htM : t * M ^ 2 ≤ 1 / 2 := (mul_le_mul_of_nonneg_right htt₀ (sq_nonneg _)).trans ht₀M
  have htS : ∀ n ∈ S, t * (n * Ma ^ 2) ≤ 1 / 2 := fun n hn =>
    (mul_le_mul_of_nonneg_right htt₀ (by positivity)).trans (ht₀S n hn)
  -- the trial family
  choose D hD1 hD2 hD3 hD4 using fun n : S =>
    Comp.removal (Γ.res S n.1) haL haM hMa0 ht.le (htS n.1 n.2) hw hwe
  obtain ⟨D₀, D₁, hI1, hI2, hI3, hI4⟩ := insertion C₁ (Γ K) hL hM hM0 ht.le htM hw hwe hf (hF.adm₀ t) hF.meas hF.adm
    hF.exp hF.kin (ne_top_of_le_ne_top hk (le_tsum (fun n => (Γ n).kinetic) K))
  have hone : ∀ n : S, ((if n.1 ∈ S then 1 else 0 : ℝ≥0) : ℝ≥0∞) = 1 := fun n => by simp [n.2]
  set nn : ((Σ n : S, Option (Fin n.1)) ⊕ Bool) → ℕ := fun a => match a with
    | .inl p => (remS p.1.1 p.2).card
    | .inr true => ((leftS 1 K)ᶜ).card
    | .inr false => (Finset.univ : Finset (Fin 1 ⊕ Fin K)).card with hnn
  set CC : (a : (Σ n : S, Option (Fin n.1)) ⊕ Bool) → Comp d q s (nn a) := fun a => match a with
    | .inl p => D p.1 p.2
    | .inr true => D₀
    | .inr false => D₁ with hCC
  have hsumA : ∀ g : (k : ℕ) → Comp d q s k → ℝ≥0∞, ∑ a, g (nn a) (CC a)
      = ∑ n : S, ∑ o, g _ (D n o) + (g _ D₀ + g _ D₁) := by
    intro g
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
  have hattach : ∀ g : ℕ → ℝ≥0∞, ∑ n : S, g n.1 = ∑ n ∈ S, g n := fun g => Finset.sum_coe_sort S g
  have key := h.replace_family hw nn CC heM
    (by
      rw [hesum, hsumA fun k C => C.trace, hI1]
      congr 1
      rw [← hattach]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hD1 n, Γ.res_trace, hone, one_mul])
    (by
      intro φ hφ
      have hma : Measurable fun x => ENNReal.ofReal (a x ^ 2) * φ x :=
        ((haL.continuous.measurable.pow_const 2).ennreal_ofReal).mul hφ
      have e1 : expect μ f (fun z => ENNReal.ofReal (α (pos z) ^ 2) * φ (z (Sum.inl 0)).1)
          = ∑ n ∈ S, ∫⁻ x, ENNReal.ofReal (a x ^ 2) * φ x ∂(Γ n).dens := by
        have hH : Measurable fun x : Fin 1 ⊕ Fin K → X d => ENNReal.ofReal (α x ^ 2) * φ (x (Sum.inl 0)) :=
          ((hαm.pow_const 2).ennreal_ofReal).mul (hφ.comp (measurable_pi_apply _))
        rw [← hdens _ hma]
        refine (expect_insert hr hr2 σ₀ (Γ K) hH).trans (lintegral_congr fun x => ?_)
        have hm : Measurable fun Y : Fin K → X d => ENNReal.ofReal (α (atP x Y) ^ 2) :=
          (((measurable_atPα hL hM).comp measurable_prodMk_right).pow_const 2).ennreal_ofReal
        congr 1
        rw [ampA'_sq _ hL hM, ← lintegral_mul_const _ hm]; rfl
      rw [hesum, hsumA fun k C => ∫⁻ x, φ x ∂C.dens, hI2 φ hφ, e1, add_left_comm, add_comm]
      congr 1
      rw [add_comm, Finset.mul_sum, ← hattach, ← hattach fun n => ∫⁻ x, φ x ∂(Γ n).dens, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have := hD2 n φ hφ
      rw [Γ.res_lintegral_dens, Γ.res_lintegral_dens, hone, one_mul, one_mul, add_comm] at this
      exact this)
  rw [hesum, hsumA fun k C => C.energy ħ w] at key
  -- the kinetic energy
  have hkin : (∑ n : S, ∑ o, (D n o).kinetic + (D₀.kinetic + D₁.kinetic)) + T * (X₁ + W)
      ≤ Kin₀ + T * (W + G₁) + T * (T * (R₁ + R₂)) := by
    have h1 : ∑ n : S, ∑ o, (D n o).kinetic + T * (X₁ + W)
        ≤ ∑ n ∈ S, (Γ n).kinetic + T * ∑ n ∈ S, ∫⁻ x, gradSq a x ∂(Γ n).dens + T * (T * R₁) := by
      rw [← hrem, ← hattach fun n => ∑ i, kinOne (Γ.res S n).μ i (fun z => (a (z.2 i).1 : ℂ) * (Γ.res S n).ψ z),
        Finset.mul_sum, ← Finset.sum_add_distrib, hR₁, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← hattach]
      refine Finset.sum_le_sum fun n _ => ?_
      have := hD4 n
      rw [Γ.res_kinetic, Γ.res_lintegral_dens, Γ.res_trace, hone, one_mul, one_mul, one_mul] at this
      exact this
    calc _ = (∑ n : S, ∑ o, (D n o).kinetic + T * (X₁ + W)) + (D₀.kinetic + D₁.kinetic) := by ring
      _ ≤ _ := add_le_add h1 hI4
      _ = Kin₀ + T * ((∑ k, expect μ f (fun z => gradOne α (Sum.inr k) (pos z)))
            + (kinOne μ (Sum.inl 0) (fun z => (α (pos z.2) : ℂ) * f z) + ∑ n ∈ S, ∫⁻ x, gradSq a x ∂(Γ n).dens))
            + T * (T * (R₁ + R₂)) := by rw [hKin₀, hR₂]; ring
      _ = _ := by rw [hgradW, ← hGeq]; ring
  -- the interaction
  have hcost : (∑ n : S, ∑ o, (D n o).cost w + (D₀.cost w + D₁.cost w)) + T * S₁ = cost₀ + T * V₁ := by
    have h1 : 2 * (∑ n : S, ∑ o, (D n o).cost w) + 2 * (T * S₁) = 2 * ∑ n ∈ S, (Γ n).cost w := by
      rw [hS₁, ← hattach, ← hattach fun n => (Γ n).cost w, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have := hD3 n
      simp_rw [Γ.res_ex, Γ.res_cost, hone, one_mul] at this
      exact this
    have h2 : 2 * ((∑ n : S, ∑ o, (D n o).cost w + (D₀.cost w + D₁.cost w)) + T * S₁) = 2 * (cost₀ + T * V₁) := by
      calc _ = (2 * (∑ n : S, ∑ o, (D n o).cost w) + 2 * (T * S₁)) + 2 * (D₀.cost w + D₁.cost w) := by ring
        _ = _ := by rw [h1, hI3, hVeq, hcost₀]; ring
    exact (ENNReal.mul_right_inj (by simp) (by simp)).1 h2
  -- conclusion
  have hEsum : (∑ n ∈ S, (Γ n).energy ħ w + C₁.trace * (Γ K).energy ħ w) = E * Kin₀ + cost₀ := by
    unfold Comp.energy
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hKin₀, hcost₀]; ring
  have hDsum : (∑ n : S, ∑ o, (D n o).energy ħ w + (D₀.energy ħ w + D₁.energy ħ w))
      = E * (∑ n : S, ∑ o, (D n o).kinetic + (D₀.kinetic + D₁.kinetic))
        + (∑ n : S, ∑ o, (D n o).cost w + (D₀.cost w + D₁.cost w)) := by
    unfold Comp.energy
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hEsum, hDsum] at key
  have hfin : E * Kin₀ + cost₀ + E * (T * W) ≠ ∞ := by
    have hE' : E ≠ ∞ := ENNReal.ofReal_ne_top
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hE' hKfin, hcfin⟩,
      ENNReal.mul_ne_top hE' (ENNReal.mul_ne_top hTtop hWfin)⟩
  have final : (E * Kin₀ + cost₀ + E * (T * W)) + T * (E * X₁ + S₁)
      ≤ (E * Kin₀ + cost₀ + E * (T * W)) + T * (E * G₁ + V₁ + T * (E * (R₁ + R₂))) := by
    calc _ = (E * Kin₀ + cost₀) + (E * (T * (X₁ + W)) + T * S₁) := by ring
      _ ≤ _ := add_le_add key le_rfl
      _ = E * ((∑ n : S, ∑ o, (D n o).kinetic + (D₀.kinetic + D₁.kinetic)) + T * (X₁ + W))
          + ((∑ n : S, ∑ o, (D n o).cost w + (D₀.cost w + D₁.cost w)) + T * S₁) := by ring
      _ ≤ E * (Kin₀ + T * (W + G₁) + T * (T * (R₁ + R₂))) + (cost₀ + T * V₁) :=
          add_le_add (mul_le_mul_right hkin E) hcost.le
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right hT0 hTtop).1 ((ENNReal.add_le_add_iff_left hfin).1 final)

end GCOT
