import GCOT.ExcKin
import GCOT.ExcTransfer
import GCOT.PotMin
import GCOT.Coherent
import GCOT.FisherId

/-!
# Products of one-particle states with disjoint supports

If `r₁, ..., r_n` are normalized one-particle functions with disjoint supports, the symmetrized or anti-symmetrized product
`r₁ ⊗ ... ⊗ r_n` has the density `∑ r_j²`, the interaction energy `∑_{i<j} D_w(r_i², r_j²)`, without exchange term, and a
kinetic energy at most `∑ ∫ |∇r_j|²` (`exists_disjProd`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q K : ℕ} {s : Stat}

/-! ### One particle -/

lemma oneComp_kinetic {r : X d → ℝ} (hr : Measurable r) (hr2 : ∫⁻ x, ‖r x‖ₑ ^ 2 ≠ ∞) (σ₀ : Fin q) :
    (oneComp s hr hr2 σ₀).kinetic = weiz r := by
  unfold Comp.kinetic kin weiz
  rw [Fin.sum_univ_one]
  unfold kinOne
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold Flow.energy
  congr 1; ext1 k
  unfold Flow.quot Flow.incr
  congr 1
  set v := step k • coord c with hv
  have hrv : Measurable fun x => r (x + v) := hr.comp (measurable_id.add_const v)
  set F : Pt d q → ℝ≥0∞ := fun p => if p.2 = σ₀ then ‖r (p.1 + v) - r p.1‖ₑ ^ 2 else 0 with hF
  have hFm : Measurable F := Measurable.ite (measurable_snd (measurableSet_singleton σ₀))
    (((hrv.sub hr).eNorm.pow_const 2).comp measurable_fst) measurable_const
  have h := lintegral_one hFm
  have e : ∑ σ, ∫⁻ x, F (x, σ) = ∫⁻ x, ‖r (x + v) - r x‖ₑ ^ 2 := by
    rw [Finset.sum_eq_single σ₀]
    · simp [hF]
    · intro σ _ hσ; simp [hF, hσ]
    · simp
  rw [e] at h
  refine Eq.trans (lintegral_congr fun z => ?_) h
  show ‖(if (moveOne 0 v z.2 0).2 = σ₀ then (r (moveOne 0 v z.2 0).1 : ℂ) else 0)
    - (if (z.2 0).2 = σ₀ then (r (z.2 0).1 : ℂ) else 0)‖ₑ ^ 2 = F (z.2 0)
  have e1 : moveOne (0 : Fin 1) v z.2 0 = ((z.2 0).1 + v, (z.2 0).2) := by rw [moveOne_apply]; simp [Pt.shift]
  rw [e1, hF]
  by_cases hσ : (z.2 0).2 = σ₀
  · simp only [hσ, ite_true]
    rw [← Complex.ofReal_sub, enorm_ofReal']
  · simp [hσ]

/-! ### Cleaning the support -/

/-- If the density vanishes on `U`, we may assume that the wave function vanishes when a particle is in `U`. -/
lemma Comp.clean {n : ℕ} (C : Comp d q s n) {U : Set (X d)} (hU : MeasurableSet U) (h : C.dens U = 0) :
    ∃ C' : Comp d q s n, C'.law = C.law ∧ C'.kinetic = C.kinetic ∧ ∀ z, C'.ψ z ≠ 0 → ∀ k, (z.2 k).1 ∉ U := by
  classical
  set E : Set (C.Ω × (Fin n → Pt d q)) := {z | ∀ k, (z.2 k).1 ∉ U} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋂ k, (fun z : C.Ω × (Fin n → Pt d q) => (z.2 k).1) ⁻¹' Uᶜ := by ext z; simp [hE]
    rw [this]
    exact MeasurableSet.iInter fun k => (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)) hU.compl
  have hae : E.indicator C.ψ =ᵐ[C.μ.prod (confMeas d q (Fin n))] C.ψ := by
    have h1 := Measure.quasiMeasurePreserving_snd (μ := C.μ) (ν := confMeas d q (Fin n)) |>.ae (C.amp_zero hU h)
    filter_upwards [h1, C.ψ_zero] with z h2 h3
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have : ∃ k, (z.2 k).1 ∈ U := by simpa [hE] using hz
      exact (h3 (h2 this)).symm
  refine ⟨{ C with
    ψ := E.indicator C.ψ
    meas := C.meas.indicator hEm
    symm := ?_
    fin := ?_ }, ?_, ?_, ?_⟩
  · intro π ω z
    have hiff : ((ω, z ∘ π) ∈ E) ↔ ((ω, z) ∈ E) := by
      constructor
      · intro h1 k; simpa using h1 (π.symm k)
      · intro h1 k; exact h1 (π k)
    by_cases hz : (ω, z) ∈ E
    · rw [indicator_of_mem hz, indicator_of_mem (hiff.2 hz)]; exact C.symm π ω z
    · rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz (hiff.1 h)), mul_zero]
  · unfold mass
    rw [lintegral_congr_ae (g := fun z => ‖C.ψ z‖ₑ ^ 2) (by filter_upwards [hae] with z hz; rw [hz])]
    exact C.fin
  · show ((C.μ.prod (confMeas d q (Fin n))).withDensity fun z => ‖E.indicator C.ψ z‖ₑ ^ 2).map Prod.snd = C.law
    unfold Comp.law
    congr 1
    exact withDensity_congr_ae (by filter_upwards [hae] with z hz; rw [hz])
  · show kin C.μ (E.indicator C.ψ) = kin C.μ C.ψ
    unfold kin kinOne
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => Flow.energy_congr_ae _ hae
  · intro z hz
    have : z ∈ E := by
      by_contra h1
      exact hz (indicator_of_notMem h1 _)
    exact this

/-! ### Adding a particle in an empty region -/

lemma Comp.cost_zero_one (C : Comp d q s 1) {w : X d → ℝ≥0∞} : C.cost w = 0 := by
  unfold Comp.cost Comp.ex expect; simp

theorem add_disjoint (C₁ : Comp d q s 1) (C : Comp d q s K) {U : Set (X d)} (hU : MeasurableSet U)
    (h1 : C₁.dens Uᶜ = 0) (h2 : C.dens U = 0) :
    ∃ D : Comp d q s (K + 1), D.trace = C₁.trace * C.trace ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂D.dens = C.trace * ∫⁻ x, φ x ∂C₁.dens + C₁.trace * ∫⁻ x, φ x ∂C.dens) ∧
      (∀ w : X d → ℝ≥0∞, Measurable w → (∀ x, w (-x) = w x) →
        D.cost w = C₁.trace * C.cost w + dirD w C₁.dens C.dens) ∧
      D.kinetic ≤ C₁.kinetic * C.trace + C₁.trace * C.kinetic := by
  classical
  obtain ⟨A, a1, a2, a3⟩ := C₁.clean hU.compl h1
  obtain ⟨B, b1, b2, b3⟩ := C.clean hU h2
  have eA : A.trace = C₁.trace := by rw [A.trace_eq_law, C₁.trace_eq_law, a1]
  have eB : B.trace = C.trace := by rw [B.trace_eq_law, C.trace_eq_law, b1]
  have dA : A.dens = C₁.dens := by unfold Comp.dens; rw [a1]
  have dB : B.dens = C.dens := by unfold Comp.dens; rw [b1]
  -- the wave function
  set α : (Fin 1 ⊕ Fin K → X d) → ℝ := fun x => if x (Sum.inl 0) ∈ U ∧ ∀ k, x (Sum.inr k) ∉ U then 1 else 0 with hα
  have hαm : Measurable α := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have : {x : Fin 1 ⊕ Fin K → X d | x (Sum.inl 0) ∈ U ∧ ∀ k, x (Sum.inr k) ∉ U}
        = (fun x => x (Sum.inl 0)) ⁻¹' U ∩ ⋂ k, (fun x => x (Sum.inr k)) ⁻¹' Uᶜ := by ext x; simp
    rw [this]
    exact ((measurable_pi_apply (Sum.inl 0 : Fin 1 ⊕ Fin K)) hU).inter
      (MeasurableSet.iInter fun k => (measurable_pi_apply (Sum.inr k : Fin 1 ⊕ Fin K)) hU.compl)
  have hαf : (fun z : (A.Ω × B.Ω) × (Fin 1 ⊕ Fin K → Pt d q) => (α (pos z.2) : ℂ) * tens A.ψ B.ψ z) = tens A.ψ B.ψ := by
    ext1 z
    by_cases hz : tens A.ψ B.ψ z = 0
    · rw [hz, mul_zero]
    · have h3 := left_ne_zero_of_mul hz
      have h4 := right_ne_zero_of_mul hz
      have h5 := a3 _ h3 0
      have h6 := b3 _ h4
      have : α (pos z.2) = 1 := by
        simp only [hα]
        rw [ite_eq_left]
        exact ⟨by simpa using h5, fun k => h6 k⟩
      rw [this]; simp
  have hF : ∃ F, InsF A B α F := by
    cases s with
    | boson => exact ⟨_, insF_boson A B hαm⟩
    | fermion =>
      refine ⟨_, insF_fermion A B hαm (fun σ x => ?_) (U := fun x => x ∈ U) fun x hx => ?_⟩
      · simp only [hα]
        congr 1
        refine propext (and_congr Iff.rfl ⟨fun h k => ?_, fun h k => ?_⟩)
        · simpa using h (σ.symm k)
        · exact h (σ k)
      · by_contra h3
        exact hx (ite_eq_right h3)
  obtain ⟨F, hF⟩ := hF
  have hexp := hF.exp
  have hkin := hF.kin
  rw [hαf] at hexp hkin
  have hmass : mass (A.μ.prod B.μ) F = C₁.trace * C.trace := by
    rw [mass_eq_expect, hexp 1 measurable_one fun _ _ => rfl, ← mass_eq_expect, mass_tens, eA, eB]
  obtain ⟨D, d1, d2, d3, d4⟩ := exists_comp s (A.μ.prod B.μ) Finset.univ hF.meas
    (by rw [hmass]; exact ENNReal.mul_ne_top C₁.trace_ne_top C.trace_ne_top) hF.adm
  have hcard : (Finset.univ : Finset (Fin 1 ⊕ Fin K)).card = K + 1 := by simp [add_comm]
  have main : ∃ D : Comp d q s (Finset.univ : Finset (Fin 1 ⊕ Fin K)).card, D.trace = C₁.trace * C.trace ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂D.dens = C.trace * ∫⁻ x, φ x ∂C₁.dens + C₁.trace * ∫⁻ x, φ x ∂C.dens) ∧
      (∀ w : X d → ℝ≥0∞, Measurable w → (∀ x, w (-x) = w x) →
        D.cost w = C₁.trace * C.cost w + dirD w C₁.dens C.dens) ∧
      D.kinetic ≤ C₁.kinetic * C.trace + C₁.trace * C.kinetic := by
    refine ⟨D, d1.trans hmass, fun φ hφ => ?_, fun w hw hwe => ?_, ?_⟩
    · rw [d2 φ hφ, hexp _ (measurable_oneSum hφ _) (fun π z => oneSum_univ_comp φ π z), expect_tens_oneSum A B hφ, eA, eB, dA, dB]
    · have h3 : 2 * D.cost w = 2 * (C₁.trace * C.cost w + dirD w C₁.dens C.dens) := by
        rw [d3 w hw hwe, hexp _ (measurable_pairSum hw _) (fun π z => pairSum_comp w (S := Finset.univ) (π := π)
          (fun i => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩) z)]
        have e1 : (pairSum w Finset.univ : (Fin 1 ⊕ Fin K → Pt d q) → ℝ≥0∞)
            = fun z => pairSum w Finset.univ (z ∘ Sum.inr) + 2 * mutInt w 0 z := by
          ext1 z
          rw [pairSum_insert_inl hwe]
          congr 1
          exact pairSum_leftS_compl w z
        have hm1 : Measurable fun z : Fin 1 ⊕ Fin K → Pt d q => pairSum w Finset.univ (z ∘ Sum.inr) :=
          (measurable_pairSum hw _).comp (by fun_prop)
        rw [e1, expect_add _ (measurable_tens A.meas B.meas) hm1, expect_tens_right A B (measurable_pairSum hw _),
          expect_const_mul _ (by norm_num)]
        have e2 : expect (A.μ.prod B.μ) (tens A.ψ B.ψ) (mutInt w 0) = dirD w A.dens B.dens := by
          have h4 := expect_tens_cross A B (H := fun p => w (p.1 - p.2)) (hw.comp (measurable_fst.sub measurable_snd))
          simp only [Fin.sum_univ_one] at h4
          exact h4
        rw [e2, dA, dB, eA, ← B.two_mul_cost hw hwe]
        have e3 : B.cost w = C.cost w := by
          unfold Comp.cost
          rw [← B.lintegral_law (Comp.measurable_cost hw), ← C.lintegral_law (Comp.measurable_cost hw), b1]
        rw [e3]; ring
      exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h3
    · refine d4.trans ?_
      refine hkin.trans (le_of_eq ?_)
      rw [kin_tens _ _ A.meas B.meas]
      show A.kinetic * B.trace + A.trace * B.kinetic = _
      rw [a2, b2, eA, eB]
  exact hcard ▸ main

/-! ### The product of several particles -/

/-- **Disjoint products**: the component `r₁ ⊗ ... ⊗ r_n`, symmetrized or anti-symmetrized, with all the spins equal to
`σ₀`, for normalized functions `r_j` which live in disjoint sets `U_j`. -/
theorem exists_disjProd (s : Stat) (σ₀ : Fin q) : ∀ (n : ℕ) (r : Fin n → X d → ℝ) (U : Fin n → Set (X d)),
    (∀ j, Measurable (r j)) → (∀ j, ∫⁻ x, ‖r j x‖ₑ ^ 2 = 1) → (∀ j, MeasurableSet (U j)) →
    (∀ j x, x ∉ U j → r j x = 0) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    ∃ C : Comp d q s n, C.trace = 1 ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂C.dens = ∑ j, ∫⁻ x, φ x * ‖r j x‖ₑ ^ 2) ∧
      (∀ w : X d → ℝ≥0∞, Measurable w → (∀ x, w (-x) = w x) →
        C.cost w = ∑ i, ∑ j ∈ Finset.Ioi i, ∫⁻ x, (∫⁻ y, w (x - y) * ‖r j y‖ₑ ^ 2) * ‖r i x‖ₑ ^ 2) ∧
      C.kinetic ≤ ∑ j, weiz (r j) := by
  intro n
  induction n with
  | zero =>
    intro r U _ _ _ _ _
    have h1 : (vacC d q s).trace = 1 := vacC_trace
    refine ⟨vacC d q s, h1, fun φ _ => ?_, fun w _ _ => ?_, ?_⟩
    · unfold Comp.dens; simp
    · unfold Comp.cost Comp.ex expect; simp
    · unfold Comp.kinetic kin; simp
  | succ n ih =>
    intro r U hm h1 hU h0 hdis
    obtain ⟨C, c1, c2, c3, c4⟩ := ih (fun j => r j.succ) (fun j => U j.succ) (fun j => hm _) (fun j => h1 _) (fun j => hU _)
      (fun j => h0 _) (fun i j hij => hdis _ _ fun h => hij (Fin.succ_injective _ h))
    have hfin : ∫⁻ x, ‖r 0 x‖ₑ ^ 2 ≠ ∞ := by rw [h1]; simp
    set C₁ := oneComp s (hm 0) hfin σ₀ with hC₁
    have t1 : C₁.trace = 1 := by rw [oneComp_trace, h1]
    have dn : ∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂C₁.dens = ∫⁻ x, φ x * ‖r 0 x‖ₑ ^ 2 := fun φ hφ =>
      oneComp_dens (hm 0) hfin σ₀ hφ
    have z1 : C₁.dens (U 0)ᶜ = 0 := by
      rw [← lintegral_indicator_one (hU 0).compl, dn _ (measurable_one.indicator (hU 0).compl)]
      rw [lintegral_congr (g := fun _ => 0) fun x => ?_, lintegral_zero]
      by_cases hx : x ∈ U 0
      · rw [indicator_of_notMem (by simpa using hx), zero_mul]
      · rw [h0 0 x hx]; simp
    have z2 : C.dens (U 0) = 0 := by
      rw [← lintegral_indicator_one (hU 0), c2 _ (measurable_one.indicator (hU 0))]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [lintegral_congr (g := fun _ => 0) fun x => ?_, lintegral_zero]
      by_cases hx : x ∈ U 0
      · have : x ∉ U j.succ := fun h2 => Set.disjoint_left.1 (hdis 0 j.succ (Fin.succ_ne_zero j).symm) hx h2
        rw [h0 _ x this]; simp
      · rw [indicator_of_notMem hx, zero_mul]
    obtain ⟨D, d1, d2, d3, d4⟩ := add_disjoint C₁ C (hU 0) z1 z2
    refine ⟨D, by rw [d1, t1, c1, one_mul], fun φ hφ => ?_, fun w hw hwe => ?_, ?_⟩
    · rw [d2 φ hφ, c1, t1, one_mul, one_mul, dn φ hφ, c2 φ hφ, Fin.sum_univ_succ]
    · rw [d3 w hw hwe, t1, one_mul, c3 w hw hwe, Fin.sum_univ_succ, add_comm]
      congr 1
      · unfold dirD
        have hin : ∀ x, ∫⁻ y, w (x - y) ∂C.dens = ∑ j : Fin n, ∫⁻ y, w (x - y) * ‖r j.succ y‖ₑ ^ 2 := fun x =>
          c2 _ (hw.comp (measurable_const.sub measurable_id))
        have hm2 : ∀ j : Fin n, Measurable fun x => ∫⁻ y, w (x - y) * ‖r j.succ y‖ₑ ^ 2 := fun j =>
          Measurable.lintegral_prod_right' (f := fun p : X d × X d => w (p.1 - p.2) * ‖r j.succ p.2‖ₑ ^ 2)
            ((hw.comp (measurable_fst.sub measurable_snd)).mul (((hm _).eNorm.pow_const 2).comp measurable_snd))
        simp only [hin]
        rw [dn _ (Finset.measurable_fun_sum _ fun j _ => hm2 j)]
        simp only [Finset.sum_mul]
        rw [lintegral_finsetSum _ fun j _ => (hm2 j).fun_mul ((hm 0).eNorm.pow_const 2), Fin.Ioi_zero_eq_map, Finset.sum_map]
        rfl
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.Ioi_succ, Finset.sum_map]; rfl
    · refine d4.trans ?_
      rw [c1, t1, mul_one, one_mul, oneComp_kinetic, Fin.sum_univ_succ]
      gcongr

end GCOT
