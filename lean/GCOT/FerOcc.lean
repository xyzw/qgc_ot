import GCOT.OrbOcc

/-!
# The strongly quantum limit for fermions: the number of particles

Part (ii) of `thm:fer_limit`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace GCOT

variable {d q : ℕ} {c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞} {ρ : Measure (X d)}

/-- `Γ` has the density `ρ` and the smallest possible kinetic energy. -/
structure KinMin (ρ : Measure (X d)) (Γ : GC d q .fermion) : Prop where
  tot : Γ.tot = 1
  dens : Γ.dens = ρ
  kin : Γ.kinetic = T0 d q .fermion ρ

/-- `Γ` is a minimizer in the definition of `F^ħ(ρ)`. -/
structure IsOpt (ħ : ℝ) (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) (ρ : Measure (X d)) (Γ : GC d q .fermion) : Prop where
  tot : Γ.tot = 1
  dens : Γ.dens = ρ
  opt : Γ.energyE ħ c = universalE d q .fermion ħ c ρ

/-- The limit of a family of minimizers, along a subsequence. -/
theorem fer_subseq (hρ : ρ univ ≠ ∞) (hcm : ∀ n, Measurable (c n)) (hT : T0 d q .fermion ρ ≠ ∞) (hm : m0 d q .fermion c ρ ≠ ∞)
    {Γ : ℝ → GC d q .fermion} (hΓ : ∀ ħ, 0 < ħ → IsOpt ħ c ρ (Γ ħ)) {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ Γ' : GC d q .fermion, (∀ n, Comp.Lim (fun k => Γ (h (φ k)) n) (Γ' n)) ∧ KinMin ρ Γ' ∧
      Γ'.costE c = m0 d q .fermion c ρ ∧ ∀ n, Tendsto (fun k => (Γ (h (φ k)) n).trace) atTop (𝓝 (Γ' n).trace) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hh.eventually_ge_atTop 1)
  have h1 : ∀ k, 1 ≤ h (k + k₀) := fun k => hk₀ _ (Nat.le_add_left _ _)
  have hO := fun k => hΓ _ (zero_lt_one.trans_le (h1 k))
  have hs : Tendsto (fun k : ℕ => k + k₀) atTop atTop := tendsto_add_atTop_nat k₀
  obtain ⟨φ, hφ, Γ', a1, a2, a3, a4, a5⟩ := strong_limit hρ hcm (tight_fermion hρ) hT hm (hh.comp hs) (fun k => (hO k).tot) (fun k => (hO k).dens)
    fun k => (hO k).opt
  refine ⟨fun k => φ k + k₀, hs.comp hφ.tendsto_atTop, Γ', a1, ⟨a2, a3, a4⟩, a5, fun n => ?_⟩
  have hT1 : T0 d q .fermion ρ + m0 d q .fermion c ρ ≠ ∞ := ENNReal.add_ne_top.2 ⟨hT, hm⟩
  have hB : ∀ k, (Γ (h (φ k + k₀)) n).Bdd ρ (T0 d q .fermion ρ + m0 d q .fermion c ρ) := fun k => by
    refine GC.bdd (hO _).tot (hO _).dens ?_ n
    refine (excess_le (c := c) hT (hO (φ k)).tot (hO _).dens (zero_lt_one.trans_le (h1 (φ k))).ne' (a := m0 d q .fermion c ρ) ?_).2.trans ?_
    · rw [(hO _).opt]; exact universalE_le_m0 _
    · gcongr
      refine ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' ?_)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (h1 _))
  have := (a1 n).ex hρ hT1 hB (F := 1) measurable_one ENNReal.one_ne_top (fun _ => le_rfl)
  simpa only [Comp.trace_eq_ex] using this

/-- **The strongly quantum limit for fermions** (`thm:fer_limit` (ii)), the lower bound on the number of particles. Assume that the states of
smallest kinetic energy all have the same one-particle density matrix `γ₀`, and that the orbitals `φ_a`, `a ∈ K`, are eigenfunctions of
`γ₀` with the eigenvalue `1`. Then the probability to have less than `card K` particles tends to zero. -/
theorem fer_limit_lower (hρ : ρ univ ≠ ∞) (hcm : ∀ n, Measurable (c n)) (hT : T0 d q .fermion ρ ≠ ∞) (hm : m0 d q .fermion c ρ ≠ ∞)
    {K : Type*} [Fintype K] {φ : K → Pt d q → ℂ} (hφ : Orth φ)
    (huniq : ∀ Γ₀ : GC d q .fermion, KinMin ρ Γ₀ → ∀ a, Γ₀.occ (φ a) = 1)
    {Γ : ℝ → GC d q .fermion} (hΓ : ∀ ħ, 0 < ħ → IsOpt ħ c ρ (Γ ħ)) :
    Tendsto (fun ħ => ∑ n ∈ Finset.range (Fintype.card K), (Γ ħ n).trace) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun h hh => ?_
  obtain ⟨ψ, -, Γ', -, b1, -, b2⟩ := fer_subseq hρ hcm hT hm hΓ hh
  refine ⟨ψ, ?_⟩
  have h1 := tendsto_finsetSum (Finset.range (Fintype.card K)) fun n _ => b2 n
  rwa [Finset.sum_eq_zero fun n hn => GC.trace_zero_of_lt hφ b1.tot (huniq Γ' b1) (Finset.mem_range.1 hn)] at h1

/-- **The strongly quantum limit for fermions** (`thm:fer_limit` (ii)), the upper bound on the number of particles. Assume that the orbitals
`φ_a`, `a ∈ K`, carry the one-particle density matrix `γ₀`: we have `∑_a ⟨φ_a, γ₀ φ_a⟩ = Tr γ₀`. Then the probability to have more than `card K`
particles tends to zero. -/
theorem fer_limit_upper (hρ : ρ univ ≠ ∞) (hcm : ∀ n, Measurable (c n)) (hT : T0 d q .fermion ρ ≠ ∞) (hm : m0 d q .fermion c ρ ≠ ∞)
    {K : Type*} [Fintype K] {φ : K → Pt d q → ℂ} (hφ : Orth φ)
    (huniq : ∀ Γ₀ : GC d q .fermion, KinMin ρ Γ₀ → ∑ a, Γ₀.occ (φ a) = ρ univ)
    {Γ : ℝ → GC d q .fermion} (hΓ : ∀ ħ, 0 < ħ → IsOpt ħ c ρ (Γ ħ)) :
    Tendsto (fun ħ => ∑' n, if Fintype.card K < n then (Γ ħ n).trace else 0) atTop (𝓝 0) := by
  set N := Fintype.card K with hN
  have hsplit : ∀ Γ : GC d q .fermion, Γ.tot = ∑ n ∈ Finset.range (N + 1), (Γ n).trace + ∑' n, if N < n then (Γ n).trace else 0 := fun Γ => by
    have e1 : ∑ n ∈ Finset.range (N + 1), (Γ n).trace = ∑' n, if n < N + 1 then (Γ n).trace else 0 := by
      rw [tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => ite_eq_right fun h => hn (Finset.mem_range.2 h)]
      exact Finset.sum_congr rfl fun n hn => (ite_eq_left (Finset.mem_range.1 hn)).symm
    rw [e1, ← tsum_add]
    refine tsum_congr fun n => ?_
    by_cases h : N < n
    · rw [ite_eq_right (by omega), ite_eq_left h, zero_add]
    · rw [ite_eq_left (by omega), ite_eq_right h, add_zero]
  refine tendsto_of_subseq_tendsto fun h hh => ?_
  obtain ⟨ψ, hψ, Γ', -, b1, -, b2⟩ := fer_subseq hρ hcm hT hm hΓ hh
  refine ⟨ψ, ?_⟩
  have h1 := tendsto_finsetSum (Finset.range (N + 1)) fun n _ => b2 n
  have h2 : ∑ n ∈ Finset.range (N + 1), (Γ' n).trace = 1 := by
    have h3 := hsplit Γ'
    have h4 : (∑' n, if N < n then (Γ' n).trace else 0) = 0 := by
      refine (tsum_congr fun n => ?_).trans tsum_zero
      split_ifs with hn
      · exact GC.trace_zero_of_gt hφ (by rw [b1.dens]; exact hρ) (by rw [huniq Γ' b1, b1.dens]) hn
      · rfl
    rw [b1.tot, h4, add_zero] at h3; exact h3.symm
  rw [h2] at h1
  have h5 : Tendsto (fun k => 1 - ∑ n ∈ Finset.range (N + 1), (Γ (h (ψ k)) n).trace) atTop (𝓝 (1 - 1)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl ENNReal.one_ne_top)
  rw [tsub_self] at h5
  refine h5.congr' ?_
  filter_upwards [(hh.comp hψ).eventually_gt_atTop 0] with k hk
  have h6 := hsplit (Γ (h (ψ k)))
  have hk' : 0 < h (ψ k) := hk
  rw [(hΓ _ hk').tot] at h6
  rw [h6]
  refine ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
  rw [h6]; exact le_self_add

/-- The one-particle density matrix of the states with the smallest kinetic energy is unique. It is determined by its diagonal matrix
elements. -/
def UniqueKin (ρ : Measure (X d)) (q : ℕ) : Prop :=
  ∀ Γ₀ Γ₁ : GC d q .fermion, KinMin ρ Γ₀ → KinMin ρ Γ₁ → ∀ φ : Pt d q → ℂ, Measurable φ → ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂(ptMeas d q) = 1 →
    Γ₀.occ φ = Γ₁.occ φ

/-- **The strongly quantum limit for fermions** (`thm:fer_limit` (ii)). Let the minimizer `γ₀` of the kinetic energy be unique, and let `Γ₀` be a
state with this density matrix. The orbitals `φ_a`, `a < k₁`, are eigenfunctions of `γ₀` with the eigenvalue `1`, and the orbitals `χ_a`,
`a < k`, with `k = k₁ + k₂`, span the range of `γ₀`. Then the number of particles is between `k₁` and `k₁ + k₂` in the limit. -/
theorem fer_limit_number (hρ : ρ univ ≠ ∞) (hcm : ∀ n, Measurable (c n)) (hT : T0 d q .fermion ρ ≠ ∞) (hm : m0 d q .fermion c ρ ≠ ∞)
    (huniq : UniqueKin ρ q) {Γ₀ : GC d q .fermion} (h₀ : KinMin ρ Γ₀) {k₁ k : ℕ} {φ : Fin k₁ → Pt d q → ℂ} (hφ : Orth φ)
    (hφ1 : ∀ a, Γ₀.occ (φ a) = 1) {χ : Fin k → Pt d q → ℂ} (hχ : Orth χ) (hχ1 : ∑ a, Γ₀.occ (χ a) = ρ univ)
    {Γ : ℝ → GC d q .fermion} (hΓ : ∀ ħ, 0 < ħ → IsOpt ħ c ρ (Γ ħ)) :
    Tendsto (fun ħ => ∑ n ∈ Finset.range k₁, (Γ ħ n).trace + ∑' n, if k < n then (Γ ħ n).trace else 0) atTop (𝓝 0) := by
  have h1 := fer_limit_lower hρ hcm hT hm hφ (fun Γ₁ h a => by rw [huniq Γ₁ Γ₀ h h₀ _ (hφ.meas a) (hφ.unit a), hφ1 a]) hΓ
  have h2 := fer_limit_upper hρ hcm hT hm hχ (fun Γ₁ h => by
    rw [← hχ1]; exact Finset.sum_congr rfl fun a _ => huniq Γ₁ Γ₀ h h₀ _ (hχ.meas a) (hχ.unit a)) hΓ
  simp only [Fintype.card_fin] at h1 h2
  have := h1.add h2
  rwa [add_zero] at this

end GCOT
