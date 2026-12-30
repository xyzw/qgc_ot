import GCOT.Orb
import GCOT.Strong

/-!
# Occupation numbers

`Γ.occ φ` is the average number of particles in the orbital `φ`, that is, the diagonal matrix element `⟨φ, γ φ⟩` of the one-particle
density matrix `γ` of `Γ`. For fermions we show that the orbitals with `⟨φ, γ φ⟩ = 1` are occupied almost surely, and that there are at most
as many particles as orbitals carrying `γ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-- The average number of particles in the orbital `φ`. -/
noncomputable def Comp.occ (φ : Pt d q → ℂ) : {n : ℕ} → Comp d q s n → ℝ≥0∞
  | 0, _ => 0
  | m + 1, C => ∑ i, ∫⁻ y, ‖ann (ptMeas d q) φ i C.ψ y‖ₑ ^ 2 ∂(cfgM (ptMeas d q) C.μ m)

/-- The average number of particles in the orbital `φ`. It is `⟨φ, γ φ⟩` with `γ` the one-particle density matrix of `Γ`. -/
noncomputable def GC.occ (φ : Pt d q → ℂ) (Γ : GC d q s) : ℝ≥0∞ := ∑' n, (Γ n).occ φ

/-- Orthonormal families of orbitals. -/
structure Orth {K : Type*} (φ : K → Pt d q → ℂ) : Prop where
  meas : ∀ a, Measurable (φ a)
  unit : ∀ a, ∫⁻ p, ‖φ a p‖ₑ ^ 2 ∂(ptMeas d q) = 1
  orth : ∀ a b, a ≠ b → ∫ p, conj (φ a p) * φ b p ∂(ptMeas d q) = 0

lemma Comp.antisym {n : ℕ} (C : Comp d q .fermion n) (i j : Fin n) (hij : i ≠ j) (ω : C.Ω) (z : Fin n → Pt d q) :
    C.ψ (ω, z ∘ Equiv.swap i j) = - C.ψ (ω, z) := by
  rw [C.symm]; simp [Stat.sgn, Equiv.Perm.sign_swap hij]

/-- An orbital is occupied by at most one fermion. -/
lemma Comp.occ_le {n : ℕ} (C : Comp d q .fermion n) {φ : Pt d q → ℂ} (hφ : Measurable φ) (hφ2 : ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂(ptMeas d q) = 1) :
    C.occ φ ≤ C.trace := by
  cases n with
  | zero => exact zero_le
  | succ m => exact pauli_orb (ptMeas d q) C.μ hφ hφ2 C.meas C.fin C.antisym

/-- The number of particles in orthonormal orbitals is at most the number of particles. -/
lemma Comp.sum_occ_le {K : Type*} [Fintype K] {φ : K → Pt d q → ℂ} (hφ : Orth φ) {n : ℕ} (C : Comp d q s n) :
    ∑ a, C.occ (φ a) ≤ n * C.trace := by
  cases n with
  | zero => exact le_of_eq (by simp [Comp.occ])
  | succ m =>
    unfold Comp.occ
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ => (bessel_orb (ptMeas d q) C.μ hφ.meas hφ.unit hφ.orth i C.meas C.fin).1).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

lemma Comp.sum_occ_le_card {K : Type*} [Fintype K] {φ : K → Pt d q → ℂ} (hφ : Orth φ) {n : ℕ} (C : Comp d q .fermion n) :
    ∑ a, C.occ (φ a) ≤ Fintype.card K * C.trace := by
  refine (Finset.sum_le_sum fun a _ => C.occ_le (hφ.meas a) (hφ.unit a)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Equality in a sum of inequalities. -/
lemma eq_of_tsum_le {ι : Type*} {a b : ι → ℝ≥0∞} (hab : ∀ n, a n ≤ b n) (ha : ∑' n, a n ≠ ∞) (h : ∑' n, b n ≤ ∑' n, a n) (n : ι) : a n = b n := by
  refine le_antisymm (hab n) ?_
  by_contra hn
  exact absurd h (not_le.2 (ENNReal.tsum_lt_tsum ha hab (not_le.1 hn)))

/-- **The orbitals with occupation number one are occupied almost surely**, so that there are at least `card K` particles. -/
theorem GC.trace_zero_of_lt {K : Type*} [Fintype K] {φ : K → Pt d q → ℂ} (hφ : Orth φ) {Γ : GC d q .fermion} (ht : Γ.tot = 1)
    (h : ∀ a, Γ.occ (φ a) = 1) {n : ℕ} (hn : n < Fintype.card K) : (Γ n).trace = 0 := by
  have h1 : ∀ a, (Γ n).occ (φ a) = (Γ n).trace := fun a =>
    eq_of_tsum_le (fun n => (Γ n).occ_le (hφ.meas a) (hφ.unit a)) (by change Γ.occ (φ a) ≠ ∞; rw [h a]; exact ENNReal.one_ne_top)
      (by change Γ.tot ≤ Γ.occ (φ a); rw [h a, ht]) n
  have h2 := (Γ n).sum_occ_le hφ
  simp_rw [h1] at h2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  by_contra h0
  have h3 := (ENNReal.mul_le_mul_iff_left h0 (Γ n).trace_ne_top).1 h2
  exact absurd (Nat.cast_le.1 h3) (not_le.2 hn)

/-- **There are at most as many particles as orbitals carrying the density matrix.** -/
theorem GC.trace_zero_of_gt {K : Type*} [Fintype K] {φ : K → Pt d q → ℂ} (hφ : Orth φ) {Γ : GC d q .fermion} (hρ : Γ.dens univ ≠ ∞)
    (h : ∑ a, Γ.occ (φ a) = Γ.dens univ) {n : ℕ} (hn : Fintype.card K < n) : (Γ n).trace = 0 := by
  have h0 : ∑' n, ∑ a, (Γ n).occ (φ a) = ∑ a, Γ.occ (φ a) := Summable.tsum_finsetSum fun a _ => CompleteLattice.summable
  have h1 : ∑ a, (Γ n).occ (φ a) = n * (Γ n).trace :=
    eq_of_tsum_le (fun n => (Γ n).sum_occ_le hφ) (by rw [h0, h]; exact hρ) (by rw [h0, h, Γ.dens_univ]) n
  have h2 := (Γ n).sum_occ_le_card hφ
  rw [h1] at h2
  by_contra h0
  have h3 := (ENNReal.mul_le_mul_iff_left h0 (Γ n).trace_ne_top).1 h2
  exact absurd (Nat.cast_le.1 h3) (not_le.2 hn)

end GCOT
