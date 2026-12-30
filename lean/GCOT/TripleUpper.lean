import GCOT.TripleSector
import GCOT.TripleCurrent
import GCOT.TripleAverage

/-!
# Estimating the interaction of one marked triple by stationarity
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace GCOT.Triple
open Swap Linear

variable {s : Stat} {Γ : GC 3 1 s} {ħ : ℝ} {w : X 3 → ℝ≥0∞}
    {n m N : ℕ} {B : Set (X 3)} {ψ χ : X 3 → ℝ}
    {ν : Measure (X 3)} {γ : ℝ} {t : Tests (ν.real univ) N}

lemma bl_tests (ht : Realizes t B w γ ψ χ) : BL ψ ∧ BL χ :=
  ⟨⟨⟨_,ht.ψ_lip⟩, t.p, ht.ψ_bound⟩, ⟨_,ht.χ_lip⟩, 1,
    fun x => (abs_of_nonneg (ht.χ_bound x).1).trans_le (ht.χ_bound x).2⟩

/-- It suffices to choose a Lipschitz constant on three positions. -/
def test3 (ψ χ : X 3 → ℝ) :=
  triple ((0 : Fin 2), (0 : Fin 1)) 1 ψ χ

lemma test3_lip {L : ℝ≥0} (hl : LipschitzWith L (test3 ψ χ))
    (i : Fin n × Fin m) (k : Fin n) : LipschitzWith L (triple i k ψ χ) := by
  let e : Fin 2 ⊕ Fin 1 → Fin n ⊕ Fin m :=
    Sum.elim (fun j => if j = 0 then .inl i.1 else .inl k) (fun _ => .inr i.2)
  have he : LipschitzWith 1 (fun x : Fin n ⊕ Fin m → X 3 => x ∘ e) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist x y (e j)
  have h := hl.comp he
  rw [mul_one] at h
  have eq : (test3 ψ χ) ∘ (fun x : Fin n ⊕ Fin m → X 3 => x ∘ e) = triple i k ψ χ := by
    funext x
    simp [test3, triple, e]
  rw [eq] at h
  exact h

local notation "μ₀" => Measure.prod (Comp.μ (Γ n)) (Comp.μ (Γ m))
local notation "u₀" => tens (Comp.ψ (Γ n)) (Comp.ψ (Γ m))

theorem potential_upper (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w Γ.dens Γ.dens ≠ ∞)
    (hB : MeasurableSet B) (ht : Realizes t B w γ ψ χ) {L : ℝ≥0}
    (hl : LipschitzWith L (test3 ψ χ)) (hn : n ≤ N) (hm : m ≤ N)
    (i : Fin n × Fin m) (k : Fin n) (hk : k ≠ i.1)
    (hT : (∫⁻ x in B, Γ.theta x) ≠ ∞) :
    |∫ z, potential w i (triple i k ψ χ) u₀ z ∂(μ₀).prod (confMeas 3 1 (Fin n ⊕ Fin m))| ≤
      ħ^2 * (2 * ((2:ℝ)*N) * 3 * (L:ℝ) * √(∫⁻ x in B, Γ.theta x).toReal *
        √(expect μ₀ u₀ ((tripleSet B i k).indicator 1)).toReal) := by
  obtain ⟨hψ,hχ⟩ := bl_tests ht
  have hu : Regular μ₀ u₀ := ⟨measurable_tens (Γ n).meas (Γ m).meas,
    tens_mass_ne_top (Γ n) (Γ m), tens_kin_ne_top h hħ n m⟩
  have hp := triple_potential_integrable h hħ hw hwe hD i k hk hψ hχ
  have hzero := (h.exc_swaps_triple hħ hw hwe hD i k hk hψ hχ).2
  have hcur := current_integrable μ₀ (tagged_bl i (triple_bl i k hψ hχ)) hu.meas hu.sq hu.kin i
  rw [tagged_self] at hcur
  rw [integral_add hp (hcur.const_mul _), integral_const_mul] at hzero
  rw [eq_neg_of_add_eq_zero_left hzero,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (triple_current_le μ₀ hu i k hk hB ht.ψ_support ht.χ_support (test3_lip hl i k)
    Γ.measurable_sqrtD hT (G_tens_le h hħ hB)).trans ?_
  have hn' : ((n+m : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : n+m ≤ 2*N)
  gcongr

end GCOT.Triple
end
