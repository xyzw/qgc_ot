import GCOT.TripleDelta

/-!
# Uniform L² bounds for the kernel of the three-particle test
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace GCOT.Triple

open Linear

private lemma sub_sq {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {a b : Y → ℝ}
    {u v : ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (ha' : (∫ x, a x ^ 2 ∂μ) ≤ u) (hb' : (∫ x, b x ^ 2 ∂μ) ≤ v) :
    (∫ x, (a x - b x)^2 ∂μ) ≤ 2*(u+v) := by
  calc
    _ ≤ ∫ x, 2 * (a x ^ 2 + b x ^ 2) ∂μ :=
      integral_mono (ha.sub hb).integrable_sq
        ((ha.integrable_sq.add hb.integrable_sq).const_mul 2)
        (fun x => by change (a x - b x)^2 ≤ 2 * (a x ^ 2 + b x ^ 2)
                     nlinarith [sq_nonneg (a x + b x)])
    _ ≤ _ := by
      rw [integral_const_mul, integral_add ha.integrable_sq hb.integrable_sq]
      gcongr

variable {n m N : ℕ} {ν : Measure (X 3)} [IsFiniteMeasure ν] {B : Set (X 3)}
    {w : X 3 → ℝ≥0∞} {ψ χ : X 3 → ℝ} {γ : ℝ} {t : Tests (ν.real univ) N}

def fieldBound {M : ℝ} (t : Tests M N) := 2 * ((Linear.M N * t.ω)^2 + (Linear.M N * t.ω)^2)

def kernelBoundSq {M : ℝ} (t : Tests M N) :=
  (2 * t.p ^ 2)^2 * (4 * (2 * (t.ω ^ 2 + fieldBound t)) * M)

lemma field_estimate (ht : Realizes t B w γ ψ χ) (hw : Measurable w)
    (a : Fin n → X 3) (b : Fin m → X 3) (hn : n+1 ≤ N) (hm : m+1 ≤ N) :
    Measurable (field w a b) ∧ MemLp (field w a b) 2 ν ∧
      (∫ x, (field w a b x)^2 ∂ν) ≤ fieldBound t := by
  obtain ⟨h₁,e₁⟩ := ht.row_estimate hw hn a
  obtain ⟨h₂,e₂⟩ := ht.row_estimate hw hm b
  refine ⟨by unfold field; fun_prop, h₁.sub h₂, ?_⟩
  exact sub_sq h₁ h₂ ((Real.sqrt_le_iff.mp e₁).2) ((Real.sqrt_le_iff.mp e₂).2)

omit [IsFiniteMeasure ν] in
lemma test_bound (ht : Realizes t B w γ ψ χ) (z x y : X 3) :
    |(ψ x * χ y - χ x * ψ y) * ψ z| ≤ 2 * t.p^2 := by
  rw [abs_mul]
  refine (mul_le_mul ((abs_sub _ _).trans (add_le_add ?_ ?_)) (ht.ψ_bound z)
    (abs_nonneg _) (by linarith [t.hp] : 0 ≤ t.p * 1 + 1 * t.p)).trans_eq (by ring)
  · rw [abs_mul,abs_of_nonneg (ht.χ_bound y).1]
    exact mul_le_mul (ht.ψ_bound _) (ht.χ_bound y).2 (ht.χ_bound y).1 t.hp.le
  · rw [abs_mul,abs_of_nonneg (ht.χ_bound x).1]
    exact mul_le_mul (ht.χ_bound x).2 (ht.ψ_bound _) (abs_nonneg _) zero_le_one

lemma kernel_estimate (ht : Realizes t B w γ ψ χ) (hw : Measurable w)
    {V : X 3 → ℝ} (hv : MemLp V 2 ν) (he : (∫ x, V x^2 ∂ν) ≤ fieldBound t) (z : X 3) :
    MemLp (fun u => kernel ψ χ (diff w V) (z,u)) 2 (ν.prod ν) ∧
    (∫ u, (kernel ψ χ (diff w V) (z,u))^2 ∂ν.prod ν) ≤ kernelBoundSq t := by
  let a := fun x => (w (x-z)).toReal + V x
  let R := 2 * (t.ω^2 + fieldBound t)
  obtain ⟨h₁,e₁⟩ := ht.single_row_estimate hw z
  have ha : MemLp a 2 ν := h₁.add hv
  have he' : (∫ x, a x^2 ∂ν) ≤ R := by
    have ht' : (∫ x, (-V) x ^ 2 ∂ν) ≤ fieldBound t := by simpa using he
    simpa only [Pi.neg_apply,sub_neg_eq_add,a] using sub_sq h₁ hv.neg e₁ ht'
  have hb : (∫ u, (a u.1 - a u.2)^2 ∂ν.prod ν) ≤ 4 * R * ν.real univ := by
    have he₁ : (∫ u, a u.1^2 ∂ν.prod ν) ≤ R * ν.real univ := by
      rw [integral_prod _ (ha.integrable_sq.comp_fst ν)]
      simp only [integral_const, smul_eq_mul, integral_const_mul]
      rw [mul_comm R]; gcongr
    have he₂ : (∫ u, a u.2^2 ∂ν.prod ν) ≤ R * ν.real univ := by
      rw [integral_prod_symm _ (ha.integrable_sq.comp_snd ν)]
      simp only [integral_const, smul_eq_mul, integral_const_mul]
      rw [mul_comm R]; gcongr
    exact (sub_sq (ha.comp_fst ν) (ha.comp_snd ν) he₁ he₂).trans_eq (by ring)
  let b := fun u : X 3 × X 3 => (ψ u.1 * χ u.2 - χ u.1 * ψ u.2) * ψ z
  have hmψ := ht.ψ_lip.continuous.measurable
  have hmχ := ht.χ_lip.continuous.measurable
  have hm : Measurable b := by unfold b; fun_prop
  have hl : MemLp b ∞ (ν.prod ν) := memLp_top_of_bound hm.aestronglyMeasurable _
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact test_bound ht _ _ _)
  have hsub := (ha.comp_fst ν).sub (ha.comp_snd ν)
  have hk : MemLp (fun u => kernel ψ χ (diff w V) (z,u)) 2 (ν.prod ν) := hl.mul hsub
  refine ⟨hk, ?_⟩
  calc
    _ ≤ ∫ u, (2 * t.p^2)^2 * (a u.1 - a u.2)^2 ∂ν.prod ν := by
      refine integral_mono hk.integrable_sq (hsub.integrable_sq.const_mul _) fun u => ?_
      change (b u * (a u.1 - a u.2))^2 ≤ _
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
        ((test_bound ht z u.1 u.2).trans (le_abs_self _))) (sq_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

end GCOT.Triple
end
