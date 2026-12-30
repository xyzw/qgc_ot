import GCOT.TripleUpper
import GCOT.TripleVariance
import GCOT.TripleTransform
import GCOT.TripleIntegrated

/-!
# Comparing the two sides of the stationary equation
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace GCOT.Triple

open Linear

variable {s : Stat} {Γ : GC 3 1 s} {ħ : ℝ} {w : X 3 → ℝ≥0∞}
    {n m N : ℕ} {B : Set (X 3)} {ψ χ : X 3 → ℝ}


def mass₃ (Γ : GC 3 1 s) (B : Set (X 3)) (i : Fin (n+2)) (k : Fin (n+1)) (j : Fin (m+1)) :=
  expect ((Γ (n+2)).μ.prod (Γ (m+1)).μ) (tens (Γ (n+2)).ψ (Γ (m+1)).ψ)
    ((Swap.tripleSet B (i,j) (i.succAbove k)).indicator 1)

def shared (Γ : GC 3 1 s) (B : Set (X 3)) (i : Fin (n+2)) (k : Fin (n+1)) (j : Fin (m+1)) :=
  ∫⁻ p, ∫⁻ v, ‖overlap (f Γ i k) (g Γ j) p v‖ₑ ^ 2
    ∂Measure.prod (Γ.dens.restrict B) (Γ.dens.restrict B) ∂(μA Γ n).prod (μD Γ m)

def variation (Γ : GC 3 1 s) (B : Set (X 3)) (i : Fin (n+2)) (k : Fin (n+1)) (j : Fin (m+1)) :=
  ∫⁻ p, ∫⁻ v, ‖overlap (f Γ i k) (g Γ j) p v.1 - overlap (f Γ i k) (g Γ j) p v.2‖ₑ ^ 2
    ∂(Measure.prod (Γ.dens.restrict B) (Γ.dens.restrict B)).prod
      (Measure.prod (Γ.dens.restrict B) (Γ.dens.restrict B)) ∂(μA Γ n).prod (μD Γ m)

theorem mass₃_fin (i : Fin (n+2)) (k : Fin (n+1)) (j : Fin (m+1)) :
    mass₃ Γ B i k j ≠ ∞ := by
  refine ne_top_of_le_ne_top (Swap.tens_mass_ne_top (Γ (n+2)) (Γ (m+1))) (lintegral_mono fun z => ?_)
  exact mul_le_of_le_one_left bot_le (by
    rw [triple_indicator]
    simp only [indicator]
    split_ifs <;> simp)

lemma select_triple (hB : MeasurableSet B) (hs : ∀ n ∈ Γ.supp, n ≤ N)
    (hp : 0 < Γ.orderedPairs B) (hd : 0 < Γ.dens B) :
    ∃ n m, ∃ (i : Fin (n+2)) (k : Fin (n+1)) (j : Fin (m+1)), n+2 ≤ N ∧ m+1 ≤ N ∧
      Γ.orderedPairs B * Γ.dens B / (N + 1 : ℝ≥0∞)^5 ≤ mass₃ Γ B i k j := by
  obtain ⟨n,hn,m,hm,⟨i,j⟩,k,hk,hH⟩ := exists_triple hB hs hp hd
  match n, m with
  | 0, _ => exact Fin.elim0 i
  | 1, _ => exact (hk (Subsingleton.elim _ _)).elim
  | _+2, 0 => exact Fin.elim0 j
  | n+2, m+1 =>
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (show k ≠ i from hk)
    refine ⟨n,m,i,l,j,hs _ hn,hs _ hm,?_⟩
    simpa only [mass₃, expect, triple_indicator] using hH

set_option maxHeartbeats 550000 in
theorem compare_triple (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w Γ.dens Γ.dens ≠ ∞)
    (hB : MeasurableSet B) (hp : ∀ᵐ x ∂volume.restrict B, Γ.sqrtD x ≠ 0)
    {t : Tests ((Γ.dens.restrict B).real univ) N} (ht : Realizes (ν := Γ.dens.restrict B) t B w t.γ ψ χ) {L : ℝ≥0} (hl : LipschitzWith L (test3 ψ χ))
    (i : Fin (n+2)) (k : Fin (n+1)) (j : Fin (m+1)) (hn : n+2 ≤ N) (hm : m+1 ≤ N)
    (hT : (∫⁻ x in B, Γ.theta x) ≠ ∞)
    (hS : shared Γ B i k j ≠ ∞) (hV : variation Γ B i k j ≠ ∞) :
    gain ((Γ.dens.restrict B).real univ) (2*t.c*t.D) * (shared Γ B i k j).toReal ≤
      ħ^2 * (2 * ((2:ℝ)*N) * 3 * (L:ℝ) * √(∫⁻ x in B, Γ.theta x).toReal * √(mass₃ Γ B i k j).toReal) +
      loss ((Γ.dens.restrict B).real univ) (2*t.c*t.D) (√(kernelBoundSq t)) * (variation Γ B i k j).toReal := by
  have : IsFiniteMeasure Γ.dens := ⟨h.dens_fin.lt_top⟩
  have hk : i.succAbove k ≠ (i,j).1 := Fin.succAbove_ne _ _
  obtain ⟨hψ,hχ⟩ := bl_tests ht
  have hint := Swap.triple_potential_integrable h hħ hw hwe hD (i,j) (i.succAbove k) hk hψ hχ
  obtain ⟨hF,heq⟩ := transform_potential Γ i k j h.dens_fin hB hp ht.ψ_support ht.χ_support hint
  have hu := potential_upper h hħ hw hwe hD hB ht hl hn hm (i,j) (i.succAbove k) hk hT
  rw [heq] at hu
  have hd : 2 * t.c * t.D ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero t.hc.ne') t.hD
  let K := fun p : A Γ n × D Γ m => kernel ψ χ (fun z x y => Swap.delta w (i,j) (joint Γ i k j p z x y))
  have hobs := measurable_overlap (f := f Γ i k) (g := g Γ j)
    (measurable_f Γ i k) (measurable_g Γ j)
  refine le_trans (integrated_bound (μ := (μA Γ n).prod (μD Γ m)) (ν := Γ.dens.restrict B)
    (S := shared Γ B i k j) (V := variation Γ B i k j) (K := K) (h := overlap (f Γ i k) (g Γ j))
    (C := √(kernelBoundSq t)) rfl (t.hc.trans_le t.hcm) hd ?_ ?_ hobs hF rfl hS rfl hV)
    (add_le_add_left hu _)
  · intro p z
    unfold K
    rw [delta_joint]
    obtain ⟨_,hv,he⟩ := field_estimate ht hw (fun l => (p.1.2.1 l).1)
      (fun l => (p.2.2.1 l).1) (by omega) hm
    obtain ⟨hlp,hb⟩ := kernel_estimate ht hw hv he z
    exact ⟨hlp,Real.sqrt_le_sqrt hb⟩
  · intro p
    unfold K
    rw [delta_joint]
    obtain ⟨hv',hv,he⟩ := field_estimate ht hw (fun l => (p.1.2.1 l).1)
      (fun l => (p.2.2.1 l).1) (by omega) hm
    exact kernel_average ht hw hv' hv he

end GCOT.Triple
end
