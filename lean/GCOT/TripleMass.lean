import GCOT.LinearExcess
import GCOT.Tensor

/-!
# Selecting three particle labels inside B

Select a sector and an ordered pair in the first copy, then a sector and a
single particle in the second. Each of these five choices loses a factor
of at most N + 1. Independence gives the product of the selected masses.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GCOT.Triple

variable {s : Stat} {Γ : GC 3 1 s} {n m N : ℕ} {B : Set (X 3)}

private lemma pick {ι : Type} {S : Finset ι} {f : ι → ℝ≥0∞}
    (h : 0 < ∑ i ∈ S, f i) (hc : S.card ≤ N + 1) :
    ∃ i ∈ S, 0 < f i ∧ (∑ j ∈ S, f j) ≤ (N + 1 : ℝ≥0∞) * f i := by
  have hne : S.Nonempty := by
    by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at h
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image f hne
  have hu := Finset.sum_le_card_nsmul S f (f i) hmax
  rw [nsmul_eq_mul] at hu
  refine ⟨i,hi,?_,hu.trans (mul_le_mul_left ?_ _)⟩
  · by_contra! hz
    rw [nonpos_iff_eq_zero.mp hz, mul_zero] at hu
    exact h.not_ge hu
  · exact_mod_cast hc

private lemma pick_sector {F : ℕ → ℝ≥0∞} (hs : ∀ n ∈ Γ.supp, n ≤ N)
    (h : 0 < Γ.exN B F) :
    ∃ n ∈ Γ.supp, 0 < (Γ n).ex (fun z => F (numIn B z)) ∧
      Γ.exN B F ≤ (N + 1 : ℝ≥0∞) * (Γ n).ex (fun z => F (numIn B z)) := by
  let f := fun n => (Γ n).ex (fun z => F (numIn B z))
  have hz (n : ℕ) (hn : n ∉ Γ.supp) : f n = 0 := by
    have ht : (Γ n).trace = 0 := not_ne_iff.mp hn
    unfold f Comp.ex expect
    rw [← lintegral_zero (μ := (Γ n).μ.prod (confMeas 3 1 (Fin n)))]
    refine lintegral_congr_ae ?_
    filter_upwards [(Γ n).ψ_of_trace_zero ht] with z hψ
    simp [hψ]
  have he : Γ.exN B F = ∑ n ∈ Finset.range (N+1), f n :=
    tsum_eq_sum fun n hn => hz n fun hn' => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (hs n hn')))
  rw [he] at h
  obtain ⟨n,_,hp,hu⟩ := pick h (N := N) (by simp)
  exact ⟨n, by_contra fun hn => hp.ne' (hz n hn), hp, he.le.trans hu⟩

private lemma pair_count (B : Set (X 3)) (z : Fin n → Pt 3 1) :
    ((numIn B z * (numIn B z - 1) : ℕ) : ℝ≥0∞) =
    ∑ i, ∑ j ∈ Finset.univ.erase i, B.indicator (1 : X 3 → ℝ≥0∞) (z i).1 *
      B.indicator 1 (z j).1 := by
  classical
  rw [Nat.cast_mul, numIn_cast, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (z i).1 ∈ B
  · have hm : i ∈ Finset.univ.filter (fun j => (z j).1 ∈ B) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    simp only [indicator_of_mem hi, Pi.one_apply, one_mul]
    unfold numIn
    rw [← Finset.card_erase_of_mem hm, ← Finset.filter_erase, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (z j).1 ∈ B <;> simp [hj]
  · simp [hi]

private lemma pick_pair (hB : MeasurableSet B) (hs : ∀ n ∈ Γ.supp, n ≤ N)
    (hp : 0 < Γ.orderedPairs B) :
    ∃ n ∈ Γ.supp, ∃ i k : Fin n, k ≠ i ∧
      Γ.orderedPairs B ≤ (N + 1 : ℝ≥0∞)^3 *
        ∫⁻ z, B.indicator (1 : X 3 → ℝ≥0∞) (z i).1 * B.indicator 1 (z k).1 ∂(Γ n).law := by
  unfold GC.orderedPairs at hp
  obtain ⟨n,hn,hp',hb⟩ := pick_sector hs hp
  have hm (i : Fin n) : Measurable (fun z : Fin n → Pt 3 1 =>
      B.indicator (1 : X 3 → ℝ≥0∞) (z i).1) :=
    (measurable_one.indicator hB).comp (measurable_fst.comp (measurable_pi_apply i))
  have hrow (i : Fin n) : Measurable (fun z : Fin n → Pt 3 1 =>
      ∑ k ∈ Finset.univ.erase i, B.indicator (1 : X 3 → ℝ≥0∞) (z i).1 * B.indicator 1 (z k).1) :=
    Finset.measurable_fun_sum _ fun k _ => (hm i).mul (hm k)
  simp_rw [pair_count, ← (Γ n).lintegral_law (Finset.measurable_fun_sum _ fun i _ => hrow i),
    lintegral_finsetSum _ (fun i _ => hrow i)] at hp' hb
  have hn' : (Finset.univ : Finset (Fin n)).card ≤ N + 1 := by
    simpa using (hs n hn).trans (Nat.le_succ N)
  obtain ⟨i,_,hi,hu⟩ := pick hp' hn'
  rw [lintegral_finsetSum _ (fun k _ => (hm i).fun_mul (hm k))] at hi hu
  obtain ⟨k,hk,_,hv⟩ := pick hi ((Finset.card_le_card (Finset.erase_subset _ _)).trans hn')
  refine ⟨n,hn,i,k,(Finset.mem_erase.mp hk).1,?_⟩
  refine (hb.trans (mul_le_mul_right (hu.trans (mul_le_mul_right hv _)) _)).trans_eq ?_
  ring

private lemma pick_single (hB : MeasurableSet B) (hs : ∀ n ∈ Γ.supp, n ≤ N)
    (hd : 0 < Γ.dens B) :
    ∃ m ∈ Γ.supp, ∃ j : Fin m, Γ.dens B ≤ (N + 1 : ℝ≥0∞)^2 *
      ∫⁻ z, B.indicator (1 : X 3 → ℝ≥0∞) (z j).1 ∂(Γ m).law := by
  rw [← Γ.exN_id hB] at hd ⊢
  obtain ⟨m,hm,hp,hb⟩ := pick_sector hs hd
  have hmeas (j : Fin m) : Measurable (fun z : Fin m → Pt 3 1 =>
      B.indicator (fun _ => (1 : ℝ≥0∞)) (z j).1) :=
    (measurable_const.indicator hB).comp (measurable_fst.comp (measurable_pi_apply j))
  simp_rw [numIn_cast, ← (Γ m).lintegral_law (Finset.measurable_fun_sum _ fun j _ => hmeas j),
    lintegral_finsetSum _ (fun j _ => hmeas j)] at hp hb
  obtain ⟨j,_,_,hu⟩ := pick hp (N := N) (by simpa using (hs m hm).trans (Nat.le_succ N))
  refine ⟨m,hm,j,(hb.trans (mul_le_mul_right hu _)).trans_eq ?_⟩
  rw [sq, mul_assoc]; rfl

/-- A choice of two sectors and three labels with a quantitative lower
bound on the mass where all three positions belong to B. -/
theorem exists_triple (hB : MeasurableSet B) (hs : ∀ n ∈ Γ.supp, n ≤ N)
    (hp : 0 < Γ.orderedPairs B) (hd : 0 < Γ.dens B) :
    ∃ n ∈ Γ.supp, ∃ m ∈ Γ.supp, ∃ (i : Fin n × Fin m) (k : Fin n), k ≠ i.1 ∧
      Γ.orderedPairs B * Γ.dens B / (N + 1 : ℝ≥0∞)^5 ≤
        ∫⁻ z, B.indicator (1 : X 3 → ℝ≥0∞) (z.2 (Sum.inl i.1)).1 *
          B.indicator 1 (z.2 (Sum.inr i.2)).1 * B.indicator 1 (z.2 (Sum.inl k)).1 *
          ‖tens (Γ n).ψ (Γ m).ψ z‖ₑ ^ 2
            ∂((Γ n).μ.prod (Γ m).μ).prod (confMeas 3 1 (Fin n ⊕ Fin m)) := by
  obtain ⟨n,hn,i,k,hki,hu⟩ := pick_pair hB hs hp
  obtain ⟨m,hm,j,hv⟩ := pick_single hB hs hd
  refine ⟨n,hn,m,hm,(i,j),k,hki,?_⟩
  let b := B.indicator (1 : X 3 → ℝ≥0∞)
  have hb : Measurable b := measurable_one.indicator hB
  let F := fun z : Fin n ⊕ Fin m → Pt 3 1 =>
    b (z (Sum.inl i)).1 * b (z (Sum.inr j)).1 * b (z (Sum.inl k)).1
  have hF : Measurable F := by unfold F; fun_prop
  have he : expect ((Γ n).μ.prod (Γ m).μ) (tens (Γ n).ψ (Γ m).ψ) F =
      (∫⁻ x, b (x i).1 * b (x k).1 ∂(Γ n).law) * ∫⁻ y, b (y j).1 ∂(Γ m).law := by
    rw [expect_tens (Γ n) (Γ m) hF]
    have h₁ : Measurable (fun x : Fin n → Pt 3 1 => b (x i).1 * b (x k).1) := by fun_prop
    have h₂ : Measurable (fun y : Fin m → Pt 3 1 => b (y j).1) := by fun_prop
    rw [← lintegral_mul_const _ h₁]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul _ h₂]
    exact lintegral_congr fun y => mul_right_comm _ _ _
  apply (ENNReal.div_le_iff (by positivity) (by finiteness)).mpr
  refine (mul_le_mul' hu hv).trans_eq ?_
  change _ = expect ((Γ n).μ.prod (Γ m).μ) (tens (Γ n).ψ (Γ m).ψ) F * _
  rw [he]
  unfold b
  ring

end GCOT.Triple
