import GCOT.CanBranch
import GCOT.CanPlace

/-!
# Insertion into a copy of the original state with one outgoing particle

Localized by the rate indexed by the label of the outgoing particle, only
the original N variables require an IMS estimate. The energy of the incoming
variable is accounted for separately via the square root of the density.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
set_option maxHeartbeats 1200000

namespace GCOT.CanEx
variable {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {C : Comp d q s N}

variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
  {f : P × (I N → Pt d q) → ℂ} {u : Fin N → (I N → X d) → ℝ} {t M : ℝ} {L : ℝ≥0}

noncomputable def charge (μ : Measure P) [SFinite μ] (f : P × (I N → Pt d q) → ℂ)
    (v : (I N → X d) → ℝ) :=
  (∑ k : Fin N, expect μ f (fun z => gradOne v (Sum.inr k) (pos z))) +
    kinOne μ (Sum.inl 0) (fun z => (v (pos z.2) : ℂ) * f z)

noncomputable def err (d N : ℕ) (M : ℝ) (L : ℝ≥0) (m : ℝ≥0∞) :=
  (N : ℝ≥0∞) * (d * ENNReal.ofReal ((2 * N * M * L) ^ 2) * m)

lemma loc_kin (hf : Measurable f) (hf' : mass μ f ≠ ∞) (hL : ∀ i, LipschitzWith L (u i))
    (hM : ∀ i x, |u i x| ≤ M) (hM0 : 0 ≤ M)
    (ht : 0 ≤ t) (htM : t * (N * M ^ 2) ≤ 1 / 2)
    (hk : ∀ k, kinOne μ (Sum.inr k) f ≠ ∞) :
    (∑ i ∈ host N, kinOne μ i (canBranch f u t none)) + ∑ j, kin μ (canBranch f u t (some j))
      ≤ (∑ k : Fin N, kinOne μ (Sum.inr k) f) + ENNReal.ofReal t * ∑ j, charge μ f (u j) +
        ENNReal.ofReal t * (ENNReal.ofReal t * err d N M L (mass μ f)) := by
  have htM' : t * (Fintype.card (Fin N) * M ^ 2) ≤ 1 / 2 := by simpa using htM
  have h1 (k) := sum_kinOne_smallG_le μ hL hM hM0 ht htM' hf hf' (.inr k) (hk k)
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun k _ => h1 k
  have hx (j) : kinOne μ (.inl 0) (canBranch f u t (some j)) =
      ENNReal.ofReal t * kinOne μ (.inl 0) (fun z => (u j (pos z.2) : ℂ) * f z) := by
    rw [← enorm_ofSqrt ht, ← kinOne_const_mul]
    congr 1
    ext1 z
    simp [canBranch, smallG, mul_assoc]
  have he (j) : kin μ (canBranch f u t (some j)) =
      (∑ k, kinOne μ (.inr k) (canBranch f u t (some j))) +
      ENNReal.ofReal t * kinOne μ (.inl 0) (fun z => (u j (pos z.2) : ℂ) * f z) := by
    unfold kin
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, add_comm, hx]
  simp_rw [he]
  rw [host, sum_leftS_compl, Finset.sum_add_distrib, ← add_assoc,
    Finset.sum_comm (f := fun j k => kinOne μ (.inr k) (canBranch f u t (some j))), ← Finset.sum_add_distrib]
  simp only [Fintype.sum_option] at h2
  refine (add_le_add h2 le_rfl).trans (le_of_eq ?_)
  unfold charge err
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_comm (f := fun j k => expect μ f (fun z => gradOne (u j) (Sum.inr k) (pos z)))]
  ring

def EquivRate (u : Fin N → (I N → X d) → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) j x, u j (x ∘ Equiv.Perm.sumCongr 1 π) = u (π j) x

def Clear (s : Stat) (u : Fin N → (I N → X d) → ℝ) : Prop :=
  s = .fermion → ∃ U : X d → Prop, ∀ j x, u j x ≠ 0 →
    U (x (.inl 0)) ∧ ∀ k, k ≠ j → ¬U (x (.inr k))

def Far (r : ℝ) (u : Fin N → (I N → X d) → ℝ) : Prop :=
  ∀ j x, u j x ≠ 0 → ∀ k, k ≠ j → r ≤ ‖x (.inl 0) - x (.inr k)‖

lemma loc_adm (B : Comp d q s 1) (C : Comp d q s N) (t : ℝ) (hu : EquivRate u) :
    s.Adm (host N) (canBranch (tens B.ψ C.ψ) u t none) ∧
      ∀ j, s.Adm (stay j) (canBranch (tens B.ψ C.ψ) u t (some j)) := by
  cases s with
  | boson => exact ⟨trivial, fun _ => trivial⟩
  | fermion =>
    constructor
    · refine adm_mul_tens _ _ (Or.inr subset_rfl) (G := smallG u t none) fun π σ _ x => ?_
      rw [Subsingleton.elim π 1]
      simp only [smallG, hu σ]
      rw [Equiv.sum_comp σ (fun j => u j x ^ 2)]
    · intro j
      refine adm_mul_tens _ _ (Or.inr (Finset.erase_subset _ _)) (G := smallG u t (some j)) fun π σ hσ x => ?_
      have e : σ j = j := Sum.inr.inj (hσ (.inr j) (Finset.notMem_erase _ _))
      rw [Subsingleton.elim π 1]
      simp only [smallG, hu σ, e]

omit [MeasurableSpace P] in
lemma loc_ne (j : Fin N) (z : P × (I N → Pt d q)) (hz : canBranch f u t (some j) z ≠ 0) :
    u j (pos z.2) ≠ 0 := by
  intro h
  simp [canBranch, smallG, h] at hz

omit [MeasurableSpace P] in
lemma loc_excl (hs : Clear s u) (j : Fin N) (t : ℝ) (f : P × (I N → Pt d q) → ℂ)
    (hs' : s = .fermion) : ∃ U, Excl (group j) (.inl 0) U (canBranch f u t (some j)) := by
  obtain ⟨U, hU⟩ := hs hs'
  refine ⟨fun p => U p.1, fun z hz => ?_⟩
  obtain ⟨hx, hy⟩ := hU j _ (loc_ne _ _ hz)
  refine ⟨hx, ?_⟩
  rintro (k|k) hk hne
  · exact absurd (by rw [Subsingleton.elim k 0]) hne
  · exact hy k (by simpa [group_eq] using hk)

end GCOT.CanEx
