import GCOT.TransferCore
import GCOT.BL

/-!
# The particle exchanges of Theorem C.1

The labels of the two sectors are disjoint. Each exchange acts on a full
particle label (position and spin), leaving the purification parameter fixed.
The position multipliers come from a single tagged test by relabelling.
-/

open MeasureTheory
open scoped NNReal

noncomputable section
namespace GCOT.Swap

variable {d n m q : ℕ} {P : Type} {s : Stat}

/-- One position multiplier per pair of distinguished particles. -/
abbrev Family (d n m : ℕ) := Fin n × Fin m → (Fin n ⊕ Fin m → X d) → ℝ

/-- Exchange one particle from each sector. -/
def exchange (i : Fin n × Fin m) : Equiv.Perm (Fin n ⊕ Fin m) :=
  Equiv.swap (Sum.inl i.1) (Sum.inr i.2)

@[simp] lemma exchange_exchange {Y : Type*} (z : Fin n ⊕ Fin m → Y) (i : Fin n × Fin m) :
    (z ∘ exchange i) ∘ exchange i = z := by
  ext1 k
  simp [exchange]

/-- Relabelling the two sectors permutes the exchange operators. -/
lemma exchange_relabel {Y : Type*} (z : Fin n ⊕ Fin m → Y)
    (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (i : Fin n × Fin m) :
    (z ∘ Equiv.Perm.sumCongr π τ) ∘ exchange i =
      (z ∘ exchange (π i.1, τ i.2)) ∘ Equiv.Perm.sumCongr π τ := by
  ext1 k
  exact congrArg z ((Equiv.Perm.sumCongr π τ).injective.map_swap
    (Sum.inl i.1) (Sum.inr i.2) k)

/-- Covariance of the multipliers under independent relabelling of the sectors. -/
def Equivariant (a : Family d n m) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) i x,
    a i (x ∘ Equiv.Perm.sumCongr π τ) = a (π i.1, τ i.2) x

/-- Antisymmetry of each multiplier in its two distinguished particles. -/
def Odd (a : Family d n m) : Prop := ∀ i x, a i (x ∘ exchange i) = -a i x

/-- One summand of the swap generator. -/
def term (a : Family d n m) (i : Fin n × Fin m) (f : P × (Fin n ⊕ Fin m → Pt d q) → ℂ)
    (z : P × (Fin n ⊕ Fin m → Pt d q)) : ℂ :=
  (a i (pos z.2) : ℂ) * f (z.1, z.2 ∘ exchange i)

/-- The generator K of Theorem C.1. -/
def gen (a : Family d n m) (f : P × (Fin n ⊕ Fin m → Pt d q) → ℂ)
    (z : P × (Fin n ⊕ Fin m → Pt d q)) : ℂ := ∑ i, term a i f z

/-- The prescribed statistics hold separately in the two sectors. -/
def Symm (s : Stat) (f : P × (Fin n ⊕ Fin m → Pt d q) → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) p z,
    f (p, z ∘ Equiv.Perm.sumCongr π τ) = s.sgn π * s.sgn τ * f (p, z)

variable {a : Family d n m} {f : P × (Fin n ⊕ Fin m → Pt d q) → ℂ}

lemma measurable_term [MeasurableSpace P] (ha : ∀ i, BL (a i)) (hf : Measurable f)
    (i : Fin n × Fin m) : Measurable (term a i f) :=
  (Complex.measurable_ofReal.comp ((ha i).continuous.measurable.comp
    (measurable_pos.comp measurable_snd))).mul (measurable_comp_perm hf (exchange i))

lemma measurable_gen [MeasurableSpace P] (ha : ∀ i, BL (a i)) (hf : Measurable f) :
    Measurable (gen a f) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_term ha hf i

lemma symm_tens (C : Comp d q s n) (D : Comp d q s m) : Symm s (tens C.ψ D.ψ) := by
  intro π τ p z
  have hl : (z ∘ Equiv.Perm.sumCongr π τ) ∘ Sum.inl = (z ∘ Sum.inl) ∘ π := by
    ext1 k; simp
  have hr : (z ∘ Equiv.Perm.sumCongr π τ) ∘ Sum.inr = (z ∘ Sum.inr) ∘ τ := by
    ext1 k; simp
  unfold tens
  rw [hl, hr, C.symm, D.symm]
  ring

lemma Symm.term_relabel (hf : Symm s f) (ha : Equivariant a)
    (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (i : Fin n × Fin m)
    (p : P) (z : Fin n ⊕ Fin m → Pt d q) :
    term a i f (p, z ∘ Equiv.Perm.sumCongr π τ) =
      s.sgn π * s.sgn τ * term a (π i.1, τ i.2) f (p, z) := by
  have he : a i (pos (z ∘ Equiv.Perm.sumCongr π τ)) = a (π i.1, τ i.2) (pos z) :=
    ha π τ i (pos z)
  unfold term
  rw [he, exchange_relabel, hf]
  ring

/-- Every summand acquires the same sign and the pair index is permuted. -/
lemma Symm.gen (hf : Symm s f) (ha : Equivariant a) : Symm s (gen a f) := by
  intro π τ p z
  unfold Swap.gen
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.prodCongr π τ) _ _ fun i => hf.term_relabel ha π τ i p z

private lemma Symm.adm_subset (hf : Symm s f) {S : Finset (Fin n ⊕ Fin m)}
    (hS : S ⊆ leftS n m ∨ S ⊆ (leftS n m)ᶜ) : s.Adm S f := by
  cases s with
  | boson => trivial
  | fermion =>
    intro ρ hρ p z
    have hleft : Set.MapsTo ρ (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin m))
        (Set.range Sum.inl) := by
      rintro _ ⟨i, rfl⟩
      rcases hS with hl | hr
      · rcases he : ρ (Sum.inl i) with j | j
        · exact ⟨j, rfl⟩
        · have hr : ρ (Sum.inr j) = Sum.inr j := hρ _ fun h => by simpa using hl h
          rw [← hr] at he
          simpa using ρ.injective he
      · exact ⟨i, (hρ _ fun h => by simpa using hr h).symm⟩
    obtain ⟨⟨π, τ⟩, he⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hleft
    have he' : ρ = Equiv.Perm.sumCongr π τ := he.symm
    rw [he', hf, Equiv.Perm.sign_sumCongr]
    simp [Stat.sgn]

/-- Statistics needed for the two trial states in the variational inequality. -/
lemma Symm.adm (hf : Symm s f) : s.Adm (leftS n m) f ∧ s.Adm (leftS n m)ᶜ f :=
  ⟨hf.adm_subset (Or.inl (Finset.Subset.refl _)), hf.adm_subset (Or.inr (Finset.Subset.refl _))⟩

section tagged

variable (i : Fin n × Fin m) {α : (Fin n ⊕ Fin m → X d) → ℝ}

/-- Move the distinguished pair of a single test to every possible pair. -/
def tagged (α : (Fin n ⊕ Fin m → X d) → ℝ) : Family d n m :=
  fun j x => α (x ∘ Equiv.Perm.sumCongr (Equiv.swap i.1 j.1) (Equiv.swap i.2 j.2))

@[simp] lemma tagged_self (α : (Fin n ⊕ Fin m → X d) → ℝ) : tagged i α i = α := by
  ext x
  unfold tagged
  congr 1
  ext1 k
  cases k <;> simp

lemma tagged_bl (hα : BL α) (j : Fin n × Fin m) : BL (tagged i α j) := by
  let σ := Equiv.Perm.sumCongr (Equiv.swap i.1 j.1) (Equiv.swap i.2 j.2)
  apply hα.comp (h := fun x => x ∘ σ) (L := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).mpr fun k => dist_le_pi_dist x y (σ k)

lemma tagged_odd (h : ∀ x, α (x ∘ exchange i) = -α x) : Odd (tagged i α) := by
  intro j x
  have he := exchange_relabel x (Equiv.swap i.1 j.1) (Equiv.swap i.2 j.2) i
  simp only [Equiv.swap_apply_left, Prod.mk.eta] at he
  unfold tagged
  rw [← he, h]

lemma tagged_equivariant
    (h : ∀ (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)),
      π i.1 = i.1 → τ i.2 = i.2 → ∀ x, α (x ∘ Equiv.Perm.sumCongr π τ) = α x) :
    Equivariant (tagged i α) := by
  intro π τ j x
  let π' := Equiv.swap i.1 (π j.1) * π * Equiv.swap i.1 j.1
  let τ' := Equiv.swap i.2 (τ j.2) * τ * Equiv.swap i.2 j.2
  have hπ : π' i.1 = i.1 := by simp [π']
  have hτ : τ' i.2 = i.2 := by simp [τ']
  unfold tagged
  refine Eq.trans ?_ (h π' τ' hπ hτ _)
  congr 1
  ext1 k
  cases k <;> simp [π', τ']

end tagged
end GCOT.Swap
end
