import GCOT.SwapEnergy

/-!
# The gradient term in the Euler–Lagrange equation of Theorem C.1

Adding the two product rules with opposite multipliers cancels the term
containing both wave-function derivatives. Relabelling shows that the two
kinetic pairings agree for an odd swap.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace GCOT.Swap

variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ] {d q : ℕ}

section product

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : (ι → X d) → ℝ}
    {f g : P × (ι → Pt d q) → ℂ}

/-- The current contracted with the gradient of α in all particle positions. -/
def current (α : (ι → X d) → ℝ) (f g : P × (ι → Pt d q) → ℂ)
    (z : P × (ι → Pt d q)) : ℝ :=
  ∑ i, ∑ c : Fin d, lineDeriv ℝ α (pos z.2) (dirP i c) *
    (inner ℝ (g z) ((shift μ q i c).deriv f z) - inner ℝ (f z) ((shift μ q i c).deriv g z))

private lemma deriv_pair_integrable (i : ι) (c : Fin d) (hf : (shift μ q i c).Reg f)
    (hg : (shift μ q i c).Reg g) :
    Integrable (fun z => inner ℝ ((shift μ q i c).deriv f z) ((shift μ q i c).deriv g z))
      (μ.prod (confMeas d q ι)) := by
  simpa only [ENNReal.toReal_one, one_mul] using weighted_integrable
    (ν := μ.prod (confMeas d q ι)) (O := fun _ => 1) measurable_const
    (Flow.measurable_deriv (τ := shift μ q i c) f) (Flow.measurable_deriv (τ := shift μ q i c) g)
    (by simpa only [one_mul, hf.lintegral_deriv] using hf.en)
    (by simpa only [one_mul, hg.lintegral_deriv] using hg.en)

/-- Apply the product rule to both entries before integrating. -/
lemma current_integral (hα : BL α)
    (hf : ∀ i c, (shift μ q i c).Reg f) (hg : ∀ i c, (shift μ q i c).Reg g) :
    Integrable (current μ α f g) (μ.prod (confMeas d q ι)) ∧
    (∫ z, current μ α f g z ∂μ.prod (confMeas d q ι)) =
      kinCross μ f (fun z => α (pos z.2) • g z) +
      kinCross μ g (fun z => -α (pos z.2) • f z) := by
  have hn : BL (fun x => -α x) := by simpa using hα.const_mul (-1)
  let v := fun z : P × (ι → Pt d q) => α (pos z.2) • g z
  let w := fun z : P × (ι → Pt d q) => -α (pos z.2) • f z
  let H := fun i (c : Fin d) (z : P × (ι → Pt d q)) =>
    lineDeriv ℝ α (pos z.2) (dirP i c) *
      (inner ℝ (g z) ((shift μ q i c).deriv f z) - inner ℝ (f z) ((shift μ q i c).deriv g z))
  have hi (i : ι) (c : Fin d) : Integrable (H i c) (μ.prod (confMeas d q ι)) ∧
      (∫ z, H i c z ∂μ.prod (confMeas d q ι)) =
        (∫ z, inner ℝ ((shift μ q i c).deriv f z) ((shift μ q i c).deriv v z)
          ∂μ.prod (confMeas d q ι)) +
        (∫ z, inner ℝ ((shift μ q i c).deriv g z) ((shift μ q i c).deriv w z)
          ∂μ.prod (confMeas d q ι)) := by
    have hv : (shift μ q i c).Reg v := hα.reg μ i c (hg i c)
    have hw : (shift μ q i c).Reg w := hn.reg μ i c (hf i c)
    have h₁ := deriv_pair_integrable μ i c (hf i c) hv
    have h₂ := deriv_pair_integrable μ i c (hg i c) hw
    have he : H i c =ᵐ[μ.prod (confMeas d q ι)] fun z =>
        inner ℝ ((shift μ q i c).deriv f z) ((shift μ q i c).deriv v z) +
        inner ℝ ((shift μ q i c).deriv g z) ((shift μ q i c).deriv w z) := by
      filter_upwards [hα.hasDerivAt (q := q) μ i c,
        (hg i c).deriv_smul (G := fun z => α (pos z.2)) hv,
        (hf i c).deriv_smul (G := fun z => -α (pos z.2)) hw] with z hz h₃ h₄
      unfold H v w
      rw [h₃ _ hz, h₄ _ hz.neg, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm _ (g z), real_inner_comm _ (f z),
        real_inner_comm ((shift μ q i c).deriv g z) ((shift μ q i c).deriv f z)]
      ring
    exact ⟨(h₁.add h₂).congr he.symm, (integral_congr_ae he).trans (integral_add h₁ h₂)⟩
  have hs (i : ι) : Integrable (fun z => ∑ c, H i c z) (μ.prod (confMeas d q ι)) :=
    integrable_finsetSum _ fun c _ => (hi i c).1
  refine ⟨integrable_finsetSum _ fun i _ => hs i, ?_⟩
  unfold current kinCross
  rw [integral_finsetSum _ (fun i _ => hs i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun c _ => (hi i c).1), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => (hi i c).2

end product

variable {n m : ℕ} {a : Family d n m} {f : P × (Fin n ⊕ Fin m → Pt d q) → ℂ}

/-- Absolute integrability of the current for a tagged exchange. -/
lemma current_integrable (ha : ∀ i, BL (a i)) (hf : Measurable f)
    (hm : mass μ f ≠ ∞) (hk : kin μ f ≠ ∞) (i : Fin n × Fin m) :
    Integrable (current μ (a i) f (fun z => f (z.1, z.2 ∘ exchange i)))
      (μ.prod (confMeas d q (Fin n ⊕ Fin m))) := by
  have hu : Regular μ f := ⟨hf, hm, hk⟩
  exact (current_integral μ (ha i) hu.reg (hu.perm (exchange i)).reg).1

/-- The kinetic part of the single-pair equation in Step 3 of Theorem C.1. -/
theorem tagged_kinetic (ha : ∀ i, BL (a i)) (ho : Odd a) (hf : Measurable f)
    (hm : mass μ f ≠ ∞) (hk : kin μ f ≠ ∞) (i : Fin n × Fin m) :
    2 * kinCross μ f (term a i f) =
      ∫ z, current μ (a i) f (fun z => f (z.1, z.2 ∘ exchange i)) z
        ∂μ.prod (confMeas d q (Fin n ⊕ Fin m)) := by
  have hu : Regular μ f := ⟨hf, hm, hk⟩
  have hv := hu.term ha i
  have he : (fun z : P × (Fin n ⊕ Fin m → Pt d q) => term a i f (z.1, z.2 ∘ exchange i)) =
      fun z => -a i (pos z.2) • f z := by
    funext z
    have he' : a i (pos (z.2 ∘ exchange i)) = -a i (pos z.2) := ho i (pos z.2)
    rw [term, he', exchange_exchange, Complex.real_smul]
  have hp := kinCross_perm μ hf hm hk hv.meas hv.sq hv.kin (exchange i)
  rw [he] at hp
  rw [two_mul, (current_integral μ (ha i) hu.reg (hu.perm (exchange i)).reg).2, hp]
  simp only [Complex.real_smul]
  rfl

end GCOT.Swap
end
