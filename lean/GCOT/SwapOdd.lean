import GCOT.SwapIdentity
import GCOT.MultState

/-!
# Theorem C.1 without auxiliary symmetry assumptions

Sum a tagged test over the permutations fixing both distinguished labels.
The pairing is linear in the test and every term of this finite sum has the
same value. Thus the equation for the sum gives the equation for a single
test even when the test singles out a third particle.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section
namespace GCOT.Swap

variable {d q n m : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞}

section pairing

variable {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
    {u : P × (Fin n ⊕ Fin m → Pt d q) → ℂ}
    {α β : (Fin n ⊕ Fin m → X d) → ℝ}

private def mark (i : Fin n × Fin m) (α : (Fin n ⊕ Fin m → X d) → ℝ)
    (u : P × (Fin n ⊕ Fin m → Pt d q) → ℂ) (z : P × (Fin n ⊕ Fin m → Pt d q)) : ℂ :=
  (α (pos z.2) : ℂ) * u (z.1, z.2 ∘ exchange i)

omit [MeasurableSpace P] in
private lemma mark_tagged (i : Fin n × Fin m) :
    term (tagged i α) i u = mark i α u := by
  ext1 z
  rw [term, tagged_self]
  rfl

private lemma mark_reg (hu : Regular μ u) (i : Fin n × Fin m) (hα : BL α) :
    Regular μ (mark i α u) := by
  rw [← mark_tagged]
  exact hu.term (tagged_bl i hα) i

private lemma mark_fin (hw : Measurable w) (hu : Regular μ u)
    (hc : expect μ u (pairSum w Finset.univ) ≠ ∞) (i : Fin n × Fin m) (hα : BL α) :
    expect μ (mark i α u) (internal w) ≠ ∞ := by
  obtain ⟨M,hM⟩ := (tagged_bl i hα i).2
  rw [← mark_tagged]
  exact internal_fin (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)
    (expect_term_le μ hu.meas i hM (measurable_pairSum hw _) (total_perm w _)))

private lemma pairing_mark_add (ħ : ℝ) (hw : Measurable w) (hu : Regular μ u)
    (hc : expect μ u (pairSum w Finset.univ) ≠ ∞) (i : Fin n × Fin m)
    (hα : BL α) (hβ : BL β) :
    pairing μ ħ (internal w) u (mark i (fun x => α x + β x) u) =
      pairing μ ħ (internal w) u (mark i α u) + pairing μ ħ (internal w) u (mark i β u) := by
  have he : mark i (fun x => α x + β x) u = fun z => mark i α u z + mark i β u z := by
    ext1 z
    simp [mark, add_mul]
  have hw' : Measurable (internal (n := n) (m := m) (q := q) w) := measurable_internal hw
  have hi {δ : (Fin n ⊕ Fin m → X d) → ℝ} (hδ : BL δ) :
      Integrable (fun z => (internal w z.2).toReal * inner ℝ (u z) (mark i δ u z))
        (μ.prod (confMeas d q (Fin n ⊕ Fin m))) :=
    weighted_integrable (hw'.comp measurable_snd) hu.meas (mark_reg hu i hδ).meas
      (internal_fin hc) (mark_fin hw hu hc i hδ)
  have hk : kinCross μ u (fun z => mark i α u z + mark i β u z) =
      kinCross μ u (mark i α u) + kinCross μ u (mark i β u) := by
    unfold kinCross
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    let τ := shift μ q j c
    have hd {δ : (Fin n ⊕ Fin m → X d) → ℝ} (hδ : BL δ) :
        Integrable (fun z => inner ℝ (τ.deriv u z) (τ.deriv (mark i δ u) z))
          (μ.prod (confMeas d q (Fin n ⊕ Fin m))) := by
      have h₁ := hu.reg j c
      have h₂ := (mark_reg hu i hδ).reg j c
      simpa only [ENNReal.toReal_one, one_mul] using weighted_integrable
        (ν := μ.prod (confMeas d q (Fin n ⊕ Fin m))) (O := fun _ => 1) measurable_const
        (τ.measurable_deriv u) (τ.measurable_deriv (mark i δ u))
        (by simp only [one_mul]; exact h₁.lintegral_deriv.trans_ne h₁.en)
        (by simp only [one_mul]; exact h₂.lintegral_deriv.trans_ne h₂.en)
    rw [← integral_add (hd hα) (hd hβ)]
    apply integral_congr_ae
    filter_upwards [((mark_reg hu i hα).reg j c).deriv_add ((mark_reg hu i hβ).reg j c)]
      with z hz
    rw [hz, inner_add_right]
  rw [he, pairing, pairing, pairing, hk]
  simp only [inner_add_right, mul_add]
  rw [integral_add (hi hα) (hi hβ)]
  ring

private lemma mark_energy_relabel (ħ : ℝ) (hw : Measurable w)
    (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    {f g : P × (Fin n ⊕ Fin m → Pt d q) → ℂ} (hf : Measurable f)
    (he : ∀ p z, f (p, z ∘ Equiv.Perm.sumCongr π τ) = s.sgn π * s.sgn τ * g (p,z)) :
    energy₂ μ ħ (internal w) f = energy₂ μ ħ (internal w) g := by
  let σ := Equiv.Perm.sumCongr π τ
  have he' : (fun z : P × (Fin n ⊕ Fin m → Pt d q) => f (z.1,z.2 ∘ σ)) =
      fun z => s.sgn π * s.sgn τ * g z := funext fun z => he z.1 z.2
  have hb : ‖s.sgn π * s.sgn τ‖ₑ = 1 := by simp [eNorm_mul, Stat.enorm_sgn]
  unfold energy₂
  rw [← kin_comp_perm μ hf σ, he', kin_const_mul, hb, one_pow, one_mul]
  congr 1
  have hmp := (MeasurePreserving.id μ).prod (measurePreserving_relabel (d := d) (q := q) σ)
  have hm : Measurable fun z : P × (Fin n ⊕ Fin m → Pt d q) =>
      internal w z.2 * ‖f z‖ₑ ^ 2 :=
    ((measurable_internal hw).comp measurable_snd).mul (hf.eNorm.pow_const 2)
  unfold expect
  rw [← hmp.lintegral_comp hm]
  refine lintegral_congr fun z => ?_
  change internal w (z.2 ∘ Equiv.Perm.sumCongr π τ) * ‖f (z.1,z.2 ∘ Equiv.Perm.sumCongr π τ)‖ₑ ^ 2 = _
  rw [internal_perm, he, eNorm_mul, hb, one_mul]

private lemma pairing_mark_perm (ħ : ℝ) (hw : Measurable w) (hu : Regular μ u)
    (hc : expect μ u (pairSum w Finset.univ) ≠ ∞) (hs : Symm s u)
    (i : Fin n × Fin m) (hα : BL α) (hβ : BL β)
    (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (hπ : π i.1 = i.1) (hτ : τ i.2 = i.2)
    (he : ∀ x, α (x ∘ Equiv.Perm.sumCongr π τ) = β x) :
    pairing μ ħ (internal w) u (mark i α u) = pairing μ ħ (internal w) u (mark i β u) := by
  have hmk (p : P) (z : Fin n ⊕ Fin m → Pt d q) :
      mark i α u (p, z ∘ Equiv.Perm.sumCongr π τ) =
        s.sgn π * s.sgn τ * mark i β u (p, z) := by
    have hpos : α (pos (z ∘ Equiv.Perm.sumCongr π τ)) = β (pos z) := he (pos z)
    unfold mark
    rw [hpos, exchange_relabel, hπ, hτ, Prod.mk.eta, hs]
    ring
  have h₀ := mark_energy_relabel (μ := μ) ħ hw π τ (mark_reg hu i hα).meas hmk
  have h₁ := mark_energy_relabel (μ := μ) (s := s)
    (g := fun z => u z + (1 : ℝ) • mark i β u z) ħ hw π τ
    (hu.perturb (mark_reg hu i hα) 1).meas
    (by intro p z; rw [hs π τ, hmk, one_smul, one_smul, mul_add])
  have hexp {δ : (Fin n ⊕ Fin m → X d) → ℝ} (hδ : BL δ) :=
    (energy₂_expansion ħ (measurable_internal hw) hu (mark_reg hu i hδ)
      (internal_fin hc) (mark_fin hw hu hc i hδ) 1).2
  have hi := hexp hα
  rw [h₀, h₁] at hi
  linarith only [hi, hexp hβ]

end pairing

variable [NeZero d] [NeZero q] {Γ : GC d q s} {α : (Fin n ⊕ Fin m → X d) → ℝ}

local notation "ν₀" => Measure.prod (Comp.μ (Γ n)) (Comp.μ (Γ m))
local notation "u₀" => tens (Comp.ψ (Γ n)) (Comp.ψ (Γ m))

set_option maxHeartbeats 800000 in
/-- Average over the stabilizer of the two marked labels. The stationarity
of the orbit sum implies that of the given test. -/
lemma odd_stationary (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hD : dirD w Γ.dens Γ.dens ≠ ∞)
    (i : Fin n × Fin m) (hα : BL α) (ho : ∀ x, α (x ∘ exchange i) = -α x) :
    pairing ν₀ ħ (internal w) u₀ (term (tagged i α) i u₀) = 0 := by
  classical
  let H := MulAction.stabilizer (Equiv.Perm (Fin n)) i.1
  let K := MulAction.stabilizer (Equiv.Perm (Fin m)) i.2
  let σ : H × K → Equiv.Perm (Fin n ⊕ Fin m) :=
    fun j => Equiv.Perm.sumCongr j.1.val j.2.val
  let β : H × K → (Fin n ⊕ Fin m → X d) → ℝ := fun j x => α (x ∘ σ j)
  let A := fun x => ∑ j, β j x
  have hb (j : H × K) : BL (β j) := by
    apply hα.comp (h := fun x => x ∘ σ j) (L := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun k => dist_le_pi_dist x y (σ j k)
  have hA : BL A := BL.sum Finset.univ hb
  have hfix (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (hπ : π i.1 = i.1)
      (hτ : τ i.2 = i.2) (x : Fin n ⊕ Fin m → X d) : A (x ∘ Equiv.Perm.sumCongr π τ) = A x := by
    refine Fintype.sum_equiv (Equiv.mulLeft ((⟨π,hπ⟩, ⟨τ,hτ⟩) : H × K)) _ _ fun j => ?_
    unfold β
    congr 1
    ext1 k
    cases k <;> rfl
  have hodd (x : Fin n ⊕ Fin m → X d) : A (x ∘ exchange i) = -A x := by
    unfold A
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h₁ : j.1.val i.1 = i.1 := j.1.property
    have h₂ : j.2.val i.2 = i.2 := j.2.property
    have he := exchange_relabel x j.1.val j.2.val i
    rw [h₁, h₂, Prod.mk.eta] at he
    unfold β σ
    rw [← he, ho]
  have hz := tagged_stationary h hħ hw hwe hD (tagged_bl i hA)
    (tagged_equivariant i hfix) (tagged_odd i hodd) i
  have hu : Regular ν₀ u₀ := ⟨measurable_tens (Γ n).meas (Γ m).meas,
    tens_mass_ne_top (Γ n) (Γ m), tens_kin_ne_top h hħ n m⟩
  have hc := tens_pair_ne_top h hw hwe hD n m
  let J := fun δ => pairing ν₀ ħ (internal w) u₀ (mark i δ u₀)
  have hJ (j : H × K) : J (β j) = J α :=
    (pairing_mark_perm ħ hw hu hc (symm_tens (Γ n) (Γ m)) i hα (hb j)
      j.1.val j.2.val j.1.property j.2.property (fun _ => rfl)).symm
  have hsum (S : Finset (H × K)) : J (fun x => ∑ j ∈ S, β j x) = S.card * J α := by
    induction S using Finset.induction_on with
    | empty =>
      have h0 := pairing_mark_add ħ hw hu hc i (BL.const 0) (BL.const 0)
      simp only [zero_add] at h0
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact (add_left_cancel (h0.symm.trans (add_zero _).symm))
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      change pairing _ _ _ _ _ = _
      rw [pairing_mark_add ħ hw hu hc i (hb j) (BL.sum S hb)]
      change J (β j) + J (fun x => ∑ l ∈ S, β l x) = _
      rw [ih, hJ, add_mul, one_mul, add_comm]
  rw [mark_tagged] at hz ⊢
  change J (fun x => ∑ j, β j x) = 0 at hz
  rw [hsum, Finset.card_univ] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Fintype.card_pos.ne')

end GCOT.Swap

namespace GCOT

open Swap

variable {d q n m : ℕ} [NeZero d] [NeZero q] {s : Stat} {Γ : GC d q s}
    {ħ : ℝ} {w : X d → ℝ≥0∞}

/-- Theorem C.1 for any bounded Lipschitz test odd under the marked exchange.
There is no symmetry condition on the remaining particles. -/
theorem GC.IsMinimizer.exc_swaps_odd (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w Γ.dens Γ.dens ≠ ∞)
    (i : Fin n × Fin m) {α : (Fin n ⊕ Fin m → X d) → ℝ} (hα : BL α)
    (ho : ∀ x, α (x ∘ exchange i) = -α x) :
    let μ := (Γ n).μ.prod (Γ m).μ
    let u := tens (Γ n).ψ (Γ m).ψ
    let u' := fun z : ((Γ n).Ω × (Γ m).Ω) × (Fin n ⊕ Fin m → Pt d q) =>
      u (z.1, z.2 ∘ exchange i)
    let F := fun z => potential w i α u z + ħ^2 * Swap.current μ α u u' z
    Integrable F (μ.prod (confMeas d q (Fin n ⊕ Fin m))) ∧
      (∫ z, F z ∂μ.prod (confMeas d q (Fin n ⊕ Fin m))) = 0 := by
  intro μ u u' F
  have ha := tagged_bl i hα
  have odd := tagged_odd i ho
  have hz := odd_stationary h hħ hw hwe hD i hα ho
  have hf : Measurable u := measurable_tens (Γ n).meas (Γ m).meas
  have hm := tens_mass_ne_top (Γ n) (Γ m)
  have hk := tens_kin_ne_top h hħ n m
  have hp := tagged_potential μ hw hwe ha odd hf (tens_pair_ne_top h hw hwe hD n m) i
  have hg := tagged_kinetic μ ha odd hf hm hk i
  have hint := current_integrable μ ha hf hm hk i
  unfold pairing at hz
  rw [hp.2] at hz
  rw [tagged_self] at hz hp hg hint
  refine ⟨hp.1.add (hint.const_mul (ħ^2)), ?_⟩
  unfold F u'
  rw [integral_add hp.1 (hint.const_mul (ħ^2)), integral_const_mul, ← hg]
  linarith only [hz]

end GCOT
end
