import GCOT.SwapSum
import GCOT.SwapTrial
import GCOT.SwapDual

/-!
# The two-sector first variation at a minimizer

Use the linear path u + t K u. Its density and trace change only at order t².
The auxiliary state built from K u accounts for that change. A supporting
functional, obtained from the finite direct interaction, bounds its contribution
at both signs of t. This avoids constructing an operator exponential on H¹.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section
namespace GCOT.Swap

variable {d q n m : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞}

section forms

variable {ι P : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace P]
    {μ : Measure P} [SFinite μ] {W : (ι → Pt d q) → ℝ≥0∞}
    {f g : P × (ι → Pt d q) → ℂ}

/-- Twice the energy of the two partial traces, before any symmetrization. -/
def energy₂ (μ : Measure P) [SFinite μ] (ħ : ℝ) (W : (ι → Pt d q) → ℝ≥0∞)
    (f : P × (ι → Pt d q) → ℂ) : ℝ≥0∞ :=
  2 * (ENNReal.ofReal (ħ ^ 2) * kin μ f) + expect μ f W

lemma energy₂_fin (ħ : ℝ) (hf : Regular μ f) (hW : expect μ f W ≠ ∞) :
    energy₂ μ ħ W f ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.kin), hW⟩

private lemma energy₂_real (ħ : ℝ) (hf : Regular μ f) (hW : expect μ f W ≠ ∞) :
    (energy₂ μ ħ W f).toReal = 2 * (ħ ^ 2 * (kin μ f).toReal) + (expect μ f W).toReal := by
  rw [energy₂, ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.kin)) hW, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofNat]

theorem energy₂_expansion (ħ : ℝ) (hW : Measurable W) (hf : Regular μ f) (hg : Regular μ g)
    (hc : expect μ f W ≠ ∞) (hc' : expect μ g W ≠ ∞) (t : ℝ) :
    energy₂ μ ħ W (fun z => f z + t • g z) ≠ ∞ ∧
    (energy₂ μ ħ W (fun z => f z + t • g z)).toReal =
      (energy₂ μ ħ W f).toReal + 2*t*pairing μ ħ W f g + t^2*(energy₂ μ ħ W g).toReal := by
  obtain ⟨hfin,he⟩ := weighted_expansion (ν := μ.prod (confMeas d q ι))
    (hW.comp measurable_snd) hf.meas hg.meas hc hc' t
  have ht : expect μ (fun z => f z + t • g z) W ≠ ∞ := hfin
  refine ⟨energy₂_fin ħ (hf.perturb hg t) ht, ?_⟩
  rw [energy₂_real _ (hf.perturb hg t) ht, energy₂_real _ hf hc, energy₂_real _ hg hc',
    hf.kin_expansion hg t, pairing]
  simp only [Function.comp_apply] at he
  unfold expect
  rw [he]
  ring

/-- A common change of particle labels and a constant phase preserve the energy. -/
private lemma energy₂_relabel (ħ : ℝ) (hW : Measurable W) (π : Equiv.Perm ι)
    (hinv : ∀ z, W (z ∘ π) = W z) (hf : Measurable f)
    {b : ℂ} (hb : ‖b‖ₑ = 1) (he : ∀ p z, f (p, z ∘ π) = b * g (p,z)) :
    energy₂ μ ħ W f = energy₂ μ ħ W g := by
  have he' : (fun z : P × (ι → Pt d q) => f (z.1,z.2 ∘ π)) = fun z => b * g z :=
    funext fun z => he z.1 z.2
  unfold energy₂
  rw [← kin_comp_perm μ hf π, he', kin_const_mul, hb, one_pow, one_mul]
  congr 1
  have hmp := (MeasurePreserving.id μ).prod (measurePreserving_relabel (d := d) (q := q) π)
  have hm : Measurable fun z : P × (ι → Pt d q) => W z.2 * ‖f z‖ₑ ^ 2 :=
    (hW.comp measurable_snd).mul (hf.eNorm.pow_const 2)
  unfold expect
  rw [← hmp.lintegral_comp hm]
  refine lintegral_congr fun z => ?_
  change W (z.2 ∘ π) * ‖f (z.1,z.2 ∘ π)‖ₑ ^ 2 = _
  rw [hinv, he, eNorm_mul, hb, one_mul]

end forms

section symmetry

variable {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
    {u : P × (Fin n ⊕ Fin m → Pt d q) → ℂ} {a : Family d n m}

omit [SFinite μ] in
lemma internal_fin (hc : expect μ u (pairSum w Finset.univ) ≠ ∞) :
    expect μ u (internal w) ≠ ∞ :=
  ne_top_of_le_ne_top hc (lintegral_mono fun z => mul_le_mul_left (internal_le w z.2) _)

/-- Every summand in the generator has the same real pairing with u. The
two statistics signs occur together as a single common phase. -/
lemma pairing_eq (ħ : ℝ) (hw : Measurable w) (hu : Regular μ u)
    (hc : expect μ u (pairSum w Finset.univ) ≠ ∞) (hs : Symm s u)
    (ha : ∀ i, BL (a i)) (he : Equivariant a) (i j : Fin n × Fin m) :
    pairing μ ħ (internal w) u (term a i u) = pairing μ ħ (internal w) u (term a j u) := by
  let π := Equiv.swap i.1 j.1
  let τ := Equiv.swap i.2 j.2
  let σ := Equiv.Perm.sumCongr π τ
  let b := s.sgn π * s.sgn τ
  have hb : ‖b‖ₑ = 1 := by simp [b, eNorm_mul, Stat.enorm_sgn]
  have hij (p : P) (z : Fin n ⊕ Fin m → Pt d q) :
      term a i u (p,z ∘ σ) = b * term a j u (p,z) := by
    simpa only [π, τ, σ, b, Equiv.swap_apply_left, Prod.mk.eta] using
      hs.term_relabel he π τ i p z
  have hc' (l : Fin n × Fin m) : expect μ (term a l u) (internal w) ≠ ∞ := by
    obtain ⟨M,hM⟩ := (ha l).2
    exact internal_fin (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)
      (expect_term_le μ hu.meas l hM (measurable_pairSum hw _) (total_perm w _)))
  have hW := measurable_internal (n := n) (m := m) (q := q) hw
  have h₀ := energy₂_relabel (μ := μ) ħ hW σ (internal_perm w π τ)
    (hu.term ha i).meas hb hij
  have h₁ := energy₂_relabel (μ := μ) (g := fun z => u z + (1 : ℝ) • term a j u z) ħ hW σ (internal_perm w π τ)
    (hu.perturb (hu.term ha i) 1).meas hb
    (by intro p z; rw [hs π τ, hij, one_smul, one_smul, mul_add])
  have hexp (l : Fin n × Fin m) :=
    (energy₂_expansion ħ hW hu (hu.term ha l) (internal_fin hc) (hc' l) 1).2
  have hi := hexp i
  rw [h₀,h₁] at hi
  linarith only [hi, hexp j]

end symmetry

private lemma one_fin {P ι : Type} [MeasurableSpace P] [Fintype ι] [DecidableEq ι]
    {μ : Measure P} [SFinite μ] {f : P × (ι → Pt d q) → ℂ}
    (hf : Regular μ f) {φ : X d → ℝ≥0∞} (hb : ∀ x, φ x ≤ 1) :
    expect μ f (oneSum φ Finset.univ) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card ι)) hf.sq) ?_
  unfold mass
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono fun z => mul_le_mul_left ?_ _
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb (z.2 i).1).trans_eq (by simp)

variable [NeZero d] [NeZero q] {Γ : GC d q s} {a : Family d n m}

local notation "ν₀" => Measure.prod (Comp.μ (Γ n)) (Comp.μ (Γ m))
local notation "u₀" => tens (Comp.ψ (Γ n)) (Comp.ψ (Γ m))

set_option maxHeartbeats 1000000 in
/-- Stationarity of the two-sector quadratic form for a single marked pair.
Both the energy expansion and the admissible comparison states are constructed
from the given minimizer. Neither component needs to be normalized. -/
theorem tagged_stationary (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w Γ.dens Γ.dens ≠ ∞)
    (ha : ∀ i, BL (a i)) (he : Equivariant a) (ho : Odd a) (i : Fin n × Fin m) :
    pairing ν₀ ħ (internal w) u₀ (term a i u₀) = 0 := by
  have hu : Regular ν₀ u₀ := ⟨measurable_tens (Γ n).meas (Γ m).meas,
    tens_mass_ne_top (Γ n) (Γ m), tens_kin_ne_top h hħ n m⟩
  have hc := tens_pair_ne_top h hw hwe hD n m
  have hs := symm_tens (Γ n) (Γ m)
  let v := gen a u₀
  obtain ⟨hv,hgen⟩ := gen_sum ν₀ ħ hw ha hu hc
  have hsv := hs.gen he
  obtain ⟨R,hR⟩ := expect_gen_le ν₀ ha hu.meas
  have hwv : expect ν₀ v (internal w) ≠ ∞ := internal_fin (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hc)
    (hR _ (measurable_pairSum hw _) (fun l => total_perm w (exchange l))))
  have hone (φ : X d → ℝ≥0∞) (l : Fin n × Fin m) (z : Fin n ⊕ Fin m → Pt d q) :
      oneSum φ Finset.univ (z ∘ exchange l) = oneSum φ Finset.univ z :=
    Equiv.sum_comp (exchange l) (fun j => φ (z j).1)
  have hdom : ∀ φ : X d → ℝ≥0∞, Measurable φ →
      expect ν₀ v (oneSum φ Finset.univ) ≤ R * expect ν₀ u₀ (oneSum φ Finset.univ) :=
    fun φ hφ => hR _ (measurable_oneSum hφ _) (hone φ)
  have hzero : pairing ν₀ ħ (internal w) u₀ v = 0 := by
    obtain ⟨C,L,hk,hd,ht,hle,htrial⟩ := trials h hħ hw hwe n m v hv.meas hv.sq
      hsv.adm.1 hsv.adm.2 (energy₂_fin ħ hv hwv) hdom
      (B := pairing ν₀ ħ (internal w) u₀ v) (Q := (energy₂ ν₀ ħ (internal w) v).toReal) (by
        intro t
        have hadm : Symm s (fun z => u₀ z + t • v z) := by
          intro π τ p z
          dsimp only [v]
          rw [hs π τ, hsv π τ, Complex.real_smul, Complex.real_smul]
          ring
        refine ⟨hadm.adm.1,hadm.adm.2,?_,?_,
          energy₂_expansion ħ (measurable_internal hw) hu hv (internal_fin hc) hwv t⟩
        · simp only [mass_eq_expect]
          exact expect_add_gen ν₀ ha ho hu.meas measurable_one (fun _ _ => rfl)
            ((mass_eq_expect ν₀ u₀).symm.trans_ne hu.sq) t
        · intro φ hφ hb
          exact expect_add_gen ν₀ ha ho hu.meas (measurable_oneSum hφ _) (hone φ) (one_fin hu hb) t)
    exact stationary h hħ hw hwe hD n m C hk hd ht hle htrial
  unfold v at hzero
  rw [hgen, Finset.sum_congr rfl (fun j _ => pairing_eq ħ hw hu hc hs ha he j i),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hzero
  have : Nonempty (Fin n × Fin m) := ⟨i⟩
  exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast Fintype.card_pos.ne')

end GCOT.Swap
end
