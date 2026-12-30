import GCOT.SwapMinimizer
import GCOT.SwapCost

/-!
# Trial states for the Euler–Lagrange equation

Take the two partial traces of the linear perturbation u + t v. Both
the trace and density corrections are exactly quadratic in t, with
coefficients given by the same construction applied to v alone.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace GCOT.Swap

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {Γ : GC d q s}

private lemma finite_energy {C : GC d q s} {e : ℝ≥0∞}
    (he : e ≠ ∞) (hle : 2 * C.energy ħ w ≤ e) : C.energy ħ w ≠ ∞ := by
  intro h
  exact ne_top_of_le_ne_top he hle (by rw [h, ENNReal.mul_top (by norm_num)])

variable (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (n m : ℕ)

local notation "ν₀" => Measure.prod (Comp.μ (Γ n)) (Comp.μ (Γ m))
local notation "u₀" => tens (Comp.ψ (Γ n)) (Comp.ψ (Γ m))

/-- Compute the density of the tensor product on a measurable set. -/
private lemma tens_density {A : Set (X d)} (hA : MeasurableSet A) :
    expect ν₀ u₀ (oneSum (A.indicator 1) Finset.univ) =
      (Γ m).trace * (Γ n).dens A + (Γ n).trace * (Γ m).dens A := by
  rw [expect_tens_oneSum _ _ (measurable_one.indicator hA),
    lintegral_indicator_one hA, lintegral_indicator_one hA]

include h in
private lemma tens_density_le {A : Set (X d)} (hA : MeasurableSet A) :
    expect ν₀ u₀ (oneSum (A.indicator 1) Finset.univ) ≤ 2 * Γ.dens A := by
  have hd (k : ℕ) : (Γ k).dens ≤ Γ.dens := Measure.le_sum (fun j => (Γ j).dens) k
  rw [tens_density n m hA, two_mul]
  exact add_le_add ((mul_le_of_le_one_left bot_le (h.trace_le_one m)).trans (hd n A))
    ((mul_le_of_le_one_left bot_le (h.trace_le_one n)).trans (hd m A))

include h hħ hw hwe in
/-- Construct a common quadratic correction and trial states for every real
parameter. The constant in the domination of the correction density is 2R. -/
theorem trials (v : ((Γ n).Ω × (Γ m).Ω) × (Fin n ⊕ Fin m → Pt d q) → ℂ)
    (hv : Measurable v) (hvfin : mass ν₀ v ≠ ∞)
    (ha : s.Adm (leftS n m) v) (hb : s.Adm (leftS n m)ᶜ v)
    (hE : 2 * (ENNReal.ofReal (ħ ^ 2) * kin ν₀ v) + expect ν₀ v (internal w) ≠ ∞)
    {R : ℝ≥0} (hdom : ∀ φ : X d → ℝ≥0∞, Measurable φ →
      expect ν₀ v (oneSum φ Finset.univ) ≤ R * expect ν₀ u₀ (oneSum φ Finset.univ))
    {B Q : ℝ} (trial : ∀ t : ℝ, let g := fun z => u₀ z + t • v z
      s.Adm (leftS n m) g ∧ s.Adm (leftS n m)ᶜ g ∧
      mass ν₀ g = mass ν₀ u₀ + ENNReal.ofReal (t ^ 2) * mass ν₀ v ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → (∀ x, φ x ≤ 1) →
        expect ν₀ g (oneSum φ Finset.univ) = expect ν₀ u₀ (oneSum φ Finset.univ) +
          ENNReal.ofReal (t ^ 2) * expect ν₀ v (oneSum φ Finset.univ)) ∧
      (2 * (ENNReal.ofReal (ħ ^ 2) * kin ν₀ g) + expect ν₀ g (internal w)) ≠ ∞ ∧
      (2 * (ENNReal.ofReal (ħ ^ 2) * kin ν₀ g) + expect ν₀ g (internal w)).toReal =
        (2 * (ENNReal.ofReal (ħ ^ 2) * kin ν₀ u₀) + expect ν₀ u₀ (internal w)).toReal +
          2*t*B + t^2*Q) :
    ∃ (C : GC d q s) (L : ℝ≥0), C.kinetic ≠ ∞ ∧ C.dens Set.univ ≠ ∞ ∧ C.tot ≠ ∞ ∧
      C.dens ≤ (L : ℝ≥0∞) • Γ.dens ∧
      ∀ t : ℝ, ∃ Λ : GC d q s,
        Λ.tot = 2 * ((Γ n).trace * (Γ m).trace) + ENNReal.ofReal (t ^ 2) * C.tot ∧
        Λ.dens = ((Γ m).trace • (Γ n).dens + (Γ n).trace • (Γ m).dens) +
          ENNReal.ofReal (t ^ 2) • C.dens ∧
        Λ.energy ħ w ≠ ∞ ∧
        2 * (Λ.energy ħ w).toReal ≤
          2 * ((Γ m).trace.toReal * ((Γ n).energy ħ w).toReal +
            (Γ n).trace.toReal * ((Γ m).energy ħ w).toReal) + 2*t*B + t^2*Q := by
  obtain ⟨C,ct,cd,ce⟩ := exists_split_state s ħ hw hwe ν₀ (leftS n m) hv hvfin ha hb
  have hk : C.kinetic ≠ ∞ := by
    intro ht
    apply finite_energy hE ce
    rw [GC.energy, ht, ENNReal.mul_top (by simpa using hħ), top_add]
  let L : ℝ≥0 := R * 2
  have hd : C.dens ≤ (L : ℝ≥0∞) • Γ.dens := by
    refine Measure.le_iff.mpr fun A hA => ?_
    have hm : Measurable (A.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hA
    rw [smul_apply, smul_eq_mul, ← lintegral_indicator_one hA, cd _ hm]
    refine (hdom _ hm).trans ?_
    rw [show (L : ℝ≥0∞) = R * (2 : ℝ≥0∞) by simp [L], mul_assoc]
    exact mul_le_mul_right (tens_density_le h n m hA) _
  have hd' : C.dens Set.univ ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := L)) h.dens_fin) (hd Set.univ)
  refine ⟨C, L, hk, hd', ct.trans_ne (ENNReal.mul_ne_top (by norm_num) hvfin), hd, fun t => ?_⟩
  let g := fun z => u₀ z + t • v z
  obtain ⟨ga,gb,gm,gd,ge,gq⟩ := trial t
  have hg : Measurable g :=
    (measurable_tens (Γ n).meas (Γ m).meas).fun_add (hv.const_smul t)
  have gf : mass ν₀ g ≠ ∞ := gm.trans_ne (ENNReal.add_ne_top.mpr
    ⟨tens_mass_ne_top (Γ n) (Γ m), ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvfin⟩)
  obtain ⟨Λ,lt,ld,le⟩ := exists_split_state s ħ hw hwe ν₀ (leftS n m) hg gf ga gb
  refine ⟨Λ, ?_, ?_, finite_energy ge le, ?_⟩
  · rw [lt, gm, mass_tens, ct, mul_add, mul_left_comm 2 (ENNReal.ofReal _)]
  · refine Measure.ext fun A hA => ?_
    have hm : Measurable (A.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hA
    have hb' : ∀ x, A.indicator (1 : X d → ℝ≥0∞) x ≤ 1 :=
      fun x => Set.indicator_le_self' (fun _ _ => bot_le) x
    rw [← lintegral_indicator_one hA, ld _ hm, gd _ hm hb', tens_density n m hA,
      ← cd _ hm, lintegral_indicator_one hA, add_apply, add_apply,
      smul_apply, smul_apply, smul_apply]
    rfl
  · have hq := (ENNReal.toReal_mono ge le).trans_eq gq
    unfold internal at hq
    rw [tens_energy (Γ n) (Γ m) ħ hw hwe, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add
        (ENNReal.mul_ne_top (Γ m).trace_ne_top (h.comp_energy_ne_top n))
        (ENNReal.mul_ne_top (Γ n).trace_ne_top (h.comp_energy_ne_top m)),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at hq
    exact hq

end GCOT.Swap
