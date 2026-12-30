import GCOT.SwapFraction

/-!
# Stationarity for two-sector variations

The linear trial state has the correct trace and density through first
order. A supporting functional on the multiplier space evaluates the
quadratic errors exactly. Equality of the support on each original sector
then cancels the constant terms in the energy comparison.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GCOT.Swap

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞}

private lemma density_smul {ρ : Measure (X d)} {f : X d → ℝ} {hf : SqrtDens f ρ}
    (g : hf.multipliers) {a : ℝ≥0∞} (ha : a ≠ ∞) :
    a • ρ.withDensity (fun x => ENNReal.ofReal (g.val x)) =
      ρ.withDensity (fun x => ENNReal.ofReal ((a.toReal • g).val x)) := by
  rw [← withDensity_smul _ g.property.1.ennreal_ofReal]
  congr 1
  ext x
  simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, smul_eq_mul,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha]

private lemma density_add {ρ : Measure (X d)} {f : X d → ℝ} {hf : SqrtDens f ρ}
    {g k : hf.multipliers} (hg : ∀ x, 0 ≤ g.val x) (hk : ∀ x, 0 ≤ k.val x) :
    ρ.withDensity (fun x => ENNReal.ofReal (g.val x)) +
      ρ.withDensity (fun x => ENNReal.ofReal (k.val x)) =
      ρ.withDensity (fun x => ENNReal.ofReal ((g+k).val x)) := by
  rw [← withDensity_add_left g.property.1.ennreal_ofReal]
  congr 1
  ext x
  exact (ENNReal.ofReal_add (hg x) (hk x)).symm

private lemma linear_zero {B Q : ℝ} (h : ∀ t : ℝ, 0 ≤ 2*t*B + t^2*Q) : B = 0 := by
  by_contra hn
  have hp : 0 < |Q| + 1 := by positivity
  have h' := h (-B / (|Q| + 1))
  field_simp at h'
  nlinarith [sq_pos_of_ne_zero hn, mul_le_mul_of_nonneg_right (le_abs_self Q) (sq_nonneg B),
    mul_nonneg (abs_nonneg Q) (sq_nonneg B)]

/-- The first-order term in a two-sector energy comparison vanishes. The
quadratic density may come from any finite-kinetic-energy state dominated
in density by the minimizer. The supporting functional is constructed here
using only finiteness of the direct interaction. -/
theorem stationary [NeZero d] [NeZero q] {Γ : GC d q s}
    (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hD : dirD w Γ.dens Γ.dens ≠ ∞) (n m : ℕ) (C : GC d q s)
    (hk : C.kinetic ≠ ∞) (hd : C.dens univ ≠ ∞) (ht : C.tot ≠ ∞)
    {R : ℝ≥0} (hdom : C.dens ≤ (R : ℝ≥0∞) • Γ.dens) {B Q : ℝ}
    (trial : ∀ t : ℝ, ∃ Λ : GC d q s,
      Λ.tot = 2 * ((Γ n).trace * (Γ m).trace) + ENNReal.ofReal (t^2) * C.tot ∧
      Λ.dens = ((Γ m).trace • (Γ n).dens + (Γ n).trace • (Γ m).dens) +
        ENNReal.ofReal (t^2) • C.dens ∧
      Λ.energy ħ w ≠ ∞ ∧
      2 * (Λ.energy ħ w).toReal ≤
        2 * ((Γ m).trace.toReal * ((Γ n).energy ħ w).toReal +
          (Γ n).trace.toReal * ((Γ m).energy ħ w).toReal) + 2*t*B + t^2*Q) :
    B = 0 := by
  let _ : IsFiniteMeasure Γ.dens := ⟨h.dens_fin.lt_top⟩
  have hkΓ := h.kinetic_ne_top hħ
  have hf := Γ.sqrtDens hkΓ h.dens_fin
  have hr := GC.finiteRay_of_dirD (q := q) (s := s) (ħ := ħ) hw hwe hf.sqrtH1 hD
  have hi := hr.interior hf hħ hw hwe
  obtain ⟨ℓ, hs, _⟩ := hi.exists_support 0
  let e := (GC.universalF d q s ħ w Γ.dens).toReal - ℓ ⟨1,hf.one_mem⟩
  let F : ℕ → hf.multipliers := fun k => ⟨_, Γ.sectorFraction_mem hkΓ h.dens_fin hf k⟩
  have hF (k : ℕ) : ∀ x, 0 ≤ (F k).val x := Γ.sectorFraction_nonneg k
  have hdF (k : ℕ) : (Γ k).dens = Γ.dens.withDensity (fun x => ENNReal.ofReal ((F k).val x)) :=
    Γ.sectorFraction_dens hkΓ h.dens_fin k
  have he (k : ℕ) : e * (Γ k).trace.toReal + ℓ (F k) = ((Γ k).energy ħ w).toReal :=
    hs.sector_eq hf.one_mem h k (F k) (F k).property.1 (hF k) (Γ.sectorFraction_le_one k) (hdF k)
  obtain ⟨g,hg,hdg⟩ := density_fraction hf hk hd hdom
  apply linear_zero (Q := Q - 2 * (e * C.tot.toReal + ℓ g))
  intro t
  obtain ⟨Λ,hΛt,hΛd,hΛe,hΛ⟩ := trial t
  have hn := (Γ n).trace_ne_top
  have hm := (Γ m).trace_ne_top
  have hfin := ENNReal.mul_ne_top (by simp : (2 : ℝ≥0∞) ≠ ∞) (ENNReal.mul_ne_top hn hm)
  have hfin' := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := t^2)) ht
  have hΛfin := hΛt.trans_ne (ENNReal.add_ne_top.mpr ⟨hfin,hfin'⟩)
  let u := (Γ m).trace.toReal • F n + (Γ n).trace.toReal • F m
  have hu₁ (x) : 0 ≤ ((Γ m).trace.toReal • F n).val x :=
    mul_nonneg ENNReal.toReal_nonneg (hF n x)
  have hu₂ (x) : 0 ≤ ((Γ n).trace.toReal • F m).val x :=
    mul_nonneg ENNReal.toReal_nonneg (hF m x)
  have hu (x) : 0 ≤ u.val x := add_nonneg (hu₁ x) (hu₂ x)
  have hg' (x) : 0 ≤ (t^2 • g).val x := mul_nonneg (sq_nonneg _) (hg x)
  have hden : Λ.dens = Γ.dens.withDensity (fun x => ENNReal.ofReal ((u + t^2 • g).val x)) := by
    rw [hΛd, hdF n, hdF m, hdg, density_smul (F n) hm, density_smul (F m) hn,
      density_smul g ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (sq_nonneg _),
      density_add hu₁ hu₂, density_add hu hg']
  have hlow := hs.state_le hf.one_mem hi.finite (u + t^2 • g) (hi.meas _)
    (fun x => add_nonneg (hu x) (hg' x)) Λ hΛfin hden hΛe
  change e * Λ.tot.toReal + ℓ (u + t^2 • g) ≤ _ at hlow
  rw [hΛt, ENNReal.toReal_add hfin hfin'] at hlow
  simp only [u, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (sq_nonneg _),
    map_add, map_smul, smul_eq_mul] at hlow
  rw [← he n, ← he m] at hΛ
  linarith only [hlow,hΛ]

end GCOT.Swap
