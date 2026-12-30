import GCOT.RemovalExpansion
import GCOT.PotMin

/-!
# Mass removal for a ground state

A potential bounds the one-sided removal rate from above. We first cancel
the potential of the retained density, then take the infimum over competitors.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT.GC

variable {d q : ℕ} {s : Stat} {ħ t : ℝ} {w : X d → ℝ≥0∞} {Γ : GC d q s}
  {η v : X d → ℝ}

private lemma removed_split (ρ : Measure (X d)) (hm : Measurable η) (hp : ∀ x, 0 ≤ η x)
    (ht : 0 < t) (h1 : ∀ x, t*η x ≤ 1) {g : X d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂removedDens ρ η t) + ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal (η x) * g x ∂ρ) = ∫⁻ x, g x ∂ρ := by
  have hc : Measurable fun x => ENNReal.ofReal (1-t*η x) := by fun_prop
  rw [removedDens, lintegral_withDensity_eq_lintegral_mul _ hc hg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (hc.mul hg)]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul ht.le,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (h1 x)) (mul_nonneg ht.le (hp x)),
    sub_add_cancel, ENNReal.ofReal_one, one_mul]

private lemma removed_energy (h : Γ.IsPotMin ħ w v) (hħ : ħ ≠ 0) (hv : Measurable v)
    (hm : Measurable η) (hp : ∀ x, 0 ≤ η x) (ht : 0 < t) (h1 : ∀ x, t*η x ≤ 1) :
    universalF d q s ħ w Γ.dens + ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal (η x) * posV v x ∂Γ.dens) ≤
      universalF d q s ħ w (removedDens Γ.dens η t) + ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal (η x) * negV v x ∂Γ.dens) := by
  have hs := fun {g} => removed_split Γ.dens hm hp ht h1 (g := g)
  have hpos := hs (measurable_posV hv)
  have hneg := hs (measurable_negV hv)
  have hf := ENNReal.add_ne_top.mpr
    ⟨ne_top_of_le_ne_top h.posV_fin (le_self_add.trans_eq hpos),
     ne_top_of_le_ne_top h.negV_fin (le_self_add.trans_eq hneg)⟩
  have hmin : universalF d q s ħ w Γ.dens ≤ Γ.energy ħ w :=
    iInf_le_of_le Γ (iInf_le_of_le h.tot_eq (iInf_le_of_le rfl le_rfl))
  refine (add_le_add hmin le_rfl).trans ?_
  unfold universalF
  simp only [ENNReal.iInf_add]
  refine le_iInf fun A => le_iInf fun ha => le_iInf fun hd => ?_
  by_cases hk : A.kinetic = ∞
  · have h0 : ENNReal.ofReal (ħ^2) ≠ 0 := by simpa using hħ
    simp [energy, hk, ENNReal.mul_top h0]
  have hdf : A.dens univ ≠ ∞ := by
    rw [hd]
    have hu := hs (measurable_one : Measurable (1 : X d → ℝ≥0∞))
    simp only [Pi.one_apply, lintegral_const, one_mul] at hu
    exact ne_top_of_le_ne_top h.dens_fin (le_self_add.trans_eq hu)
  have hpf : ∫⁻ x, ‖v x‖ₑ ∂A.dens ≠ ∞ := by
    rw [hd]
    exact ne_top_of_le_ne_top h.pot_fin (le_self_add.trans_eq (hs hv.eNorm))
  have hcomp := h.min A ha hdf hk hpf
  rw [hd, ← hpos, ← hneg] at hcomp
  apply ENNReal.le_of_add_le_add_right hf
  convert hcomp using 1 <;> ac_rfl

/-- The upper bound on 𝔭(η) following equation `eq:exc_removal`. -/
theorem IsPotMin.removal_rate_le (h : Γ.IsPotMin ħ w v) (hħ : ħ ≠ 0) (hv : Measurable v)
    (hη : BL η) (hp : ∀ x, 0 ≤ η x) :
    removalRate q s ħ w Γ.dens η ≤ ((-(∫ x, η x * v x ∂Γ.dens) : ℝ) : EReal) := by
  have hm := hη.continuous.measurable
  obtain ⟨M,hM⟩ := hη.2
  have hi : Integrable (fun x => η x * v x) Γ.dens := by
    refine ⟨(hm.mul hv).aestronglyMeasurable, lt_top_iff_ne_top.mpr ?_⟩
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M)) h.pot_fin) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM x)) _
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  have he x : ENNReal.ofReal (η x * v x) = ENNReal.ofReal (η x) * posV v x :=
    ENNReal.ofReal_mul (hp x)
  have he' x : ENNReal.ofReal (-(η x * v x)) = ENNReal.ofReal (η x) * negV v x := by
    rw [← mul_neg, ENNReal.ofReal_mul (hp x)]; rfl
  simp only [he, he']
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun h1 => iSup_le fun hft => ?_
  have hn := removed_split Γ.dens hm hp ht h1 (measurable_negV hv)
  have hneg := ne_top_of_le_ne_top h.negV_fin (le_add_self.trans_eq hn)
  have hh := removed_energy h hħ hv hm hp ht h1
  have hf := ENNReal.add_ne_top.mpr ⟨hft,hneg⟩
  obtain ⟨ha,hb⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hf hh)
  have h' := ENNReal.toReal_mono hf hh
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_add hft hneg, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le] at h'
  rw [EReal.coe_le_coe_iff, removalQuot, div_le_iff₀ ht]
  linarith

end GCOT.GC
