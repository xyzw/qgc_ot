import GCOT.Prelim
import GCOT.Face

/-!
# Optimality on the face spanned by the occupied sectors (`prop:str_face`)

For a general nonnegative measurable family of configuration costs, a finite
convex combination of normalized occupied sectors minimizes the energy at its
own density. Its value is the same convex combination of canonical values.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace GCOT

variable {d q : ℕ} {s : Stat} {c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞}
    {ħ : ℝ} {Γ : GC d q s} {α : ℕ → ℝ≥0}

lemma GC.energyE_smul_const (ħ : ℝ) (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞)
    (a : ℝ≥0) (R : GC d q s) : (R.smul fun _ => a).energyE ħ c = a * R.energyE ħ c := by
  rw [GC.energyE_eq_tsum, GC.energyE_eq_tsum, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => Comp.energyE_smul ħ c a (R n)

lemma GC.energyE_add_le (ħ : ℝ) (hc : ∀ n, Measurable (c n)) (A B : GC d q s) :
    (A.add B).energyE ħ c ≤ A.energyE ħ c + B.energyE ħ c := by
  simp_rw [energyE_eq_tsum]
  rw [← tsum_add]
  exact tsum_le_tsum fun n => Comp.energyE_add_le ħ hc (A n) (B n)

/-- Reweighting the occupied sectors preserves optimality as long as a positive
multiple of the new weights is dominated by the original weights. -/
theorem GC.mix_optimalE (hc : ∀ n, Measurable (c n)) (ht : Γ.tot = 1)
    (hF : universalE d q s ħ c Γ.dens ≠ ∞)
    (hmin : Γ.energyE ħ c = universalE d q s ħ c Γ.dens)
    (hα : ∑' n, (α n : ℝ≥0∞) = 1) {ε : ℝ≥0} (hε : ε ≠ 0)
    (hdom : ∀ n, ε * α n ≤ (Γ n).trace.toNNReal) :
    (Γ.mix α).tot = 1 ∧ (Γ.mix α).energyE ħ c ≠ ∞ ∧
      (Γ.mix α).energyE ħ c = universalE d q s ħ c (Γ.mix α).dens := by
  have hs : ∀ n, α n ≠ 0 → n ∈ Γ.supp := by
    intro n hn
    change (Γ n).trace ≠ 0
    intro h0
    have h := hdom n
    rw [h0, ENNReal.toNNReal_zero, nonpos_iff_eq_zero, mul_eq_zero] at h
    exact h.elim hε hn
  have hm : (Γ.mix α).tot = 1 := (GC.mix_tot hs).trans hα
  let f (n : ℕ) := α n / (Γ n).trace.toNNReal
  let r (n : ℕ) := 1 - ε * f n
  let H := Γ.smul r
  have hr (n : ℕ) : r n + ε * f n = 1 := by
    apply tsub_add_cancel_of_le
    unfold f
    rw [← mul_div_assoc]
    exact div_le_one_of_le₀ (hdom n) bot_le
  have hr' (n : ℕ) : (r n : ℝ≥0∞) + ε * f n = 1 := by exact_mod_cast hr n
  have hmass : H.tot + ε * (Γ.mix α).tot = Γ.tot := by
    unfold GC.tot
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun n => ?_
    change ((Γ n).smul (r n)).trace + ε * ((Γ n).smul (f n)).trace = _
    rw [Comp.trace_smul, Comp.trace_smul, ← mul_assoc, ← add_mul, hr', one_mul]
  have hdens : H.dens + ε • (Γ.mix α).dens = Γ.dens := by
    rw [← GC.dens_smul_const]
    unfold GC.dens
    rw [Measure.sum_add_sum]
    refine congrArg Measure.sum (funext fun n => ?_)
    change ((Γ n).smul (r n)).dens + (((Γ n).smul (f n)).smul ε).dens = _
    rw [Comp.dens_smul, Comp.dens_smul, Comp.dens_smul, smul_smul, ← add_smul, hr, one_smul]
  have henergy : H.energyE ħ c + ε * (Γ.mix α).energyE ħ c = Γ.energyE ħ c := by
    simp_rw [GC.energyE_eq_tsum]
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun n => ?_
    change ((Γ n).smul (r n)).energyE ħ c + ε * ((Γ n).smul (f n)).energyE ħ c = _
    rw [Comp.energyE_smul, Comp.energyE_smul, ← mul_assoc, ← add_mul, hr', one_mul]
  have hfin : H.energyE ħ c + ε * (Γ.mix α).energyE ħ c ≠ ∞ := by
    rw [henergy, hmin]
    exact hF
  have hε' : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hε
  refine ⟨hm, ?_, le_antisymm ?_ (iInf_le_of_le _ (iInf_le_of_le hm (iInf_le_of_le rfl le_rfl)))⟩
  · intro htop
    apply hfin
    rw [htop, ENNReal.mul_top hε', add_top]
  refine le_iInf fun R => le_iInf fun hR => le_iInf fun hρ => ?_
  have ht' : (H.add (R.smul fun _ => ε)).tot = 1 := by
    rw [hm, ht] at hmass
    rw [GC.tot_add, GC.tot_smul_const, hR, hmass]
  have hd' : (H.add (R.smul fun _ => ε)).dens = Γ.dens := by
    rw [GC.dens_add, GC.dens_smul_const, hρ, hdens]
  have h : universalE d q s ħ c Γ.dens ≤ (H.add (R.smul fun _ => ε)).energyE ħ c :=
    iInf_le_of_le _ (iInf_le_of_le ht' (iInf_le_of_le hd' le_rfl))
  have h' := h.trans (GC.energyE_add_le ħ hc _ _)
  rw [← hmin, ← henergy, GC.energyE_smul_const] at h'
  exact (ENNReal.mul_le_mul_iff_right hε' ENNReal.coe_ne_top).mp
    (ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top hfin le_self_add) h')


/-- Density of a mixture supported on a finite set of sectors. -/
lemma GC.mix_dens_finite (Γ : GC d q s) (T : Finset ℕ) (hT : ∀ n ∉ T, α n = 0) :
    (Γ.mix α).dens = ∑ n ∈ T, α n • (Γ.ncomp n).dens := by
  have heq (n : ℕ) : (Γ.mix α n).dens = α n • (Γ.ncomp n).dens := by
    unfold GC.mix GC.ncomp GC.smul
    rw [Comp.dens_smul, Comp.dens_smul, smul_smul, ← div_eq_mul_inv]
  refine Comp.measure_ext_lintegral fun F _ => ?_
  rw [GC.lintegral_dens, lintegral_finsetSum_measure]
  simp_rw [heq]
  exact tsum_eq_sum fun n hn => by simp [hT n hn]

/-- The joint optimality and affine value in `prop:str_face` for any nonnegative
measurable family of configuration costs. -/
theorem GC.str_faceE (hc : ∀ n, Measurable (c n)) (ht : Γ.tot = 1)
    (hF : universalE d q s ħ c Γ.dens ≠ ∞)
    (hmin : Γ.energyE ħ c = universalE d q s ħ c Γ.dens)
    (T : Finset ℕ) (hT : ∀ n ∉ T, α n = 0) (hs : ∀ n ∈ T, n ∈ Γ.supp)
    (ha : ∑ n ∈ T, α n = 1) :
    (Γ.mix α).tot = 1 ∧ (Γ.mix α).dens = (∑ n ∈ T, α n • (Γ.ncomp n).dens) ∧
    (Γ.mix α).energyE ħ c ≠ ∞ ∧
    (Γ.mix α).energyE ħ c = universalE d q s ħ c (∑ n ∈ T, α n • (Γ.ncomp n).dens) ∧
    universalE d q s ħ c (∑ n ∈ T, α n • (Γ.ncomp n).dens) =
      ∑ n ∈ T, (α n : ℝ≥0∞) * canonicalE d q s ħ c n (Γ.ncomp n).dens := by
  have ha' : ∑' n, (α n : ℝ≥0∞) = 1 := by
    rw [tsum_eq_sum (s := T) fun n hn => by simp [hT n hn]]
    exact_mod_cast ha
  have hne : T.Nonempty := by
    by_contra! h0
    simp [h0] at ha
  obtain ⟨m, hm, hsmall⟩ := T.exists_min_image (fun n => (Γ n).trace.toNNReal) hne
  have hdom (n : ℕ) : (Γ m).trace.toNNReal * α n ≤ (Γ n).trace.toNNReal := by
    by_cases hn : n ∈ T
    · have hle : α n ≤ 1 := ha ▸ Finset.single_le_sum (f := α) (fun _ _ => bot_le) hn
      exact (mul_le_of_le_one_right bot_le hle).trans (hsmall n hn)
    simp [hT n hn]
  obtain ⟨ht', hfin, hopt⟩ := GC.mix_optimalE hc ht hF hmin ha'
    (trace_toNNReal_ne_zero (hs m hm)) hdom
  have hd := Γ.mix_dens_finite T hT
  rw [hd] at hopt
  refine ⟨ht', hd, hfin, hopt, ?_⟩
  rw [← hopt, GC.energyE_eq_tsum]
  have hcomp (n : ℕ) : (Γ.mix α n).energyE ħ c = α n * (Γ.ncomp n).energyE ħ c := by
    unfold GC.mix GC.smul GC.ncomp
    rw [Comp.energyE_smul, Comp.energyE_smul, ← mul_assoc, ← ENNReal.coe_mul, ← div_eq_mul_inv]
  simp_rw [hcomp]
  rw [tsum_eq_sum (s := T) fun n hn => by simp [hT n hn]]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨_, hd', he⟩ := (convex_hull hF ht rfl hmin).2.2.2 n (trace_toNNReal_ne_zero (hs n hn))
  unfold GC.ncomp
  rw [hd', he]

/-- Each occupied sector realizes both the canonical and the grand-canonical
minimum at its own normalized density, including the vacuum. -/
theorem GC.componentE (hc : ∀ n, Measurable (c n)) (ht : Γ.tot = 1)
    (hF : universalE d q s ħ c Γ.dens ≠ ∞)
    (hmin : Γ.energyE ħ c = universalE d q s ħ c Γ.dens)
    {n : ℕ} (hn : n ∈ Γ.supp) :
    (Γ.ncomp n).trace = 1 ∧
    (Γ.ncomp n).energyE ħ c = canonicalE d q s ħ c n (Γ.ncomp n).dens ∧
    universalE d q s ħ c (Γ.ncomp n).dens = canonicalE d q s ħ c n (Γ.ncomp n).dens := by
  obtain ⟨htr, hd, he⟩ := (convex_hull hF ht rfl hmin).2.2.2 n (trace_toNNReal_ne_zero hn)
  refine ⟨htr, ?_, ?_⟩
  · unfold GC.ncomp
    rw [hd, he]
  · have h := GC.str_faceE hc ht hF hmin (α := fun m => if m = n then 1 else 0)
      {n} (by simp) (by simpa using hn) (by simp)
    simpa using h.2.2.2.2

end GCOT
