import GCOT.Master

/-!
# The components of a minimizer are optimal

`prop:str_face` of the paper: the convex combinations of the normalized components of a minimizer
are minimizers for their own densities.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

lemma GC.energy_smul_const (ħ : ℝ) (w : X d → ℝ≥0∞) (c : ℝ≥0) (Γ : GC d q s) :
    (Γ.smul fun _ => c).energy ħ w = c * Γ.energy ħ w := by
  rw [GC.energy_eq_tsum, GC.energy_eq_tsum, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => Comp.energy_smul ħ w c (Γ n)

lemma GC.tot_smul_const (c : ℝ≥0) (Γ : GC d q s) : (Γ.smul fun _ => c).tot = c * Γ.tot := by
  unfold GC.tot GC.smul
  simp_rw [Comp.trace_smul]
  exact ENNReal.tsum_mul_left

lemma GC.dens_smul_const (c : ℝ≥0) (Γ : GC d q s) : (Γ.smul fun _ => c).dens = c • Γ.dens := by
  refine Measure.ext fun A hA => ?_
  unfold GC.dens GC.smul
  simp_rw [Comp.dens_smul]
  rw [Measure.sum_apply _ hA, smul_apply, Measure.sum_apply _ hA]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.tsum_mul_left

/-- The state `∑ₙ αₙ Γ̂ₙ`, where `Γ̂ₙ = Γₙ / Tr(Γₙ)`. -/
noncomputable def GC.mix (Γ : GC d q s) (α : ℕ → ℝ≥0) : GC d q s :=
  Γ.smul fun n => α n / (Γ n).trace.toNNReal

/-- The normalized component `Γ̂ₙ`. -/
noncomputable def GC.ncomp (Γ : GC d q s) (n : ℕ) : Comp d q s n :=
  (Γ n).smul ((Γ n).trace.toNNReal)⁻¹

/-- The canonical functional `F^ħ_n(ρ)`. -/
noncomputable def canonicalF (d q : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞) (n : ℕ)
    (ρ : Measure (X d)) : ℝ≥0∞ :=
  ⨅ (C : Comp d q s n) (_ : C.trace = 1) (_ : C.dens = ρ), C.energy ħ w

section

variable {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞}

lemma trace_toNNReal_ne_zero {n : ℕ} (hn : n ∈ Γ.supp) : (Γ n).trace.toNNReal ≠ 0 := by
  rw [Ne, ENNReal.toNNReal_eq_zero_iff, not_or]
  exact ⟨hn, (Γ n).trace_ne_top⟩

lemma coe_trace_toNNReal (n : ℕ) : ((Γ n).trace.toNNReal : ℝ≥0∞) = (Γ n).trace :=
  ENNReal.coe_toNNReal (Γ n).trace_ne_top

lemma GC.mix_tot {α : ℕ → ℝ≥0} (hα : ∀ n, α n ≠ 0 → n ∈ Γ.supp) :
    (Γ.mix α).tot = ∑' n, (α n : ℝ≥0∞) := by
  unfold GC.mix GC.tot GC.smul
  refine tsum_congr fun n => ?_
  rw [Comp.trace_smul]
  by_cases h : α n = 0
  · simp [h]
  · have h1 := trace_toNNReal_ne_zero (hα n h)
    have h2 : ((α n / (Γ n).trace.toNNReal : ℝ≥0) : ℝ≥0∞) * ((Γ n).trace.toNNReal : ℝ≥0∞) = α n := by
      rw [← ENNReal.coe_mul, div_mul_cancel₀ _ h1]
    rw [coe_trace_toNNReal] at h2
    exact h2

lemma GC.mix_energy (α : ℕ → ℝ≥0) :
    (Γ.mix α).energy ħ w = ∑' n, (α n : ℝ≥0∞) * (Γ.ncomp n).energy ħ w := by
  rw [GC.energy_eq_tsum]
  refine tsum_congr fun n => ?_
  unfold GC.mix GC.smul GC.ncomp
  rw [Comp.energy_smul, Comp.energy_smul, ← mul_assoc, ← ENNReal.coe_mul, ← div_eq_mul_inv]

/-- **The components are optimal, jointly** (`prop:str_face`). Let `αₙ ≥ 0` with `∑ αₙ = 1` be such
that `ε αₙ ≤ Tr(Γₙ)` for some `ε > 0` (this is the case if finitely many `αₙ` are non-zero, all for
`n` in the support). Then `∑ αₙ Γ̂ₙ` is a minimizer. -/
theorem GC.IsMinimizer.mix (h : Γ.IsMinimizer ħ w) (hw : Measurable w) {α : ℕ → ℝ≥0}
    (hα1 : ∑' n, (α n : ℝ≥0∞) = 1) {ε : ℝ≥0} (hε : ε ≠ 0) (hεα : ∀ n, ε * α n ≤ (Γ n).trace.toNNReal) :
    (Γ.mix α).IsMinimizer ħ w := by
  have hsupp : ∀ n, α n ≠ 0 → n ∈ Γ.supp := by
    intro n hn h0
    have h1 := hεα n
    have h2 : (Γ n).trace.toNNReal = 0 := by
      have h0' : (Γ n).trace = 0 := h0
      rw [h0']; rfl
    rw [h2, nonpos_iff_eq_zero, mul_eq_zero] at h1
    exact h1.elim hε hn
  have htot : (Γ.mix α).tot = 1 := by rw [GC.mix_tot hsupp, hα1]
  -- `ε` times the mixture is a part of `Γ`
  set e : ℕ → ℝ≥0 := fun n => ε * (α n / (Γ n).trace.toNNReal) with he
  have he1 : ∀ n, e n ≤ 1 := by
    intro n
    simp only [he]
    rw [← mul_div_assoc]
    exact div_le_one_of_le₀ (hεα n) bot_le
  have hmix : ∀ n, (Γ.smul e) n = (Γ n).smul (ε * (α n / (Γ n).trace.toNNReal)) := fun n => rfl
  have e1 : (Γ.smul e).tot = ε * (Γ.mix α).tot := by
    unfold GC.tot GC.mix GC.smul
    simp_rw [Comp.trace_smul]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [he]; rw [ENNReal.coe_mul, mul_assoc]
  have e2 : (Γ.smul e).dens = ε • (Γ.mix α).dens := by
    refine Measure.ext fun A hA => ?_
    unfold GC.dens GC.mix GC.smul
    simp_rw [Comp.dens_smul]
    rw [Measure.sum_apply _ hA, smul_apply, Measure.sum_apply _ hA]
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [he]; rw [ENNReal.coe_mul, mul_assoc]
  have e3 : (Γ.smul e).energy ħ w = ε * (Γ.mix α).energy ħ w := by
    rw [GC.energy_eq_tsum, GC.energy_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold GC.mix GC.smul
    rw [Comp.energy_smul, Comp.energy_smul, ← mul_assoc]
    simp only [he]; rw [ENNReal.coe_mul]
  have hε' : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hε
  have hce : ∀ n, (1 - e n) + e n = 1 := fun n => tsub_add_cancel_of_le (he1 n)
  -- `Γ.smul e` is dominated by `Γ`
  have d1 : ε • (Γ.mix α).dens Set.univ ≤ Γ.dens Set.univ := by
    have : (ε • (Γ.mix α).dens) Set.univ ≤ Γ.dens Set.univ := by
      rw [← e2]
      unfold GC.dens GC.smul
      rw [Measure.sum_apply _ MeasurableSet.univ, Measure.sum_apply _ MeasurableSet.univ]
      refine tsum_le_tsum fun n => ?_
      simp only [Comp.dens_smul, smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact mul_le_of_le_one_left bot_le (ENNReal.coe_le_one_iff.2 (he1 n))
    simpa [smul_apply] using this
  have d2 : (ε : ℝ≥0∞) * (Γ.mix α).energy ħ w ≤ Γ.energy ħ w := by
    rw [← e3, GC.energy_eq_tsum, GC.energy_eq_tsum]
    refine tsum_le_tsum fun n => ?_
    unfold GC.smul
    rw [Comp.energy_smul]
    exact mul_le_of_le_one_left bot_le (ENNReal.coe_le_one_iff.2 (he1 n))
  refine ⟨htot, ?_, ?_, fun Γ' h1 h2 => ?_⟩
  · intro htop
    rw [htop, ENNReal.smul_def, smul_eq_mul, ENNReal.mul_top hε'] at d1
    exact h.dens_fin (top_le_iff.1 d1)
  · intro htop
    rw [htop, ENNReal.mul_top hε'] at d2
    exact h.energy_fin (top_le_iff.1 d2)
  · have key := h.replace hw (c := fun n => 1 - e n) (e := e) hce (R := Γ'.smul fun _ => ε)
      (by rw [GC.tot_smul_const, h1, e1, htot]) (by rw [GC.dens_smul_const, h2, e2])
    rw [e3, GC.energy_smul_const] at key
    exact (ENNReal.mul_le_mul_iff_right hε' ENNReal.coe_ne_top).1 key

/-- The finite version: `αₙ ≠ 0` for finitely many `n`, all in the support. -/
theorem GC.IsMinimizer.mix_finite (h : Γ.IsMinimizer ħ w) (hw : Measurable w) {α : ℕ → ℝ≥0}
    (T : Finset ℕ) (hT : ∀ n, α n ≠ 0 → n ∈ T) (hTs : ∀ n ∈ T, n ∈ Γ.supp)
    (hα1 : ∑ n ∈ T, α n = 1) : (Γ.mix α).IsMinimizer ħ w := by
  have h1 : ∑' n, (α n : ℝ≥0∞) = 1 := by
    rw [tsum_eq_sum (s := T) fun n hn => by
      by_contra h0
      exact hn (hT n fun h2 => h0 (by rw [h2]; rfl))]
    exact_mod_cast hα1
  have hαle : ∀ n ∈ T, α n ≤ 1 := fun n hn => by
    rw [← hα1]; exact Finset.single_le_sum (fun _ _ => bot_le) hn
  have hne : T.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    simp at hα1
  obtain ⟨n₀, hn₀, hmin⟩ := T.exists_min_image (fun n => (Γ n).trace.toNNReal) hne
  refine h.mix hw h1 (ε := (Γ n₀).trace.toNNReal) (trace_toNNReal_ne_zero (hTs n₀ hn₀)) fun n => ?_
  by_cases hn : α n = 0
  · rw [hn, mul_zero]; exact bot_le
  · have h2 := hT n hn
    calc _ ≤ (Γ n₀).trace.toNNReal * 1 := by gcongr; exact hαle n h2
      _ ≤ _ := by rw [mul_one]; exact hmin n h2

/-- **The components are optimal, separately** (`prop:str_face`): for `n` in the support of a
minimizer, `E(Γ̂ₙ) = F^ħ(ρₙ) = F^ħ_n(ρₙ)`. -/
theorem GC.IsMinimizer.component (h : Γ.IsMinimizer ħ w) (hw : Measurable w) {n : ℕ}
    (hn : n ∈ Γ.supp) :
    (Γ.ncomp n).energy ħ w = GC.universalF d q s ħ w (Γ.ncomp n).dens ∧
    canonicalF d q s ħ w n (Γ.ncomp n).dens = GC.universalF d q s ħ w (Γ.ncomp n).dens := by
  have htr : (Γ.ncomp n).trace = 1 := by
    unfold GC.ncomp
    rw [Comp.trace_smul]
    have h2 : (((Γ n).trace.toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) * ((Γ n).trace.toNNReal : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_mul, inv_mul_cancel₀ (trace_toNNReal_ne_zero hn), ENNReal.coe_one]
    rw [coe_trace_toNNReal] at h2
    exact h2
  set α : ℕ → ℝ≥0 := fun m => if m = n then 1 else 0 with hα
  have hm := h.mix_finite hw (α := α) {n} (fun m hm => by
      by_contra h0
      exact hm (by simp only [hα]; rw [ite_eq_right (by simpa using h0)]))
    (fun m hm => by rw [Finset.mem_singleton.1 hm]; exact hn) (by simp [hα])
  have hmd : (Γ.mix α).dens = (Γ.ncomp n).dens := by
    refine Measure.ext fun A hA => ?_
    unfold GC.dens GC.mix GC.smul GC.ncomp
    simp_rw [Comp.dens_smul]
    rw [Measure.sum_apply _ hA, tsum_eq_single n fun m hm => by simp [hα, hm]]
    simp [hα]
  have hme : (Γ.mix α).energy ħ w = (Γ.ncomp n).energy ħ w := by
    rw [GC.mix_energy, tsum_eq_single n fun m hm => by simp [hα, hm]]
    simp [hα]
  have h1 : (Γ.ncomp n).energy ħ w = GC.universalF d q s ħ w (Γ.ncomp n).dens := by
    rw [← hme, ← hmd]; exact hm.energy_eq
  refine ⟨h1, le_antisymm ?_ ?_⟩
  · rw [← h1]
    exact iInf_le_of_le (Γ.ncomp n) (iInf_le_of_le htr (iInf_le_of_le rfl le_rfl))
  · refine le_iInf fun C => le_iInf fun hC1 => le_iInf fun hC2 => ?_
    refine iInf_le_of_le (GC.single n C) (iInf_le_of_le (by rw [GC.tot_single, hC1])
      (iInf_le_of_le (by rw [GC.dens_single, hC2]) ?_))
    rw [GC.energy_single]

/-- The value of the functional at a convex combination (`prop:str_face`):
`F^ħ(∑ αₙ ρₙ) = ∑ αₙ F^ħ_n(ρₙ)`. -/
theorem GC.IsMinimizer.affine (h : Γ.IsMinimizer ħ w) (hw : Measurable w) {α : ℕ → ℝ≥0}
    (hα1 : ∑' n, (α n : ℝ≥0∞) = 1) {ε : ℝ≥0} (hε : ε ≠ 0)
    (hεα : ∀ n, ε * α n ≤ (Γ n).trace.toNNReal) :
    GC.universalF d q s ħ w (Γ.mix α).dens
      = ∑' n, (α n : ℝ≥0∞) * canonicalF d q s ħ w n (Γ.ncomp n).dens := by
  rw [← (h.mix hw hα1 hε hεα).energy_eq, GC.mix_energy]
  refine tsum_congr fun n => ?_
  by_cases hn : α n = 0
  · simp [hn]
  · have h2 : n ∈ Γ.supp := by
      intro h0
      have h1 := hεα n
      have h3 : (Γ n).trace.toNNReal = 0 := by
        have h0' : (Γ n).trace = 0 := h0
        rw [h0']; rfl
      rw [h3, nonpos_iff_eq_zero, mul_eq_zero] at h1
      exact h1.elim hε hn
    obtain ⟨h3, h4⟩ := h.component hw h2
    rw [h3, h4]

end

end GCOT
