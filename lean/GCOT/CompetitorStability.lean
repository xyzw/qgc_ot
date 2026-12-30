import GCOT.TentEnergy
import GCOT.AmplitudeDrop
import GCOT.SectorSavings

/-!
# Stability for arbitrary competitors

Theorem `thm:fer_stability`. The reference can be selected from a different
minimizer in each sector. We realize every strict lower bound on the desired
gain at a sufficiently large but finite mixing weight. The two amplitudes in
the variation have the same combined law as the original pair.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT
noncomputable section

variable {d q n : ℕ} {s : Stat} {v w : (Fin n → Pt d q) → ℝ}
variable {R a : ℝ} {c : ℝ≥0}

namespace Tent

lemma residual (p : Params R a c) (hv : RealWave s v) (hw : RealWave .boson w)
    (hb : ∀ z, 0 ≤ w z) : RealWave .boson (fun z => H R a (v z) (w z)) where
  meas := by
    have := hv.meas
    have := hw.meas
    unfold H
    fun_prop
  sym := fun π z => by
    have h : |v (z ∘ π)| = |v z| := by
      rcases s.sgn_cases π with h|h
      · rw [(hv.sym_real π z).1 h]
      · rw [(hv.sym_real π z).2 h, abs_neg]
    change (H R a (v (z ∘ π)) (w (z ∘ π)) : ℂ) = 1 * (H R a (v z) (w z) : ℂ)
    rw [one_mul, (hw.sym_real π z).1 rfl]
    simp only [H, h]
  fin := by
    refine ne_top_of_le_ne_top hw.fin (lintegral_mono fun z => ?_)
    rw [Flow.enorm_real_sq, Flow.enorm_real_sq]
    obtain ⟨h1,h2⟩ := bounds p.lo p.hi (hb z) R (v z)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h1 h2 2)

lemma first (p : Params R a c) (hv : RealWave s v) (hw : RealWave .boson w)
    (hb : ∀ z, 0 ≤ w z) : RealWave s (fun z => F R a c (v z) (w z)) where
  meas := by
    have := hv.meas
    have := hw.meas
    have hy : Measurable fun z => Y R a c (v z) (w z) := by
      unfold Y L H
      fun_prop
    exact Measurable.ite (measurableSet_lt hv.meas measurable_const) hy.neg hy
  sym := fun π z => by
    dsimp only
    rw [(hw.sym_real π z).1 rfl]
    rcases s.sgn_cases π with h|h
    · rw [h, one_mul, (hv.sym_real π z).1 h]
    · rw [h, neg_one_mul, (hv.sym_real π z).2 h, odd p (hb z), Complex.ofReal_neg]
  fin := by
    have hu := hv.const_mul √c
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu.fin,hw.fin⟩) ?_
    rw [← lintegral_add_left (hu.meas.eNorm.pow_const 2)]
    refine lintegral_mono fun z => ?_
    simp only [Flow.enorm_real_sq, mul_pow, Real.sq_sqrt c.coe_nonneg]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
      (norm_eq p (hb z) (v z)))

lemma law (p : Params R a c) (hv : RealWave s v) (hw : RealWave .boson w)
    (hb : ∀ z, 0 ≤ w z) :
    (first p hv hw hb).comp.law + (residual p hv hw hb).comp.law =
      (hv.comp.smul c).law + hw.comp.law := by
  have hu := hv.const_mul √c
  have hf := first p hv hw hb
  rw [← (hv.const_mul_same c).1, hf.law, RealWave.law, hu.law, hw.law,
    ← withDensity_add_left (by have := hf.meas; fun_prop),
    ← withDensity_add_left (by have := hu.meas; fun_prop)]
  congr 1
  ext1 z
  rw [Pi.add_apply, Pi.add_apply, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), mul_pow, Real.sq_sqrt c.coe_nonneg,
    norm_eq p (hb z)]

/-- Lift the two scalar amplitudes back to the competitor's purification. -/
lemma replace (p : Params R a c) (hv : RealWave s v) (hvr : ConfReg v)
    (B : Comp d q s n) (hk : B.kinetic ≠ ∞) {δ : ℝ}
    (hd : 0 < δ) (hc : 36*R^2 ≤ δ*c) {g : ℝ≥0∞}
    (hg : g + ENNReal.ofReal (2*a+a^2+δ) * truncFisher (2*R) B.amp v ≤
      ENNReal.ofReal (4*a) * truncFisher R B.amp v) :
    ∃ D : Comp d q s n, D.law = (hv.comp.smul c).law + B.law ∧
      D.kinetic + g ≤ (hv.comp.smul c).kinetic + B.kinetic := by
  have hf := first p hv B.amp_wave B.amp_nonneg
  have hh := residual p hv B.amp_wave B.amp_nonneg
  obtain ⟨D, hl, he⟩ := B.dropAmp hk hh fun z => bounds p.lo p.hi (B.amp_nonneg z) R (v z)
  refine ⟨hf.comp.add D, ?_, ?_⟩
  · rw [Comp.law_add, hl, law p hv B.amp_wave B.amp_nonneg, B.amp_law]
  have h := kinetic p hv B.amp_wave hvr (B.amp_reg hk) B.amp_nonneg hf hh hd hc
  rw [ENNReal.ofReal_coe_nnreal, ← Comp.kinetic_smul] at h
  let e := ENNReal.ofReal (2*a+a^2+δ) * truncFisher (2*R) B.amp v
  have he' : e ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (truncFisher_fin hvr (B.amp_reg hk) _)
  have hs : hf.comp.kinetic + hh.comp.kinetic + g ≤
      (hv.comp.smul c).kinetic + B.amp_wave.comp.kinetic := by
    apply (ENNReal.add_le_add_iff_right he').mp
    rw [add_assoc (hf.comp.kinetic + hh.comp.kinetic)]
    exact (add_le_add le_rfl hg).trans h
  have hf' : B.amp_wave.comp.kinetic ≠ ∞ := ne_top_of_le_ne_top hk B.amp_kinetic_le
  rw [Comp.kinetic_add]
  apply (ENNReal.add_le_add_iff_right hf').mp
  calc
    _ = hf.comp.kinetic + (D.kinetic + B.amp_wave.comp.kinetic) + g := by ac_rfl
    _ ≤ hf.comp.kinetic + (B.kinetic + hh.comp.kinetic) + g := by gcongr
    _ = hf.comp.kinetic + hh.comp.kinetic + g + B.kinetic := by ac_rfl
    _ ≤ (hv.comp.smul c).kinetic + B.amp_wave.comp.kinetic + B.kinetic := by gcongr
    _ = _ := by ac_rfl

end Tent

variable {ħ : ℝ} {W : X d → ℝ≥0∞} {ρ : Measure (X d)}

/-- Membership in the set of normalized real occupied waves of the paper.
The positive part is witnessed by a decomposition in the purification model. -/
def OccupiedReal (s : Stat) (ħ : ℝ) (W : X d → ℝ≥0∞) (ρ : Measure (X d))
    (v : (Fin n → Pt d q) → ℝ) : Prop :=
  0 < n ∧ ∃ (A : GC d q s) (hv : RealWave s v) (ε : ℝ≥0),
    A.IsMinimizer ħ W ∧ A.dens = ρ ∧ hv.comp.trace = 1 ∧ ε ≠ 0 ∧ (A n).HasPart ε hv.comp

/-- A quarter of the sector contribution in the all-competitor stability inequality.
An empty family of references contributes zero. -/
def Comp.stabilityGain (ħ : ℝ) (W : X d → ℝ≥0∞) (ρ : Measure (X d))
    (B : Comp d q s n) : ℝ≥0∞ :=
  ⨆ v : (Fin n → Pt d q) → ℝ, ⨆ _ : OccupiedReal s ħ W ρ v,
    ⨆ R : ℝ, ⨆ _ : 0 < R, fisherGain (truncFisher R B.amp v) (truncFisher (2*R) B.amp v)

lemma OccupiedReal.fisher_le (ho : OccupiedReal s ħ W ρ v) (B : Comp d q s n)
    (hf : fisher B.amp v ≠ ∞) : fisher B.amp v ≤ B.stabilityGain ħ W ρ := by
  have ho' := ho
  obtain ⟨_,_,hv,_⟩ := ho'
  exact le_iSup_of_le v (le_iSup_of_le ho (iSup_fisherGain hv.meas B.amp_wave.meas hf).ge)

lemma OccupiedReal.saves (ho : OccupiedReal s ħ W ρ v) (hħ : ħ ≠ 0) (B : Comp d q s n)
    (hk : B.kinetic ≠ ∞) (hR : 0 < R) {g : ℝ≥0∞}
    (hg : g < fisherGain (truncFisher R B.amp v) (truncFisher (2*R) B.amp v)) :
    B.Saves ħ W ρ g := by
  obtain ⟨_, A, hv, ε, hA, hρ, _, hε, C, hC⟩ := ho
  have hvr : ConfReg v := by
    apply hv.reg
    have hkA := Comp.kinetic_ne_top_of_energy hħ (hA.comp_energy_ne_top n)
    rw [hC.2, Comp.kinetic_add, Comp.kinetic_smul] at hkA
    have hε0 : (ε : ℝ≥0∞) ≠ 0 := by simpa using hε
    intro htop
    exact hkA (by rw [htop, ENNReal.mul_top hε0, add_top])
  obtain ⟨a, δ, ha, ha1, hd, hs⟩ := exists_gain_slack
    (truncFisher_mono B.amp v (by linarith : R ≤ 2*R))
    (truncFisher_fin hvr (B.amp_reg hk) _) hg
  let c : ℝ≥0 := ⟨1 + 16*R^2 + 36*R^2/δ, by positivity⟩
  have hc : (c : ℝ) = 1 + 16*R^2 + 36*R^2/δ := rfl
  have hc1 : 1 ≤ (c : ℝ) := by
    rw [hc]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hc2 : 16*R^2 ≤ (c : ℝ) := by
    rw [hc]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by norm_num)) (by positivity)
  have hp : Tent.Params R a c := ⟨hR, ha, ha1, hc1, hc2⟩
  have hc3 : 36*R^2 ≤ δ*c := by
    rw [mul_comm δ, ← div_le_iff₀ hd, hc]
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨D, hD, he⟩ := Tent.replace hp hv hvr B hk hd hc3 hs
  let k := c/ε
  have heq : k * ε = c := div_mul_cancel₀ _ hε
  refine ⟨A, k, (C.smul k).add D, hA, hρ, ?_, ?_⟩
  · rw [Comp.law_add, hD, Comp.law_smul, Comp.law_smul, Comp.law_smul, hC.1, Comp.law_add,
      Comp.law_smul, smul_add, smul_smul, heq, add_assoc]
  · rw [Comp.kinetic_add, add_assoc]
    refine (add_le_add le_rfl he).trans_eq ?_
    rw [Comp.kinetic_smul, Comp.kinetic_smul, Comp.kinetic_smul, hC.2, Comp.kinetic_add,
      Comp.kinetic_smul, mul_add, ← mul_assoc, ← ENNReal.coe_mul, heq, add_assoc]

lemma Comp.stabilityGain_le (hħ : ħ ≠ 0) (B : Comp d q s n) (hk : B.kinetic ≠ ∞) :
    B.stabilityGain ħ W ρ ≤ ⨆ g : {g // B.Saves ħ W ρ g}, g.val := by
  refine iSup_le fun v => iSup_le fun ho => iSup_le fun R => iSup_le fun hR => ?_
  by_contra! h
  obtain ⟨g, h1, h2⟩ := exists_between h
  exact h1.not_ge (le_iSup (fun g : {g // B.Saves ħ W ρ g} => g.val)
    ⟨g, ho.saves hħ B hk hR h2⟩)

/-- **Stability for arbitrary competitors** (`thm:fer_stability`). The lower
bound uses the optimal value and sums the suprema over all minimizers and radii.
The additive form also covers an infinite competitor energy. -/
theorem GC.fer_stability (hħ : ħ ≠ 0) (hw : Measurable W) (Γ : GC d q s) (h1 : Γ.tot = 1) :
    GC.universalF d q s ħ W Γ.dens + ENNReal.ofReal (ħ^2) *
      ∑' n, (Γ n).stabilityGain ħ W Γ.dens ≤ Γ.energy ħ W := by
  by_cases hfin : Γ.energy ħ W = ∞
  · rw [hfin]; exact le_top
  by_cases hex : ∃ A : GC d q s, A.IsMinimizer ħ W ∧ A.dens = Γ.dens
  · obtain ⟨A, hA, hρ⟩ := hex
    have hk (n : ℕ) : (Γ n).kinetic ≠ ∞ := by
      refine Comp.kinetic_ne_top_of_energy hħ (w := W) fun ht => hfin ?_
      rw [GC.energy_eq_tsum]
      exact tsum_eq_top_of_eq_top ⟨n, ht⟩
    have h := hA.sector_savings hw h1 hρ.symm
    rw [hA.energy_eq, hρ] at h
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun n => (Γ n).stabilityGain_le hħ (hk n)) bot_le)) h
  · have hz (n : ℕ) : (Γ n).stabilityGain ħ W Γ.dens = 0 := by
      refine nonpos_iff_eq_zero.mp (iSup_le fun v => iSup_le fun ho => ?_)
      obtain ⟨_, A, _, _, hA, hρ, _⟩ := ho
      exact (hex ⟨A,hA,hρ⟩).elim
    simp only [hz, tsum_zero, mul_zero, add_zero]
    exact iInf_le_of_le Γ (iInf_le_of_le h1 (iInf_le_of_le rfl le_rfl))

end
end GCOT
