import GCOT.DualExcess
import GCOT.DualInterior
import GCOT.Face

/-!
# Splitting an occupied sector (`cor:dual_split`)

Independently choose one of two groups for each particle. The two
marginals together have the initial density, twice the trace, and at
most the initial kinetic energy. Each pair remains together with
probability one half. Renormalization changes only the scale of the
density, so a support on the mass ray suffices.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace GCOT

variable {d q n : ℕ} {s : Stat} {w : X d → ℝ≥0∞} {ħ e : ℝ}

/-- Two identically distributed groups formed by independent fair coins. -/
theorem Comp.half_split (C : Comp d q s n) (ħ : ℝ)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) :
    ∃ R : GC d q s, R.tot = C.trace + C.trace ∧ R.dens = C.dens ∧
      R.energy ħ w + 2⁻¹ * C.cost w ≤ C.energy ħ w := by
  let a : ℝ≥0 := 2⁻¹
  have ha : (a : ℝ≥0∞) = 2⁻¹ := ENNReal.coe_inv_two
  have habs : |Real.sqrt (a : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    norm_num [a]
  obtain ⟨D,ht,hd,he⟩ := Removal.sector C ħ hw hwe
    (a := fun _ => Real.sqrt (a : ℝ)) measurable_const (fun _ => habs)
  simp only [Real.sq_sqrt a.coe_nonneg, ENNReal.ofReal_coe_nnreal, ha] at hd he
  refine ⟨D.add D, by rw [GC.tot_add,ht], ?_, ?_⟩
  · refine Comp.measure_ext_lintegral fun φ hφ => ?_
    rw [GC.dens_add, lintegral_add_measure, hd φ hφ, lintegral_const_mul _ hφ,
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hk : (∑ i, kinOne C.μ i (fun z => (Real.sqrt (a : ℝ) : ℂ) * C.ψ z)) =
      2⁻¹ * C.kinetic := by
    rw [← ha]
    exact C.kinetic_smul a
  have hc : (∫⁻ p, (2⁻¹ : ℝ≥0∞) * 2⁻¹ * w (p.1 - p.2) ∂C.pair) = 2⁻¹ * C.cost w := by
    rw [lintegral_const_mul _ (by fun_prop), ← C.two_mul_cost_eq_pair hw hwe,
      mul_assoc, ← mul_assoc (2⁻¹ : ℝ≥0∞) 2, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  rw [hk,hc] at he
  have hD : D.energy ħ w ≤
      2⁻¹ * (ENNReal.ofReal (ħ^2) * C.kinetic + 2⁻¹ * C.cost w) := by
    rw [mul_add, mul_left_comm (2⁻¹ : ℝ≥0∞) (ENNReal.ofReal _)]
    exact he
  refine (add_le_add ((GC.energy_add_le ħ hw D D).trans (add_le_add hD hD)) le_rfl).trans_eq ?_
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul, add_assoc, ← add_mul,
    ENNReal.inv_two_add_inv_two, one_mul]
  rfl

namespace GC

variable {Γ : GC d q s} {ρ : Measure (X d)}

/-- The part of the state outside sector n. -/
private lemma remainder (Γ : GC d q s) (n : ℕ) (ħ : ℝ) (w : X d → ℝ≥0∞) :
    ∃ B : GC d q s, B.tot + (Γ n).trace = Γ.tot ∧ B.dens + (Γ n).dens = Γ.dens ∧
      B.energy ħ w + (Γ n).energy ħ w = Γ.energy ħ w := by
  let B : GC d q s := fun j => if j = n then Comp.zero d q s j else Γ j
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [← tot_single n (Γ n)]
    unfold tot
    rw [← tsum_add]
    refine tsum_congr fun j => ?_
    by_cases hj : j = n
    · subst j; simp [B, single_same]
    · simp [B, hj, single_ne hj]
  · rw [← dens_single n (Γ n)]
    unfold dens
    rw [Measure.sum_add_sum]
    congr 1
    funext j
    by_cases hj : j = n
    · subst j; simp [B, single_same]
    · simp [B, hj, single_ne hj]
  · rw [← energy_single ħ w n (Γ n)]
    simp only [energy_eq_tsum]
    rw [← tsum_add]
    refine tsum_congr fun j => ?_
    by_cases hj : j = n
    · subst j; simp [B, single_same, Comp.energy]
    · simp [B, hj, single_ne hj, Comp.energy]

/-- Normalizing a competitor of the same density and larger trace costs
at most `-e` per extra unit of trace in the supporting inequality. -/
theorem RaySupport.extra_trace (hs : RaySupport q s ħ w ρ e)
    {R : GC d q s} (hd : R.dens = ρ) {a : ℝ≥0∞} (ha : a ≠ ∞)
    (ht : R.tot = 1 + a) (he : R.energy ħ w ≠ ∞) :
    (universalF d q s ħ w ρ).toReal + e * a.toReal ≤ (R.energy ħ w).toReal := by
  let c := (1 + a)⁻¹.toNNReal
  have hp : 1 + a ≠ 0 := by simp
  have hf : 1 + a ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ha⟩
  have hc : (c : ℝ≥0∞) = (1 + a)⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hp)
  have hub : universalF d q s ħ w (ENNReal.ofReal (c : ℝ) • ρ) ≤ (c : ℝ≥0∞) * R.energy ħ w := by
    refine iInf_le_of_le (R.smul fun _ => c) (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
    · rw [tot_smul_const, hc, ht, ENNReal.inv_mul_cancel hp hf]
    · rw [dens_smul_const, hd, ENNReal.ofReal_coe_nnreal, ENNReal.smul_def]
    · rw [energy_smul_const]
  have hfin := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := c)) he
  have h := (hs (c : ℝ) c.coe_nonneg (ne_top_of_le_ne_top hfin hub)).trans
    (ENNReal.toReal_mono hfin hub)
  have hcr : (c : ℝ) = (1 + a.toReal)⁻¹ := by
    rw [← ENNReal.coe_toReal,hc,ENNReal.toReal_inv,ENNReal.toReal_add ENNReal.one_ne_top ha,
      ENNReal.toReal_one]
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,hcr] at h
  have hpos : 0 < 1 + a.toReal := by positivity
  field_simp at h
  linarith

/-- Replacing just one block by an unnormalized grand-canonical competitor
of the same density. Only the excess trace contributes to the intercept. -/
theorem RaySupport.replace_sector (hs : RaySupport q s ħ w Γ.dens e)
    (h : Γ.IsMinimizer ħ w) (hw : Measurable w) {R : GC d q s} {a : ℝ≥0∞} (ha : a ≠ ∞)
    (ht : R.tot = (Γ n).trace + a) (hd : R.dens = (Γ n).dens)
    (he : R.energy ħ w ≠ ∞) :
    ((Γ n).energy ħ w).toReal + e * a.toReal ≤ (R.energy ħ w).toReal := by
  obtain ⟨B,hB,hD,hE⟩ := remainder Γ n ħ w
  have hb : B.energy ħ w ≠ ∞ := (ENNReal.add_ne_top.mp (hE.trans_ne h.energy_fin)).1
  have hf := ENNReal.add_ne_top.mpr ⟨hb,he⟩
  have ht' : (B.add R).tot = 1 + a := by rw [tot_add,ht,← add_assoc,hB,h.tot_eq]
  have hd' : (B.add R).dens = Γ.dens := by rw [dens_add,hd,hD]
  have hle := energy_add_le ħ hw B R
  have key := (hs.extra_trace hd' ha ht' (ne_top_of_le_ne_top hf hle)).trans
    (ENNReal.toReal_mono hf hle)
  rw [← h.energy_eq, ← hE, ENNReal.toReal_add hb (h.comp_energy_ne_top n),
    ENNReal.toReal_add hb he] at key
  linarith

/-- The unnormalized interaction estimate in `cor:dual_split`. This also
covers empty sectors. -/
theorem RaySupport.dual_split (hs : RaySupport q s ħ w Γ.dens e)
    (h : Γ.IsMinimizer ħ w) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (n : ℕ) :
    ((Γ n).cost w).toReal ≤ -2 * e * (Γ n).trace.toReal := by
  obtain ⟨R,ht,hd,he⟩ := (Γ n).half_split ħ hw hwe
  have hf := h.comp_energy_ne_top n
  obtain ⟨hR,hC⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hf he)
  have h₁ := hs.replace_sector h hw (Γ n).trace_ne_top ht hd hR
  have h₂ := ENNReal.toReal_mono hf he
  rw [ENNReal.toReal_add hR hC, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat] at h₂
  linarith

/-- The expectation of the interaction in any normalized occupied sector
is bounded by the same constant `-2e`. -/
theorem RaySupport.dual_split_normalized (hs : RaySupport q s ħ w Γ.dens e)
    (h : Γ.IsMinimizer ħ w) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hn : n ∈ Γ.supp) : ((Γ.ncomp n).cost w).toReal ≤ -2 * e := by
  rw [ncomp, Comp.cost_smul, ENNReal.coe_inv (trace_toNNReal_ne_zero hn), coe_trace_toNNReal,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div,
    div_le_iff₀ (ENNReal.toReal_pos hn (Γ n).trace_ne_top)]
  exact hs.dual_split h hw hwe n

/-- A supporting functional supplies the same estimate through its intercept. -/
theorem Supports.dual_split {S : Submodule ℝ (X d → ℝ)} {ℓ : S →ₗ[ℝ] ℝ}
    (hs : Supports q s ħ w Γ.dens ℓ) (h1 : (1 : X d → ℝ) ∈ S)
    (h : Γ.IsMinimizer ħ w) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hn : n ∈ Γ.supp) :
    ((Γ.ncomp n).cost w).toReal ≤ -2 * ((universalF d q s ħ w Γ.dens).toReal - ℓ ⟨1,h1⟩) :=
  (hs.raySupport h1).dual_split_normalized h hw hwe hn

end GC

/-- Interaction between the particles in I and the particles outside I. -/
def crossInteraction (w : X d → ℝ≥0∞) (I : Finset (Fin n)) (z : Fin n → Pt d q) : ℝ≥0∞ :=
  ∑ i ∈ I, ∑ j ∈ Iᶜ, w ((z i).1 - (z j).1)

private lemma pairSum_partition (hwe : ∀ x, w (-x) = w x)
    (I : Finset (Fin n)) (z : Fin n → Pt d q) :
    pairSum w Finset.univ z =
      pairSum w I z + pairSum w Iᶜ z + 2 * crossInteraction w I z := by
  have split (S : Finset (Fin n)) :
      (∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, w ((z i).1 - (z j).1)) =
      pairSum w S z + crossInteraction w S z := by
    unfold pairSum crossInteraction
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h : Finset.univ.erase i = S.erase i ∪ Sᶜ := by
      ext j
      by_cases hji : j = i
      · subst j; simp [hi]
      · by_cases hj : j ∈ S <;> simp [hj,hji]
    rw [h,Finset.sum_union]
    exact Finset.disjoint_left.mpr fun j hj hnj =>
      (Finset.mem_compl.mp hnj) (Finset.mem_of_mem_erase hj)
  have eq : crossInteraction w Iᶜ z = crossInteraction w I z := by
    unfold crossInteraction
    rw [compl_compl,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hwe, neg_sub]
  unfold pairSum at *
  rw [← Finset.sum_add_sum_compl I,split,split,eq,two_mul]
  ac_rfl

/-- For a fixed partition the kinetic energies of both marginals sum to
at most the original kinetic energy. Precisely the cross interaction is lost. -/
theorem Comp.partition_split (C : Comp d q s n) (ħ : ℝ)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (I : Finset (Fin n)) :
    ∃ R : GC d q s, R.tot = C.trace + C.trace ∧ R.dens = C.dens ∧
      R.energy ħ w + C.ex (crossInteraction w I) ≤ C.energy ħ w := by
  have adm (S : Finset (Fin n)) : s.Adm S C.ψ := by
    cases s with
    | boson => trivial
    | fermion => exact fun π _ => C.symm π
  obtain ⟨A,ha,da,ca,ka⟩ := exists_comp s C.μ I C.meas C.fin (adm I)
  obtain ⟨B,hb,db,cb,kb⟩ := exists_comp s C.μ Iᶜ C.meas C.fin (adm Iᶜ)
  refine ⟨(GC.single _ A).add (GC.single _ B), ?_, ?_, ?_⟩
  · rw [GC.tot_add,GC.tot_single,GC.tot_single,ha,hb]
    rfl
  · rw [GC.dens_add,GC.dens_single,GC.dens_single]
    refine Comp.measure_ext_lintegral fun φ hφ => ?_
    rw [lintegral_add_measure,da φ hφ,db φ hφ,C.lintegral_dens hφ,
      ← expect_add _ C.meas (measurable_oneSum hφ _)]
    exact congrArg (expect C.μ C.ψ) (funext fun z => Finset.sum_add_sum_compl I (fun i => φ (z i).1))
  have hkin : A.kinetic + B.kinetic ≤ C.kinetic :=
    (add_le_add ka kb).trans_eq (Finset.sum_add_sum_compl I (fun i => kinOne C.μ i C.ψ))
  have hcost : A.cost w + B.cost w + C.ex (crossInteraction w I) = C.cost w := by
    apply (ENNReal.mul_right_inj (a := 2) (by norm_num) (by norm_num)).mp
    rw [mul_add,mul_add,ca w hw hwe,cb w hw hwe,C.two_mul_cost hw hwe]
    unfold Comp.ex
    rw [← expect_add _ C.meas (measurable_pairSum hw _),
      ← expect_const_mul _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
      ← expect_add _ C.meas ((measurable_pairSum hw I).fun_add (measurable_pairSum hw Iᶜ))]
    exact congrArg (expect C.μ C.ψ) (funext fun z => (pairSum_partition hwe I z).symm)
  refine (add_le_add (GC.energy_add_le ħ hw _ _) le_rfl).trans ?_
  rw [GC.energy_single,GC.energy_single]
  unfold Comp.energy
  rw [add_add_add_comm, ← mul_add, add_assoc, hcost]
  exact add_le_add (mul_le_mul_right hkin _) le_rfl

/-- `eq:dual_split` with G = 1 for every fixed partition in an occupied sector. -/
theorem GC.RaySupport.crossInteraction_le {Γ : GC d q s} (hs : RaySupport q s ħ w Γ.dens e)
    (h : Γ.IsMinimizer ħ w) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (I : Finset (Fin n)) :
    ((Γ n).ex (crossInteraction w I)).toReal ≤ -e * (Γ n).trace.toReal := by
  obtain ⟨R,ht,hd,he⟩ := (Γ n).partition_split ħ hw hwe I
  have hf := h.comp_energy_ne_top n
  obtain ⟨hR,hC⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hf he)
  have h₁ := hs.replace_sector h hw (Γ n).trace_ne_top ht hd hR
  have h₂ := ENNReal.toReal_mono hf he
  rw [ENNReal.toReal_add hR hC] at h₂
  linarith

namespace GC

/-- Both unweighted bounds with a single constant fixed by the left mass
derivative. This only assumes the finite ray, including when the density
has zeros or no ordinary representing potential. -/
theorem FiniteRay.dual_split {ρ : Measure (X d)} {f : X d → ℝ}
    (hr : FiniteRay q s ħ w ρ) (hf : SqrtDens f ρ) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) :
    let e := (universalF d q s ħ w ρ).toReal - (removalRate q s ħ w ρ 1).toReal
    RaySupport q s ħ w ρ e ∧ e ≤ 0 ∧
      ∀ Γ : GC d q s, Γ.IsMinimizer ħ w → Γ.dens = ρ →
        ∀ n ∈ Γ.supp, ((Γ.ncomp n).cost w).toReal ≤ -2 * e ∧
          ∀ I : Finset (Fin n), ((Γ.ncomp n).ex (crossInteraction w I)).toReal ≤ -e := by
  intro e
  obtain ⟨ℓ,hs,he⟩ := ((hr.interior hf hħ hw hwe).minimum ⟨1,hf.one_mem⟩).1
  have hs' : RaySupport q s ħ w ρ e := by
    unfold e
    rw [← he]
    exact hs.raySupport hf.one_mem
  refine ⟨hs', hs'.nonpos, ?_⟩
  intro Γ h hd n hn
  have hR : RaySupport q s ħ w Γ.dens e := by rw [hd]; exact hs'
  refine ⟨hR.dual_split_normalized h hw hwe hn, fun I => ?_⟩
  rw [ncomp, Comp.ex_smul, ENNReal.coe_inv (trace_toNNReal_ne_zero hn), coe_trace_toNNReal,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div,
    div_le_iff₀ (ENNReal.toReal_pos hn (Γ n).trace_ne_top)]
  exact hR.crossInteraction_le h hw hwe I

end GC
end GCOT
