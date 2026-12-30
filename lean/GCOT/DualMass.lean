import GCOT.DualFraction
import GCOT.DualDensity
import GCOT.Face

/-!
# Mass of the dual correction in the particle sectors

The support is sharp on each sector and on its complement. Summing the
von Weizsäcker terms uses the cancellation of the derivatives of the
sector fractions and works without a cutoff in particle number.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace GCOT.GC

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)}
    {Γ : GC d q s} {f : X d → ℝ}

section State
variable {S : Submodule ℝ (X d → ℝ)} {ℓ : S →ₗ[ℝ] ℝ}
/-- Supporting inequality for any unnormalized state whose density is fρ.
For a zero trace the support vanishes in this nonnegative direction. -/
theorem Supports.state_le (hs : Supports q s ħ w ρ ℓ) (h1 : (1 : X d → ℝ) ∈ S)
    (hF : universalF d q s ħ w ρ ≠ ∞) (f : S) (hm : Measurable f.val)
    (hp : ∀ x, 0 ≤ f.val x) (C : GC d q s) (htot : C.tot ≠ ∞)
    (hd : C.dens = ρ.withDensity fun x => ENNReal.ofReal (f.val x))
    (he : C.energy ħ w ≠ ∞) :
    ((universalF d q s ħ w ρ).toReal - ℓ ⟨1,h1⟩) * C.tot.toReal + ℓ f ≤
      (C.energy ħ w).toReal := by
  by_cases hz : C.tot = 0
  · have h0 : (ρ.withDensity fun x => ENNReal.ofReal (f.val x)) = 0 := by
      rw [← hd, ← Measure.measure_univ_eq_zero, dens_univ]
      exact tsum_eq_zero_iff.mpr fun n => by rw [tsum_eq_zero_iff.mp hz n, mul_zero]
    have hd' : removedDens ρ (-f).val 1 = ρ := by
      have hh : (fun x => ENNReal.ofReal (1 - 1 * (-f).val x)) =
          (1 : X d → ℝ≥0∞) + (fun x => ENNReal.ofReal (f.val x)) := by
        ext x
        simp [ENNReal.ofReal_add zero_le_one (hp x)]
      rw [removedDens, hh, withDensity_add_left measurable_one, withDensity_one, h0, add_zero]
    have h := hs (-f) 1 one_pos (by
      intro x
      simp only [one_mul, Submodule.coe_neg, Pi.neg_apply]
      linarith [hp x]) (hd'.symm ▸ hF)
    rw [hd', map_neg, one_mul] at h
    rw [hz, ENNReal.toReal_zero, mul_zero, zero_add]
    linarith [ENNReal.toReal_nonneg (a := C.energy ħ w)]
  let c := (C.tot⁻¹).toNNReal
  have hc : (c : ℝ≥0∞) = C.tot⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hz)
  have ht : (C.smul fun _ => c).tot = 1 := by
    rw [tot_smul_const, hc, ENNReal.inv_mul_cancel hz htot]
  let k := (c : ℝ) • f
  have hd' : (C.smul fun _ => c).dens =
      ρ.withDensity fun x => ENNReal.ofReal (k.val x) := by
    rw [dens_smul_const, hd, ENNReal.smul_def, ← withDensity_smul _ hm.ennreal_ofReal]
    congr 1
    ext x
    simp [k, ENNReal.ofReal_mul c.coe_nonneg]
  have hle : universalF d q s ħ w (ρ.withDensity fun x => ENNReal.ofReal (k.val x)) ≤
      c * C.energy ħ w := by
    refine iInf_le_of_le _ (iInf_le_of_le ht (iInf_le_of_le hd' ?_))
    rw [energy_smul_const]
  have hcf := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := c)) he
  have h := (hs.affine h1 k (fun x => mul_nonneg c.coe_nonneg (hp x))
    (ne_top_of_le_ne_top hcf hle)).trans (ENNReal.toReal_mono hcf hle)
  unfold k at h
  rw [map_smul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] at h
  have hct : (c : ℝ) * C.tot.toReal = 1 := by
    rw [← ENNReal.coe_toReal, ← ENNReal.toReal_mul, hc,
      ENNReal.inv_mul_cancel hz htot, ENNReal.toReal_one]
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ C.tot.toReal from ENNReal.toReal_nonneg)
  linear_combination hh + ((C.energy ħ w).toReal - ℓ f) * hct

/-- Complementary slackness on one component of an optimizer. -/
theorem Supports.sector_eq (hs : Supports q s ħ w Γ.dens ℓ) (h1 : (1 : X d → ℝ) ∈ S)
    (h : Γ.IsMinimizer ħ w) (n : ℕ) (R : S) (hm : Measurable R.val)
    (hp : ∀ x, 0 ≤ R.val x) (hu : ∀ x, R.val x ≤ 1)
    (hd : (Γ n).dens = Γ.dens.withDensity fun x => ENNReal.ofReal (R.val x)) :
    ((universalF d q s ħ w Γ.dens).toReal - ℓ ⟨1,h1⟩) * (Γ n).trace.toReal + ℓ R =
      ((Γ n).energy ħ w).toReal := by
  have hF := h.energy_eq.symm.trans_ne h.energy_fin
  refine le_antisymm (hs.sector_le h1 hF R hm hp (Γ n) hd (h.comp_energy_ne_top n)) ?_
  set c : ℕ → ℝ≥0 := fun k => if k = n then 0 else 1 with hc
  set e : ℕ → ℝ≥0 := fun k => if k = n then 1 else 0 with he
  have hce : ∀ k, (c k : ℝ≥0∞) + e k = 1 := fun k => by
    simp only [hc, he]; split_ifs <;> simp
  have hsum : ∀ g : ℕ → ℝ≥0∞, ∑' k, g k = ∑' k, (c k : ℝ≥0∞) * g k + g n := by
    intro g
    have e1 : g n = ∑' k, (e k : ℝ≥0∞) * g k := by
      rw [tsum_eq_single n fun k hk => by simp [he, hk]]; simp [he]
    rw [e1, ← tsum_add]
    refine tsum_congr fun k => ?_
    rw [← add_mul, hce, one_mul]
  set D := Γ.smul c with hD
  have a1 : Γ.tot = D.tot + (Γ n).trace := by
    unfold GC.tot
    rw [hsum fun k => (Γ k).trace]
    congr 1
    exact tsum_congr fun k => (Comp.trace_smul _ _).symm
  have a2 : ∀ φ : X d → ℝ≥0∞, ∫⁻ x, φ x ∂Γ.dens = ∫⁻ x, φ x ∂D.dens + ∫⁻ x, φ x ∂(Γ n).dens := by
    intro φ
    rw [GC.lintegral_dens, GC.lintegral_dens, hsum fun k => ∫⁻ x, φ x ∂(Γ k).dens]
    congr 1
    refine tsum_congr fun k => ?_
    have : (D k).dens = c k • (Γ k).dens := Comp.dens_smul _ _
    rw [this, lintegral_smul_measure]; rfl
  have a3 : Γ.energy ħ w = D.energy ħ w + (Γ n).energy ħ w := by
    rw [GC.energy_eq_tsum, GC.energy_eq_tsum, hsum fun k => (Γ k).energy ħ w]
    congr 1
    exact tsum_congr fun k => (Comp.energy_smul ħ w _ _).symm
  let u : S := ⟨1,h1⟩
  have hspl : Γ.dens = D.dens + (Γ n).dens := by
    refine Comp.measure_ext_lintegral fun φ _ => ?_
    rw [lintegral_add_measure, a2]
  have hdm : Measurable (u-R).val := measurable_one.sub hm
  have hdp : ∀ x, 0 ≤ (u-R).val x := fun x => sub_nonneg.mpr (hu x)
  have hdD : D.dens = Γ.dens.withDensity fun x => ENNReal.ofReal ((u-R).val x) := by
    have heq : Γ.dens.withDensity (fun x => ENNReal.ofReal ((u-R).val x)) +
        (Γ n).dens = Γ.dens := by
      rw [hd, ← withDensity_add_left hdm.ennreal_ofReal]
      have he : (fun x => ENNReal.ofReal ((u-R).val x)) +
          (fun x => ENNReal.ofReal (R.val x)) = 1 := by
        ext x
        rw [Pi.add_apply, ← ENNReal.ofReal_add (hdp x) (hp x)]
        simp [u]
      rw [he, withDensity_one]
    have hf : (Γ n).dens univ ≠ ∞ := ne_top_of_le_ne_top h.dens_fin (Γ.comp_dens_le n _)
    refine Measure.ext fun A _ => ?_
    apply (ENNReal.add_left_inj (ne_top_of_le_ne_top hf (measure_mono (subset_univ A)))).mp
    exact congrArg (fun μ : Measure (X d) => μ A) (hspl.symm.trans heq.symm)
  have htD : D.tot ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_self_add.trans_eq (a1.symm.trans h.tot_eq))
  have heD : D.energy ħ w ≠ ∞ := ne_top_of_le_ne_top h.energy_fin (le_self_add.trans_eq a3.symm)
  have hD' := hs.state_le h1 hF (u-R) hdm hdp D htD hdD heD
  rw [map_sub] at hD'
  have ht := congrArg ENNReal.toReal (a1.symm.trans h.tot_eq)
  rw [ENNReal.toReal_add htD (Γ n).trace_ne_top, ENNReal.toReal_one] at ht
  have he' := congrArg ENNReal.toReal (a3.symm.trans h.energy_eq)
  rw [ENNReal.toReal_add heD (h.comp_energy_ne_top n)] at he'
  rw [show D.tot.toReal = 1 - (Γ n).trace.toReal by linarith only [ht]] at hD'
  unfold u at hD'
  linarith only [he',hD']

end State
variable {hf : SqrtDens f Γ.dens} {ℓ : hf.multipliers →ₗ[ℝ] ℝ}

private lemma sector_weiz_one (hk : Γ.kinetic ≠ ∞) (hfin : Γ.dens univ ≠ ∞)
    (R : ℕ → hf.multipliers) (hp : ∀ n x, 0 ≤ (R n).val x)
    (hd : ∀ n, (Γ n).dens = Γ.dens.withDensity fun x => ENNReal.ofReal ((R n).val x))
    (c : Fin d)
    (hder : ∀ n, ∀ᵐ x, (trFlow d (coord c)).deriv (fun y => (R n).val y * f y) x =
      (R n).val x * (trFlow d (coord c)).deriv f x + 2 * DualDensity.halfDR Γ c n x) :
    let τ := trFlow d (coord c)
    HasSum (fun n => ∫ x, τ.deriv f x * τ.deriv (fun y => (R n).val y * f y) x)
      (∫ x, τ.deriv f x * τ.deriv f x) := by
  intro τ
  let D := τ.deriv f
  let I := fun x => (D x / f x) ^ 2
  have hD : MemLp D 2 volume := Flow.memLp_two (Flow.measurable_deriv _)
    ((hf.reg c).lintegral_deriv.trans_ne (hf.reg c).en)
  have hm := (hf.meas.pow_const 2).ennreal_ofReal
  have ht : ∀ᵐ x : X d, ENNReal.ofReal (f x ^ 2) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun x => (ENNReal.ofReal (f x ^ 2)).toReal • I x) =ᵐ[volume]
      (fun x => D x * D x) := by
    filter_upwards [(hf.reg c).deriv_eq_zero] with x hx
    rw [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    unfold I
    by_cases hz : f x = 0
    · have hz' : D x = 0 := hx hz
      simp [hz,hz']
    field_simp
  have hi : Integrable I Γ.dens := by
    rw [hf.dens, integrable_withDensity_iff_integrable_smul' hm ht]
    exact (hD.integrable_mul hD).congr he.symm
  have hi' : (∫ x, I x ∂Γ.dens) = ∫ x, D x * D x := by
    rw [hf.dens, integral_withDensity_eq_integral_toReal_smul hm ht]
    exact integral_congr_ae he
  have hsum : HasSum (fun n => ∫ x, I x ∂(Γ n).dens) (∫ x, D x * D x) := by
    rw [← hi']
    exact hasSum_integral_measure hi
  have hcross := (DualDensity.cross_sum Γ hk hfin c hD).mul_left 2
  rw [mul_zero] at hcross
  have hsum' := hsum.add hcross
  rw [add_zero] at hsum'
  refine hsum'.congr_fun fun n => ?_
  let J := fun x => (R n).val x * (D x * D x)
  have hJ : Integrable J ∧ (∫ x, I x ∂(Γ n).dens) = ∫ x, J x := by
    have hiμ := hi.mono_measure (Γ.comp_dens_le n)
    rw [hd n] at hiμ ⊢
    unfold J
    have hpos := hp n
    have hmeas := (R n).property.1
    generalize (R n).val = r at hiμ hpos hmeas ⊢
    have hm' := hmeas.ennreal_ofReal
    have ht' : ∀ᵐ x ∂Γ.dens, ENNReal.ofReal (r x) < ∞ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff_integrable_smul' hm' ht',
      hf.dens, integrable_withDensity_iff_integrable_smul' hm ht] at hiμ
    rw [integral_withDensity_eq_integral_toReal_smul hm' ht',
      hf.dens, integral_withDensity_eq_integral_toReal_smul hm ht]
    refine ⟨hiμ.congr ?_, integral_congr_ae ?_⟩ <;>
      filter_upwards [he] with x hx <;>
      simp only [← hx, ENNReal.toReal_ofReal (hpos x), smul_eq_mul] <;> ring
  have hr := (R n).property.2.2 c
  have hR : MemLp (τ.deriv (fun y => (R n).val y * f y)) 2 volume :=
    Flow.memLp_two (Flow.measurable_deriv _) (hr.lintegral_deriv.trans_ne hr.en)
  have hprod : Integrable (fun x => τ.deriv f x * τ.deriv (fun y => (R n).val y * f y) x) :=
    hD.integrable_mul hR
  simp only [hJ.2]
  rw [add_comm, ← sub_eq_iff_eq_add, ← integral_const_mul,
    ← integral_sub hprod hJ.1]
  refine integral_congr_ae ?_
  filter_upwards [hder n] with x hx
  unfold J D τ
  rw [hx]
  ring

/-- The support values add up to the value at one. -/
theorem Supports.sector_sum (hs : Supports q s ħ w Γ.dens ℓ) (h : Γ.IsMinimizer ħ w)
    (R : ℕ → hf.multipliers) (hp : ∀ n x, 0 ≤ (R n).val x)
    (hd : ∀ n, (Γ n).dens = Γ.dens.withDensity fun x => ENNReal.ofReal ((R n).val x))
    (hR : ∀ (T : Finset ℕ) x, ∑ n ∈ T, (R n).val x ≤ 1) :
    HasSum (fun n => ℓ (R n)) (ℓ ⟨1,hf.one_mem⟩) := by
  have hE : HasSum (fun n => ((Γ n).energy ħ w).toReal) (universalF d q s ħ w Γ.dens).toReal := by
    have hh := h.energy_fin
    rw [energy_eq_tsum] at hh
    rw [← h.energy_eq,energy_eq_tsum,ENNReal.tsum_toReal_eq h.comp_energy_ne_top]
    exact (ENNReal.summable_toReal hh).hasSum
  have ht : HasSum (fun n => (Γ n).trace.toReal) 1 := by
    have ht := h.tot_eq.trans_ne ENNReal.one_ne_top
    change ∑' n, (Γ n).trace ≠ ∞ at ht
    have hr := (ENNReal.summable_toReal ht).hasSum
    rw [← ENNReal.tsum_toReal_eq (fun i => (Γ i).trace_ne_top),
      show ∑' n, (Γ n).trace = 1 from h.tot_eq, ENNReal.toReal_one] at hr
    exact hr
  have hv := hE.sub (ht.mul_left ((universalF d q s ħ w Γ.dens).toReal - ℓ ⟨1,hf.one_mem⟩))
  rw [mul_one,sub_sub_cancel] at hv
  refine hv.congr_fun fun n => ?_
  have hu : ∀ x, (R n).val x ≤ 1 := by simpa using hR {n}
  exact eq_sub_iff_add_eq.mpr (by
    rw [add_comm]
    exact hs.sector_eq hf.one_mem h n (R n) (R n).property.1 (hp n) hu (hd n))

/-- The remainder after subtracting the derivative has full sector mass. -/
theorem Supports.dual_mass (hs : Supports q s ħ w Γ.dens ℓ) (h : Γ.IsMinimizer ħ w)
    (hħ : ħ ≠ 0) (R : ℕ → hf.multipliers) (hp : ∀ n x, 0 ≤ (R n).val x)
    (hd : ∀ n, (Γ n).dens = Γ.dens.withDensity fun x => ENNReal.ofReal ((R n).val x))
    (hR : ∀ (T : Finset ℕ) x, ∑ n ∈ T, (R n).val x ≤ 1)
    (hder : ∀ n c, ∀ᵐ x, (trFlow d (coord c)).deriv (fun y => (R n).val y * f y) x =
      (R n).val x * (trFlow d (coord c)).deriv f x + 2 * DualDensity.halfDR Γ c n x) :
    HasSum (fun n => (ℓ - hf.weizLinear ħ) (R n))
      ((ℓ - hf.weizLinear ħ) ⟨1,hf.one_mem⟩) := by
  have hw : HasSum (fun n => hf.weizLinear ħ (R n)) (hf.weizLinear ħ ⟨1,hf.one_mem⟩) := by
    simp only [SqrtDens.weizLinear_apply, Pi.one_apply, one_mul]
    exact (hasSum_sum (s := Finset.univ) fun c _ =>
      sector_weiz_one (h.kinetic_ne_top hħ) h.dens_fin R hp hd c (fun n => hder n c)).mul_left _
  exact (hs.sector_sum h R hp hd hR).sub hw

/-- The sector fractions of any optimizer account for the whole correction. -/
theorem Supports.sectorFraction_mass (hs : Supports q s ħ w Γ.dens ℓ)
    (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) :
    HasSum (fun n => (ℓ - hf.weizLinear ħ)
        ⟨_,Γ.sectorFraction_mem (h.kinetic_ne_top hħ) h.dens_fin hf n⟩)
      ((ℓ - hf.weizLinear ħ) ⟨1,hf.one_mem⟩) :=
  hs.dual_mass h hħ (fun n => ⟨_,Γ.sectorFraction_mem (h.kinetic_ne_top hħ) h.dens_fin hf n⟩)
    Γ.sectorFraction_nonneg (Γ.sectorFraction_dens (h.kinetic_ne_top hħ) h.dens_fin)
    Γ.sectorFraction_sum_le (Γ.sectorFraction_deriv (h.kinetic_ne_top hħ) h.dens_fin hf)

end GCOT.GC
