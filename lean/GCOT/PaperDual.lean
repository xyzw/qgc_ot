import GCOT.DualMass
import GCOT.DualSplit
import GCOT.DualPointwise
import GCOT.DualOne
import GCOT.DualVirial

/-!
# Quantum Kantorovich potentials

The statements here refer to the companion note `_spinoffs/quantum_kantorovich.tex`.

The finite-ray condition suffices for a supporting functional with a
positive correction and for the common excess estimate. The statements
involving a function 𝔲 distinguish the sector comparison still needed for
the representation from its consequences for every optimizer.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section
namespace GCOT.GC

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)}
  {f 𝔲 : X d → ℝ} {hf : SqrtDens f ρ} {ℓ : hf.multipliers →ₗ[ℝ] ℝ} {Γ : GC d q s}

/-- A single support works for all optimizers and realizes the removal
rate in a prescribed direction. The middle term of the excess estimate
is the positive functional Q, before its representation by a density. -/
theorem FiniteRay.dual_bound [NeZero q] (hr : FiniteRay q s ħ w ρ)
    (hf : SqrtDens f ρ) (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (k : hf.multipliers) :
    ∃ ℓ : hf.multipliers →ₗ[ℝ] ℝ, Supports q s ħ w ρ ℓ ∧
      removalRate q s ħ w ρ k.val = (ℓ k : EReal) ∧
      dualIntercept q s ħ w hf ℓ ≤ 0 ∧
      ∀ Γ : GC d q s, Γ.IsMinimizer ħ w → Γ.dens = ρ →
        (∀ g : hf.multipliers, (∀ x, 0 ≤ g.val x) → 0 ≤ (ℓ - hf.weizLinear ħ) g) ∧
        (∀ δ : ℝ, 0 < δ → universalF d q s ħ w (ENNReal.ofReal (1+δ) • ρ) ≠ ∞ →
          (Γ.cost w).toReal ≤ -dualIntercept q s ħ w hf ℓ ∧
          -dualIntercept q s ħ w hf ℓ ≤
            ((universalF d q s ħ w (ENNReal.ofReal (1+δ) • ρ)).toReal -
              (1+δ) * (universalF d q s ħ w ρ).toReal) / δ) ∧
        ∀ (g : X d → ℝ) (hg : BL g),
          ħ^2 * (∫⁻ x, ENNReal.ofReal (g x ^ 2) * Γ.theta x).toReal +
            (∫⁻ p, ENNReal.ofReal (g p.1 ^ 2) * w (p.1 - p.2) ∂Γ.pairS).toReal ≤
            (ℓ - hf.weizLinear ħ) ⟨_,hf.bl_mem (hg.pow 2)⟩ ∧
          (ℓ - hf.weizLinear ħ) ⟨_,hf.bl_mem (hg.pow 2)⟩ ≤
            ħ^2 * (∫⁻ x, gradSq g x ∂ρ).toReal - dualIntercept q s ħ w hf ℓ *
              (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂ρ).toReal := by
  obtain ⟨L,hL,he⟩ := (hr.interior hf hħ hw hwe).exists_support k
  have hs := hL.raySupport hf.one_mem
  refine ⟨L,hL,he,hs.nonpos,?_⟩
  intro A hA hd
  subst ρ
  refine ⟨hL.positive hA hħ hw hwe, fun _ hδ hF => hs.dual_bound hA hħ hw hwe hδ hF, ?_⟩
  intro g hg
  rw [LinearMap.sub_apply, hf.weizLinear_bl hA hħ rfl (hg.pow 2)]
  exact hL.dual_upper hf.one_mem hA hħ hw hwe hg (hf.bl_mem (hg.pow 2))

/-- Relative duality in integral form once the support has a correction.
The intercept is the value forced by equality at 1. -/
theorem HasCorrection.relative (hu : HasCorrection hf ħ ℓ 𝔲)
    (hs : Supports q s ħ w ρ ℓ) :
    dualIntercept q s ħ w hf ℓ ≤ 0 ∧
    (universalF d q s ħ w ρ).toReal =
      dualIntercept q s ħ w hf ℓ + ħ^2 * (weiz f).toReal + ∫ x, 𝔲 x ∂ρ ∧
    ∀ g : hf.multipliers, (∀ x, 0 ≤ g.val x) →
      universalF d q s ħ w (ρ.withDensity (fun x => ENNReal.ofReal (g.val x))) ≠ ∞ →
      dualIntercept q s ħ w hf ℓ + hf.weizLinear ħ g + (∫ x, 𝔲 x * g.val x ∂ρ) ≤
        (universalF d q s ħ w (ρ.withDensity (fun x => ENNReal.ofReal (g.val x)))).toReal := by
  refine ⟨(hs.raySupport hf.one_mem).nonpos, ?_, ?_⟩
  · unfold dualIntercept
    rw [hu.value, hf.weizLinear_one]
    simp only [Pi.one_apply,mul_one]
    ring
  · intro g hp hF
    rw [add_assoc, ← hu.value]
    exact hs.affine hf.one_mem g hp hF

/-- Both sides of the excess estimate on the full weighted domain.
The same 𝔲 and e work independently of the chosen optimizer. -/
theorem HasCorrection.dual_upper [NeZero q] (hu : HasCorrection hf ħ ℓ 𝔲)
    (hs : Supports q s ħ w ρ ℓ) (h : Γ.IsMinimizer ħ w) (hd : Γ.dens = ρ)
    (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (g : hf.multipliers) :
    ħ^2 * (∫⁻ x, ENNReal.ofReal (g.val x ^ 2) * Γ.theta x).toReal +
      (∫⁻ p, ENNReal.ofReal (g.val p.1 ^ 2) * w (p.1 - p.2) ∂Γ.pairS).toReal ≤
        (∫ x, 𝔲 x * g.val x ^ 2 ∂ρ) ∧
    (∫ x, 𝔲 x * g.val x ^ 2 ∂ρ) ≤
      ħ^2 * (∑ i, ∫ x, hf.weightedDeriv g i x ^ 2) - dualIntercept q s ħ w hf ℓ *
        (∫⁻ x, ENNReal.ofReal (g.val x ^ 2) ∂ρ).toReal := by
  have hF : universalF d q s ħ w ρ ≠ ∞ := by rw [← hd, ← h.energy_eq]; exact h.energy_fin
  obtain ⟨M,hM⟩ := (hf.square_mem g.property).2.1
  refine ⟨hu.dual_lower hs h hd hħ hw hwe (g.property.1.pow_const 2) (fun _ => sq_nonneg _) hM,
    ?_⟩
  exact (hu.rep ⟨_,hf.square_mem g.property⟩).symm.trans_le (hs.weighted_upper hF g)

/-- Pointwise product by a fixed multiplier, as an endomorphism of the
weighted space. -/
private def mulTest (R : hf.multipliers) : hf.multipliers →ₗ[ℝ] hf.multipliers where
  toFun g := ⟨_,hf.mul_mem g.property R.property⟩
  map_add' := by
    intro g k
    ext x
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
  map_smul' := by
    intro c g
    ext x
    simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Weighted Dirichlet pairing of a multiplier with a sector fraction. -/
def dualPairing (R : hf.multipliers) : hf.multipliers →ₗ[ℝ] ℝ where
  toFun g := ∑ c, ∫ x, hf.weightedDeriv g c x * hf.weightedDeriv R c x
  map_add' := by
    intro g k
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hi (a : hf.multipliers) :
        Integrable (fun x => hf.weightedDeriv a c x * hf.weightedDeriv R c x) :=
      (hf.weightedDeriv_mem a c).integrable_mul (hf.weightedDeriv_mem R c)
    rw [← integral_add (hi g) (hi k)]
    refine integral_congr_ae ?_
    filter_upwards [(g.property.2.2 c).deriv_add (k.property.2.2 c)] with x hx
    simp only [SqrtDens.weightedDeriv, Submodule.coe_add, Pi.add_apply, add_mul, hx]
    ring
  map_smul' := by
    intro a g
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [((g.property.2.2 c).deriv_const_mul a).2] with x hx
    simp only [SqrtDens.weightedDeriv, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, hx]
    ring

/-- The paper's Bₙ, defined by subtracting the cross term of the sector
variation. This definition separates the domination problem from the
existence of a density for the functional. -/
def dualSector (ħ : ℝ) (ℓ : hf.multipliers →ₗ[ℝ] ℝ) (R : hf.multipliers) :
    hf.multipliers →ₗ[ℝ] ℝ :=
  (ℓ - hf.weizLinear ħ).comp (mulTest R) - (ħ^2 / 2) • dualPairing R

private lemma dualSector_eq (R : hf.multipliers) (n : ℕ)
    (hR : ∀ c, ∀ᵐ x, hf.weightedDeriv R c x = 2 * DualDensity.halfDR Γ c n x)
    (g : hf.multipliers) :
    (ℓ - hf.weizLinear ħ) (mulTest R g) =
      dualSector ħ ℓ R g + DualDensity.crossTerm Γ ħ (hf.weightedDeriv g) n := by
  have he : dualPairing R g = 2 * ∑ c, ∫ x, hf.weightedDeriv g c x * DualDensity.halfDR Γ c n x := by
    change (∑ c, ∫ x, hf.weightedDeriv g c x * hf.weightedDeriv R c x) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hR c] with x hx
    rw [hx]
    ring
  simp only [dualSector, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      smul_eq_mul, he, DualDensity.crossTerm]
  ring

section comparison

variable {hf : SqrtDens f Γ.dens} {ℓ : hf.multipliers →ₗ[ℝ] ℝ}

/-- The analytic comparison left in Steps 3 and 4 of relative duality.
The measure dominating Bₙ may depend on n, with no summability condition. -/
def SectorComparison (Γ : GC d q s) (hf : SqrtDens f Γ.dens) (ħ : ℝ)
    (ℓ : hf.multipliers →ₗ[ℝ] ℝ) (hk : Γ.kinetic ≠ ∞) : Prop :=
  ∀ n, ∃ ν : Measure (X d), IsFiniteMeasure ν ∧ ν ≪ Γ.dens ∧
    ∀ g : hf.multipliers, (∀ x, 0 ≤ g.val x) →
      let R : hf.multipliers := ⟨_,Γ.sectorFraction_mem hk hf.dens_ne_top hf n⟩
      0 ≤ dualSector ħ ℓ R g ∧ dualSector ħ ℓ R g ≤ ∫ x, g.val x ∂ν

/-- Construct an integrable, nonnegative correction from the sector
comparison. The state can have infinitely many occupied sectors. -/
theorem Supports.hasCorrection_of_comparison (hs : Supports q s ħ w Γ.dens ℓ)
    (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hcomp : SectorComparison Γ hf ħ ℓ (h.kinetic_ne_top hħ)) :
    ∃ 𝔲, HasCorrection hf ħ ℓ 𝔲 := by
  have hsum := hs.sectorFraction_mass h hħ
  have hk := h.kinetic_ne_top hħ
  have hd := h.dens_fin
  let R (n : ℕ) : hf.multipliers := ⟨_,Γ.sectorFraction_mem hk hd hf n⟩
  choose ν hfin hac hdom using hcomp
  have : ∀ n, IsFiniteMeasure (ν n) := hfin
  have hrep := DualDensity.dual_ac_state Γ hk hd ħ ν hac
    (fun g : hf.multipliers => g.property.1) (fun g => g.property.2.1)
    (fun g => hf.positivePart_mem g.property) ⟨1,hf.one_mem⟩ rfl
    (ℓ - hf.weizLinear ħ) (hs.positive h hħ hw hwe) R Γ.sectorFraction_sum_le hsum
    (fun n => dualSector ħ ℓ (R n)) hf.weightedDeriv hf.weightedDeriv_mem hdom
    (fun n g => ⟨mulTest (R n) g, fun _ => rfl,
      dualSector_eq _ n (Γ.sectorFraction_weighted hk hd hf n) g⟩)
  obtain ⟨u,hm,hp,hi,he⟩ := hrep
  exact ⟨u,hm,hp,hi,he⟩

/-- The representation for all supporting functionals reduces to the
comparison in each sector of a single optimizer. -/
theorem correctionExists_of_comparison (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hc : ∀ L : hf.multipliers →ₗ[ℝ] ℝ, Supports q s ħ w Γ.dens L →
      SectorComparison Γ hf ħ L (h.kinetic_ne_top hħ)) :
    CorrectionExists q s ħ w hf :=
  fun L hs => hs.hasCorrection_of_comparison h hħ hw hwe (hc L hs)

/-- Choose a support in the prescribed direction and represent it. The
resulting dual pair is independent of the optimizer used to test it. -/
theorem FiniteRay.relative (hr : FiniteRay q s ħ w Γ.dens)
    (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hc : ∀ L : hf.multipliers →ₗ[ℝ] ℝ, Supports q s ħ w Γ.dens L →
      SectorComparison Γ hf ħ L (h.kinetic_ne_top hħ)) (k : hf.multipliers) :
    ∃ (L : hf.multipliers →ₗ[ℝ] ℝ) (𝔲 : X d → ℝ), Supports q s ħ w Γ.dens L ∧
      HasCorrection hf ħ L 𝔲 ∧ removalRate q s ħ w Γ.dens k.val = (L k : EReal) ∧
      ∀ A : GC d q s, A.IsMinimizer ħ w → A.dens = Γ.dens →
        ∀ᵐ x, ENNReal.ofReal (ħ^2) * A.theta x + A.pairPot w x ≤
          ENNReal.ofReal (𝔲 x) * ENNReal.ofReal (f x ^ 2) := by
  obtain ⟨L,hs,he⟩ := (hr.interior hf hħ hw hwe).exists_support k
  obtain ⟨u,hu⟩ := hs.hasCorrection_of_comparison h hħ hw hwe (hc L hs)
  exact ⟨L,u,hs,hu,he,fun _ hA hd => hu.dual_excess hs hA hd hħ hw hwe⟩

end comparison

end GCOT.GC
