import GCOT.Overlap
import GCOT.FerOcc
import GCOT.Coherent
import GCOT.Existence

/-!
# The strongly quantum limit for fermions: Slater determinants

Part (iii) of `thm:fer_limit`. When the one-particle density matrix with the smallest kinetic energy is a projection of rank `N`, the
optimizers converge to the Slater determinant, and the next term of the energy is the Hartree-Fock interaction energy.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace GCOT

variable {d q N : ℕ} {φ : Fin N → Pt d q → ℂ}

/-- The normalized Slater determinant. -/
noncomputable def slaterN (φ : Fin N → Pt d q → ℂ) (z : Fin N → Pt d q) : ℂ := ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) * slater φ z

/-- The exchange term `∬ w(x-y) |γ(x,y)|² dx dy`, including the sum over the spins, for the projection `γ` onto the orbitals `φ_a`. -/
noncomputable def exchT (w : X d → ℝ≥0∞) (φ : Fin N → Pt d q → ℂ) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ b, w (a.1 - b.1) * ‖gam φ a b‖ₑ ^ 2 ∂(ptMeas d q) ∂(ptMeas d q)

lemma enorm_slaterN (z : Fin N → Pt d q) : ‖slaterN φ z‖ₑ ^ 2 = (N.factorial : ℝ≥0∞)⁻¹ * ‖slater φ z‖ₑ ^ 2 := by
  unfold slaterN
  have h0 : (0 : ℝ) < N.factorial := Nat.cast_pos.2 N.factorial_pos
  rw [eNorm_mul, mul_pow, enorm_ofReal', Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity), inv_pow,
    Real.sq_sqrt h0.le, ENNReal.ofReal_inv_of_pos h0, ENNReal.ofReal_natCast]

lemma fact_ne_zero' (N : ℕ) : (N.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero

lemma measurable_slaterN (hφ : Orth φ) : Measurable (slaterN φ) := (measurable_slater hφ.meas).const_mul _

lemma slaterN_norm (hφ : Orth φ) : ∫⁻ z, ‖slaterN φ z‖ₑ ^ 2 ∂(confMeas d q (Fin N)) = 1 := by
  simp_rw [enorm_slaterN]
  rw [lintegral_const_mul _ ((measurable_slater hφ.meas).eNorm.pow_const 2)]
  have := slater_norm (ptMeas d q) hφ.meas hφ.unit hφ.orth
  unfold confMeas
  rw [this, ENNReal.inv_mul_cancel (fact_ne_zero' N) (ENNReal.natCast_ne_top _)]

/-- The one-body density of the normalized Slater determinant. -/
lemma slaterN_one (hφ : Orth φ) {f : X d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, oneSum f Finset.univ z * ‖slaterN φ z‖ₑ ^ 2 ∂(confMeas d q (Fin N)) = ∫⁻ a, f a.1 * den φ a ∂(ptMeas d q) := by
  have hS := (measurable_slater hφ.meas).eNorm.pow_const 2
  have h := slater_one (ptMeas d q) hφ.meas hφ.unit hφ.orth (F := fun a => f a.1) (hf.comp measurable_fst)
  have e : ∀ z, oneSum f Finset.univ z * ‖slaterN φ z‖ₑ ^ 2 = (N.factorial : ℝ≥0∞)⁻¹ * ∑ i, f (z i).1 * ‖slater φ z‖ₑ ^ 2 := fun z => by
    rw [enorm_slaterN, ← Finset.sum_mul]; unfold oneSum; ring
  have hm : ∀ i, Measurable fun z : Fin N → Pt d q => f (z i).1 * ‖slater φ z‖ₑ ^ 2 := fun i => (hf.comp (by fun_prop)).fun_mul hS
  simp_rw [e]
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => hm i), lintegral_finsetSum _ fun i _ => hm i]
  unfold confMeas
  rw [h, ← mul_assoc, ENNReal.inv_mul_cancel (fact_ne_zero' N) (ENNReal.natCast_ne_top _), one_mul]

/-- The pair density of the normalized Slater determinant. -/
lemma slaterN_two (hφ : Orth φ) {w : X d → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ z, pairSum w Finset.univ z * ‖slaterN φ z‖ₑ ^ 2 ∂(confMeas d q (Fin N)) + exchT w φ
      = ∫⁻ a, ∫⁻ b, w (a.1 - b.1) * (den φ a * den φ b) ∂(ptMeas d q) ∂(ptMeas d q) := by
  have hS := (measurable_slater hφ.meas).eNorm.pow_const 2
  have h := slater_two (ptMeas d q) hφ.meas hφ.unit hφ.orth (F := fun p => w (p.1.1 - p.2.1)) (by fun_prop)
  have e : ∀ z, pairSum w Finset.univ z * ‖slaterN φ z‖ₑ ^ 2
      = (N.factorial : ℝ≥0∞)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.erase i, w ((z i).1 - (z j).1) * ‖slater φ z‖ₑ ^ 2 := fun z => by
    rw [enorm_slaterN]
    simp_rw [← Finset.sum_mul]
    unfold pairSum; ring
  have hm : ∀ i j, Measurable fun z : Fin N → Pt d q => w ((z i).1 - (z j).1) * ‖slater φ z‖ₑ ^ 2 := fun i j => (hw.comp (by fun_prop)).fun_mul hS
  simp_rw [e]
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hm i j),
    lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hm i j]
  simp_rw [lintegral_finsetSum _ fun j _ => hm _ j]
  refine (ENNReal.mul_right_inj (fact_ne_zero' N) (ENNReal.natCast_ne_top _)).1 ?_
  rw [← h, mul_add, ← mul_assoc, ENNReal.mul_inv_cancel (fact_ne_zero' N) (ENNReal.natCast_ne_top _), one_mul]
  rfl

/-- **Structure of the states whose one-particle density matrix is a projection of rank `N`**: the state is the projection onto the Slater
determinant. -/
theorem GC.slater_structure (hφ : Orth φ) {Γ : GC d q .fermion} (ht : Γ.tot = 1) (h1 : ∀ a, Γ.occ (φ a) = 1) (hN : Γ.dens univ = N) :
    (∀ n, n ≠ N → (Γ n).trace = 0) ∧ (Γ N).trace = 1 ∧ ∃ c : (Γ N).Ω → ℂ, Measurable c ∧
      (Γ N).ψ =ᵐ[(Γ N).μ.prod (confMeas d q (Fin N))] fun z => c z.1 * slaterN φ z.2 := by
  have hsum : ∑ a, Γ.occ (φ a) = Γ.dens univ := by simp [h1, hN]
  have hfin : Γ.dens univ ≠ ∞ := by rw [hN]; exact ENNReal.natCast_ne_top _
  have h0 : ∀ n, n ≠ N → (Γ n).trace = 0 := fun n hn => by
    rcases lt_or_gt_of_ne hn with h | h
    · exact GC.trace_zero_of_lt hφ ht h1 (by simpa using h)
    · exact GC.trace_zero_of_gt hφ hfin hsum (by simpa using h)
  have hT : (Γ N).trace = 1 := by
    rw [← ht]; unfold GC.tot
    exact (tsum_eq_single N h0).symm
  refine ⟨h0, hT, ?_⟩
  -- the number of particles in the orbitals
  have h2 : ∑ a, (Γ N).occ (φ a) = N * (Γ N).trace := by
    have e0 : ∑' n, ∑ a, (Γ n).occ (φ a) = ∑ a, Γ.occ (φ a) := Summable.tsum_finsetSum fun a _ => CompleteLattice.summable
    exact eq_of_tsum_le (fun n => (Γ n).sum_occ_le hφ) (by rw [e0, hsum]; exact hfin) (by rw [e0, hsum, Γ.dens_univ]) N
  have hspan : AllSpan (ptMeas d q) (Γ N).μ φ N (Γ N).ψ := by
    clear h0 hsum h1 hN
    generalize Γ N = C at hT h2 ⊢
    cases N with
    | zero => exact trivial
    | succ m =>
      have b := fun i => bessel_orb (ptMeas d q) C.μ hφ.meas hφ.unit hφ.orth i C.meas C.fin
      intro i
      have h3 : ∑ i : Fin (m + 1), ∑ a, ∫⁻ y, ‖GCOT.ann (ptMeas d q) (φ a) i C.ψ y‖ₑ ^ 2 ∂(cfgM (ptMeas d q) C.μ m)
          = ∑ _i : Fin (m + 1), C.trace := by
        rw [Finset.sum_comm]
        refine Eq.trans h2 ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h4 := eq_of_tsum_le (ι := Fin (m + 1)) (fun i => (b i).1) (by
        rw [tsum_fintype, h3, Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) C.trace_ne_top) (by
        rw [tsum_fintype, tsum_fintype]; exact h3.ge) i
      exact ⟨fun a => GCOT.ann (ptMeas d q) (φ a) i C.ψ, fun a => measurable_ann _ (hφ.meas a) i C.meas,
        fun a => ann_ne_top _ _ (hφ.meas a) (hφ.unit a) i C.meas C.fin, (b i).2 h4.ge⟩
  obtain ⟨c, c1, c2⟩ := slater_form (ptMeas d q) (Γ N).μ hφ.meas hφ.unit hφ.orth (Γ N).meas (Γ N).fin hspan (Γ N).symm
  refine ⟨fun ω => c ω * (Real.sqrt (N.factorial : ℝ) : ℂ), c1.mul_const _, ?_⟩
  filter_upwards [c2] with z hz
  rw [hz]
  unfold slaterN
  have h5 : (Real.sqrt (N.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 N.factorial_pos))
  push_cast
  field_simp

/-- The density and the cost of these states. -/
theorem GC.slater_cost (hφ : Orth φ) {Γ : GC d q .fermion} (ht : Γ.tot = 1) (h1 : ∀ a, Γ.occ (φ a) = 1) (hN : Γ.dens univ = N)
    {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) :
    2 * Γ.cost w + exchT w φ = dirD w Γ.dens Γ.dens := by
  obtain ⟨h0, hT, c, c1, c2⟩ := GC.slater_structure hφ ht h1 hN
  obtain ⟨e1, e2, -⟩ := (Γ N).ovl_of_mul (measurable_slaterN hφ) (slaterN_norm hφ) c1 c2
  rw [hT] at e2
  have e3 : ∀ F : (Fin N → Pt d q) → ℝ≥0∞, Measurable F → (Γ N).ex F = ∫⁻ z, F z * ‖slaterN φ z‖ₑ ^ 2 ∂(confMeas d q (Fin N)) :=
    fun F hF => by rw [e1 F hF, ← e2, one_mul]
  have hzero : ∀ n, n ≠ N → ∀ F : (Fin n → Pt d q) → ℝ≥0∞, (Γ n).ex F = 0 := fun n hn F => by
    have h3 := h0 n hn
    unfold Comp.trace mass at h3
    rw [lintegral_eq_zero_iff (Γ n).measurable_sq] at h3
    unfold Comp.ex expect
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h3] with z hz
    have hz' : ‖(Γ n).ψ z‖ₑ ^ 2 = 0 := hz
    rw [hz', mul_zero]
  have hd : ∀ f : X d → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂Γ.dens = ∫⁻ a, f a.1 * den φ a ∂(ptMeas d q) := fun f hf => by
    rw [Γ.lintegral_dens, tsum_eq_single N fun n hn => by rw [Comp.lintegral_dens _ hf, hzero n hn], Comp.lintegral_dens _ hf,
      e3 _ (measurable_oneSum hf _), slaterN_one hφ hf]
  have hc : 2 * Γ.cost w = ∫⁻ z, pairSum w Finset.univ z * ‖slaterN φ z‖ₑ ^ 2 ∂(confMeas d q (Fin N)) := by
    have : Γ.cost w = (Γ N).cost w := tsum_eq_single N fun n hn => hzero n hn _
    rw [this, Comp.two_mul_cost hw hwe, e3 _ (measurable_pairSum hw _)]
  rw [hc, slaterN_two hφ hw]
  unfold dirD
  have hdm := measurable_den hφ.meas
  have hsf : IsFiniteMeasure Γ.dens := ⟨by rw [hN]; exact ENNReal.natCast_lt_top _⟩
  have hin : ∀ x, ∫⁻ y, w (x - y) ∂Γ.dens = ∫⁻ b, w (x - b.1) * den φ b ∂(ptMeas d q) := fun x => hd (fun y => w (x - y)) (by fun_prop)
  have hmo : Measurable fun x => ∫⁻ y, w (x - y) ∂Γ.dens := Measurable.lintegral_prod_right' (f := fun p : X d × X d => w (p.1 - p.2)) (by fun_prop)
  rw [hd _ hmo]
  refine lintegral_congr fun a => ?_
  have hwd : Measurable fun b : Pt d q => w (a.1 - b.1) * den φ b := Measurable.fun_mul (by fun_prop) hdm
  rw [hin, ← lintegral_mul_const _ hwd]
  exact lintegral_congr fun b => by ring

variable {ρ : Measure (X d)} {w : X d → ℝ≥0∞}

/-- The smallest cost of the states with the smallest kinetic energy, in the case of a projection. -/
theorem m0_slater (hρN : ρ univ = N) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w ρ ρ ≠ ∞) (hφ : Orth φ)
    (huniq : ∀ Γ₀ : GC d q .fermion, KinMin ρ Γ₀ → ∀ a, Γ₀.occ (φ a) = 1) {Γ₀ : GC d q .fermion} (h₀ : KinMin ρ Γ₀) :
    m0 d q .fermion (pairC w) ρ = (dirD w ρ ρ - exchT w φ) / 2 ∧ exchT w φ ≤ dirD w ρ ρ := by
  have key : ∀ Γ : GC d q .fermion, KinMin ρ Γ → 2 * Γ.cost w + exchT w φ = dirD w ρ ρ := fun Γ h => by
    have := GC.slater_cost hφ h.tot (huniq Γ h) (by rw [h.dens, hρN]) hw hwe
    rwa [h.dens] at this
  have hX : exchT w φ ≤ dirD w ρ ρ := by rw [← key Γ₀ h₀]; exact le_add_self
  have hXf : exchT w φ ≠ ∞ := ne_top_of_le_ne_top hD hX
  have key2 : ∀ Γ : GC d q .fermion, KinMin ρ Γ → Γ.cost w = (dirD w ρ ρ - exchT w φ) / 2 := fun Γ h => by
    rw [← key Γ h, ENNReal.add_sub_cancel_right hXf, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  refine ⟨le_antisymm ?_ ?_, hX⟩
  · rw [← key2 Γ₀ h₀]; exact m0_le h₀.tot h₀.dens h₀.kin
  · unfold m0
    exact le_iInf fun Γ => le_iInf fun a => le_iInf fun b => le_iInf fun c => (key2 Γ ⟨a, b, c⟩).ge

/-- **The strongly quantum limit for fermions** (`thm:fer_limit` (iii)). Let the minimizer `γ₀` of the kinetic energy be unique, and let it be the
projection onto the orthonormal orbitals `φ_1, ..., φ_N`: there is a state with the density matrix `γ₀` such that `⟨φ_a, γ₀ φ_a⟩ = 1`, and
`Tr γ₀ = ρ(ℝ^d) = N`. Then `Γ_N^ħ` converges to the projection onto the normalized Slater determinant `S` (we have `⟨S, Γ_N^ħ S⟩ → 1` and
`Tr Γ_N^ħ → 1`), and
`F^ħ(ρ) = ħ² 𝒯₀(ρ) + ½ D_w(ρ,ρ) - ½ ∬ w(x-y) |γ₀(x,y)|² dx dy + o(1)`. -/
theorem fer_limit_slater (hρN : ρ univ = N) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w ρ ρ ≠ ∞)
    (hT : T0 d q .fermion ρ ≠ ∞) (huniq : UniqueKin ρ q) {Γ₀ : GC d q .fermion} (h₀ : KinMin ρ Γ₀) (hφ : Orth φ)
    (hφ1 : ∀ a, Γ₀.occ (φ a) = 1) {Γ : ℝ → GC d q .fermion} (hΓ : ∀ ħ, 0 < ħ → IsOpt ħ (pairC w) ρ (Γ ħ)) :
    Tendsto (fun ħ : ℝ => GC.universalF d q .fermion ħ w ρ - ENNReal.ofReal (ħ ^ 2) * T0 d q .fermion ρ) atTop
      (𝓝 ((dirD w ρ ρ - exchT w φ) / 2)) ∧ exchT w φ ≤ dirD w ρ ρ ∧
    Tendsto (fun ħ => (Γ ħ N).trace) atTop (𝓝 1) ∧ Tendsto (fun ħ => (Γ ħ N).ovl (slaterN φ)) atTop (𝓝 1) := by
  have hρ : ρ univ ≠ ∞ := by rw [hρN]; exact ENNReal.natCast_ne_top _
  have hu : ∀ Γ₁ : GC d q .fermion, KinMin ρ Γ₁ → ∀ a, Γ₁.occ (φ a) = 1 := fun Γ₁ h a => by
    rw [huniq Γ₁ Γ₀ h h₀ _ (hφ.meas a) (hφ.unit a), hφ1 a]
  obtain ⟨hm0, hX⟩ := m0_slater hρN hw hwe hD hφ hu h₀
  have hm : m0 d q .fermion (pairC w) ρ ≠ ∞ := by
    rw [hm0]; exact ENNReal.div_ne_top (ne_top_of_le_ne_top hD tsub_le_self) two_ne_zero
  have hcm := measurable_pairC hw
  have hS := measurable_slaterN hφ
  have hS2 := slaterN_norm hφ
  have hsub := fun (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) => fer_subseq hρ hcm hT hm hΓ hh
  refine ⟨?_, hX, ?_, ?_⟩
  · have := strong_energy hρ hcm (tight_fermion hρ) hT hm
    rw [hm0] at this
    exact this
  · refine tendsto_of_subseq_tendsto fun h hh => ?_
    obtain ⟨ψ, -, Γ', -, b1, -, b2⟩ := hsub h hh
    refine ⟨ψ, ?_⟩
    have := b2 N
    rwa [(GC.slater_structure hφ b1.tot (hu Γ' b1) (by rw [b1.dens, hρN])).2.1] at this
  · refine tendsto_of_subseq_tendsto fun h hh => ?_
    obtain ⟨ψ, hψ, Γ', a1, b1, -, b2⟩ := hsub h hh
    refine ⟨ψ, ?_⟩
    obtain ⟨-, c1, c, c2, c3⟩ := GC.slater_structure hφ b1.tot (hu Γ' b1) (by rw [b1.dens, hρN])
    have h1 := (a1 N).ovl hS hS2
    rw [((Γ' N).ovl_of_mul hS hS2 c2 c3).2.2, c1] at h1
    have h2 := b2 N
    rw [c1] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun k => Comp.ovl_red_le hS hS2 _) fun k => Comp.ovl_le hS hS2 _

end GCOT
