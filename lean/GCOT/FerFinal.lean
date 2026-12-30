import GCOT.OrbFamily
import GCOT.FinFermi
import GCOT.FerSlater
import GCOT.FerOcc

/-!
# The strongly quantum limit for fermions, final form

Every one-particle density matrix of a state with density `ρ` is the one-particle density matrix of a state with a cost of at most `D_w(ρ, ρ)`
(a quasi-free state). Hence the two numbers `𝒯₀(ρ)` and `m₀(ρ)` of the limit problem are finite when `√ρ ∈ H¹(ℝ^d)` and `D_w(ρ, ρ) < ∞`, and
we obtain `thm:fer_limit` with the assumptions of the paper.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace GCOT

variable {d q : ℕ} {ρ : Measure (X d)} {w : X d → ℝ≥0∞}

/-- **Quasi-free states** (`ex:quasi-free`): for every fermionic state there is a state with the same density, no more kinetic energy, and
a cost of at most `D_w(ρ, ρ)`. -/
theorem GC.exists_quasiFree_state (hρ : ρ univ ≠ ∞) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w ρ ρ ≠ ∞)
    {Γ : GC d q .fermion} (ht : Γ.tot = 1) (hd : Γ.dens = ρ) (hk : Γ.kinetic ≠ ∞) :
    ∃ Γ' : GC d q .fermion, Γ'.tot = 1 ∧ Γ'.dens = ρ ∧ Γ'.kinetic ≤ Γ.kinetic ∧ Γ'.cost w ≤ dirD w ρ ρ := by
  have hf : IsFiniteMeasure ρ := ⟨lt_top_iff_ne_top.2 hρ⟩
  obtain ⟨v, hv, v1, v2, v3⟩ := GC.exists_orbitals hρ ht hd hk
  -- the densities of the first orbitals
  have hsm : ∀ k (f : X d → ℝ≥0∞), Measurable f → ∑ a : Fin k, ∫⁻ p, f p.1 * ‖v a p‖ₑ ^ 2 ∂(ptMeas d q) ≤ ∫⁻ x, f x ∂ρ := fun k f hf => by
    rw [← v1 f hf, Fin.sum_univ_eq_sum_range (fun a => ∫⁻ p, f p.1 * ‖v a p‖ₑ ^ 2 ∂(ptMeas d q)) k]
    exact sum_le_tsum _
  have hD2 : ∀ k, ∫⁻ a, ∫⁻ b, w (a.1 - b.1) * ((∑ j : Fin k, ‖v j a‖ₑ ^ 2) * ∑ j : Fin k, ‖v j b‖ₑ ^ 2) ∂(ptMeas d q) ∂(ptMeas d q) ≤ dirD w ρ ρ := fun k => by
    have hm1 : ∀ j, Measurable fun p => ‖v j p‖ₑ ^ 2 := fun j => (hv j).eNorm.pow_const 2
    have hDm : Measurable fun p => ∑ j : Fin k, ‖v j p‖ₑ ^ 2 := Finset.measurable_fun_sum _ fun j _ => hm1 j
    have hs2 : ∀ f : X d → ℝ≥0∞, Measurable f → ∫⁻ p, f p.1 * ∑ j : Fin k, ‖v j p‖ₑ ^ 2 ∂(ptMeas d q) ≤ ∫⁻ x, f x ∂ρ := fun f hf => by
      refine le_trans (le_of_eq ?_) (hsm k f hf)
      have hfm : Measurable fun p : Pt d q => f p.1 := hf.comp measurable_fst
      rw [← lintegral_finsetSum (f := fun (j : Fin k) (p : Pt d q) => f p.1 * ‖v j p‖ₑ ^ 2) _ fun j _ => hfm.fun_mul (hm1 j)]
      exact lintegral_congr fun p => Finset.mul_sum _ _ _
    have hmo : Measurable fun x => ∫⁻ y, w (x - y) ∂ρ := Measurable.lintegral_prod_right' (f := fun p : X d × X d => w (p.1 - p.2)) (by fun_prop)
    unfold dirD
    refine le_trans (lintegral_mono fun a => ?_) (hs2 _ hmo)
    have e : ∀ b : Pt d q, w (a.1 - b.1) * ((∑ j : Fin k, ‖v j a‖ₑ ^ 2) * ∑ j : Fin k, ‖v j b‖ₑ ^ 2)
        = (∑ j : Fin k, ‖v j a‖ₑ ^ 2) * (w (a.1 - b.1) * ∑ j : Fin k, ‖v j b‖ₑ ^ 2) := fun b => by ring
    simp_rw [e]
    have hwm : Measurable fun b : Pt d q => w (a.1 - b.1) := hw.comp (by fun_prop)
    rw [lintegral_const_mul _ (hwm.fun_mul hDm), mul_comm]
    exact mul_le_mul_left (hs2 (fun y => w (a.1 - y)) (hw.comp (by fun_prop))) _
  have hex : ∀ k : ℕ, ∃ Γ' : GC d q .fermion, Γ'.tot = 1 ∧ (∀ f : X d → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂Γ'.dens = ∑ a : Fin k, ∫⁻ p, f p.1 * ‖v a p‖ₑ ^ 2 ∂(ptMeas d q)) ∧
      Γ'.kinetic ≤ Γ.kinetic ∧ Γ'.cost w ≤ dirD w ρ ρ := fun k => by
    obtain ⟨G, a1, a2, a3, a4⟩ := exists_quasiFree_gram (v := fun a : Fin k => v a) (fun a => hv a) (fun a => by
        have h := (Finset.single_le_sum (f := fun a : Fin k => ∫⁻ p, 1 * ‖v a p‖ₑ ^ 2 ∂(ptMeas d q)) (fun _ _ => zero_le) (Finset.mem_univ a)).trans
          (hsm k (fun _ => 1) measurable_const)
        simp only [one_mul, MeasureTheory.lintegral_one] at h
        exact ne_top_of_le_ne_top hρ h)
      (fun φ hφ hφ1 => by
        refine le_trans ?_ (v3 φ hφ hφ1)
        rw [Fin.sum_univ_eq_sum_range (fun a => ‖∫ p, conj (φ p) * v a p ∂(ptMeas d q)‖ₑ ^ 2) k]
        exact sum_le_tsum _) hw hwe (ne_top_of_le_ne_top hD (hD2 k))
    refine ⟨G, a1, a2, a3.trans (le_trans ?_ v2), a4.trans (hD2 k)⟩
    rw [Fin.sum_univ_eq_sum_range (fun a => ptE (v a)) k]
    exact sum_le_tsum _
  choose G g1 g2 g3 g4 using hex
  have hle : ∀ k, (G k).dens ≤ ρ := fun k => Measure.le_iff.2 fun A hA => by
    have := hsm k (A.indicator 1) (measurable_one.indicator hA)
    rwa [← g2 k _ (measurable_one.indicator hA), lintegral_indicator_one hA, lintegral_indicator_one hA] at this
  have hlim : ∀ A, MeasurableSet A → Tendsto (fun k => (G k).dens A) atTop (𝓝 (ρ A)) := fun A hA => by
    have h1 := v1 (A.indicator 1) (measurable_one.indicator hA)
    have h2 := (CompleteLattice.summable (f := fun a => ∫⁻ p, A.indicator 1 p.1 * ‖v a p‖ₑ ^ 2 ∂(ptMeas d q))).hasSum.tendsto_sum_nat
    rw [h1, lintegral_indicator_one hA] at h2
    refine h2.congr fun k => ?_
    rw [← lintegral_indicator_one hA, g2 k _ (measurable_one.indicator hA), Fin.sum_univ_eq_sum_range (fun a => ∫⁻ p, A.indicator 1 p.1 * ‖v a p‖ₑ ^ 2 ∂(ptMeas d q)) k]
  obtain ⟨φ, -, Γ', -, b1, b2, b3, b4⟩ := GC.exists_limit' hρ hk g1 hle hlim g3 (GC.tail_fermion' hρ hk hle g3)
  refine ⟨Γ', b1, b2, b3.trans ?_, (b4 (pairC w) (measurable_pairC hw)).trans ?_⟩
  · exact (liminf_le_liminf (Eventually.of_forall fun k => g3 (φ k))).trans (liminf_const _).le
  · exact (liminf_le_liminf (Eventually.of_forall fun k => g4 (φ k))).trans (liminf_const _).le

/-- The limit problem has a finite value. -/
theorem m0_le_dirD (hρ : ρ univ ≠ ∞) (hT : T0 d q .fermion ρ ≠ ∞) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w ρ ρ ≠ ∞) :
    m0 d q .fermion (pairC w) ρ ≤ dirD w ρ ρ := by
  obtain ⟨Γ, h1, h2, h3⟩ := exists_T0_fermion hρ hT
  obtain ⟨Γ', b1, b2, b3, b4⟩ := GC.exists_quasiFree_state hρ hw hwe hD h1 h2 (by rw [h3]; exact hT)
  exact (m0_le b1 b2 (le_antisymm (b3.trans h3.le) (T0_le b1 b2))).trans b4

variable [NeZero d] [NeZero q] {f : X d → ℝ}

/-- **The strongly quantum limit for fermions** (`thm:fer_limit` (i)), with the assumptions of the paper: `√ρ ∈ H¹(ℝ^d)` and
`D_w(ρ, ρ) < ∞`. -/
theorem fer_limit_i (h : SqrtDens f ρ) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w ρ ρ ≠ ∞) :
    T0 d q .fermion ρ ≠ ∞ ∧ m0 d q .fermion (pairC w) ρ ≠ ∞ ∧
    Tendsto (fun ħ : ℝ => GC.universalF d q .fermion ħ w ρ - ENNReal.ofReal (ħ ^ 2) * T0 d q .fermion ρ) atTop (𝓝 (m0 d q .fermion (pairC w) ρ)) ∧
    (∃ Γ : GC d q .fermion, KinMin ρ Γ ∧ Γ.cost w = m0 d q .fermion (pairC w) ρ) ∧
    ∀ (h : ℕ → ℝ), Tendsto h atTop atTop → ∀ Γ : ℝ → GC d q .fermion, (∀ ħ, 0 < ħ → IsOpt ħ (pairC w) ρ (Γ ħ)) →
      ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ Γ' : GC d q .fermion, (∀ n, Comp.Lim (fun k => Γ (h (φ k)) n) (Γ' n)) ∧ KinMin ρ Γ' ∧
        Γ'.cost w = m0 d q .fermion (pairC w) ρ := by
  have hT := T0_ne_top (q := q) .fermion h
  have hm := ne_top_of_le_ne_top hD (m0_le_dirD h.fin hT hw hwe hD)
  have hcm := measurable_pairC hw
  obtain ⟨a1, ⟨Γ, b1, b2, b3, b4⟩, -⟩ := fer_limit h.fin hcm hT hm
  refine ⟨hT, hm, a1, ⟨Γ, ⟨b1, b2, b3⟩, b4⟩, fun l hl Γ hΓ => ?_⟩
  obtain ⟨φ, hφ, Γ', c1, c2, c3, -⟩ := fer_subseq h.fin hcm hT hm hΓ hl
  exact ⟨φ, hφ, Γ', c1, c2, c3⟩

/-- **The strongly quantum limit for fermions** (`thm:fer_limit` (ii)) with the assumptions of the paper. Let the minimizer `γ₀` of the kinetic
energy be unique, and let `Γ₀` be a state with this density matrix. The orbitals `φ_a`, `a < k₁`, are eigenfunctions of `γ₀` with the eigenvalue
`1`. Then there are at least `k₁` particles in the limit. If moreover `γ₀` is carried by the orbitals `χ_a`, `a < k`, with `k = k₁ + k₂`, then
there are at most `k` particles in the limit. -/
theorem fer_limit_ii (h : SqrtDens f ρ) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hD : dirD w ρ ρ ≠ ∞)
    (huniq : UniqueKin ρ q) {Γ₀ : GC d q .fermion} (h₀ : KinMin ρ Γ₀) {Γ : ℝ → GC d q .fermion} (hΓ : ∀ ħ, 0 < ħ → IsOpt ħ (pairC w) ρ (Γ ħ)) :
    (∀ (k₁ : ℕ) (φ : Fin k₁ → Pt d q → ℂ), Orth φ → (∀ a, Γ₀.occ (φ a) = 1) →
      Tendsto (fun ħ => ∑ n ∈ Finset.range k₁, (Γ ħ n).trace) atTop (𝓝 0)) ∧
    ∀ (k : ℕ) (χ : Fin k → Pt d q → ℂ), Orth χ → ∑ a, Γ₀.occ (χ a) = ρ univ →
      Tendsto (fun ħ => ∑' n, if k < n then (Γ ħ n).trace else 0) atTop (𝓝 0) := by
  have hT := T0_ne_top (q := q) .fermion h
  have hm := ne_top_of_le_ne_top hD (m0_le_dirD h.fin hT hw hwe hD)
  have hcm := measurable_pairC hw
  refine ⟨fun k₁ φ hφ hφ1 => ?_, fun k χ hχ hχ1 => ?_⟩
  · have := fer_limit_lower h.fin hcm hT hm hφ (fun Γ₁ h a => by rw [huniq Γ₁ Γ₀ h h₀ _ (hφ.meas a) (hφ.unit a), hφ1 a]) hΓ
    simpa only [Fintype.card_fin] using this
  · have := fer_limit_upper h.fin hcm hT hm hχ (fun Γ₁ h => by
      rw [← hχ1]; exact Finset.sum_congr rfl fun a _ => huniq Γ₁ Γ₀ h h₀ _ (hχ.meas a) (hχ.unit a)) hΓ
    simpa only [Fintype.card_fin] using this

/-- **The strongly quantum limit for fermions** (`thm:fer_limit` (iii)) with the assumptions of the paper. Let the minimizer `γ₀` of the kinetic
energy be unique and let it be the projection onto the orthonormal orbitals `φ_1, ..., φ_N`. -/
theorem fer_limit_iii {N : ℕ} {φ : Fin N → Pt d q → ℂ} (h : SqrtDens f ρ) (hρN : ρ univ = N) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hD : dirD w ρ ρ ≠ ∞) (huniq : UniqueKin ρ q) {Γ₀ : GC d q .fermion} (h₀ : KinMin ρ Γ₀) (hφ : Orth φ)
    (hφ1 : ∀ a, Γ₀.occ (φ a) = 1) {Γ : ℝ → GC d q .fermion} (hΓ : ∀ ħ, 0 < ħ → IsOpt ħ (pairC w) ρ (Γ ħ)) :
    Tendsto (fun ħ : ℝ => GC.universalF d q .fermion ħ w ρ - ENNReal.ofReal (ħ ^ 2) * T0 d q .fermion ρ) atTop
      (𝓝 ((dirD w ρ ρ - exchT w φ) / 2)) ∧ exchT w φ ≤ dirD w ρ ρ ∧
    Tendsto (fun ħ => (Γ ħ N).trace) atTop (𝓝 1) ∧ Tendsto (fun ħ => (Γ ħ N).ovl (slaterN φ)) atTop (𝓝 1) :=
  fer_limit_slater hρN hw hwe hD (T0_ne_top .fermion h) huniq h₀ hφ hφ1 hΓ

end GCOT
