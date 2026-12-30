import GCOT.CompRed
import GCOT.Nodes

/-!
# Limits of components

Strong limits in `L²(ℕ × conf)` of the reduced components: the limit is a component, the laws converge, and the kinetic energy and the
cost are lower semi-continuous.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d q n : ℕ} {s : Stat}

/-! ### Weighted norms -/

section weight

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {u : ℕ → Z → ℂ} {v : Z → ℂ}

/-- The integrals `∫ F |u_k|²` converge when `u_k → v` in `L²` and `F` is bounded. -/
lemma tendsto_weight (hu : ∀ k, Measurable (u k)) (hv : Measurable v)
    (hl : Tendsto (fun k => ∫⁻ z, ‖u k z - v z‖ₑ ^ 2 ∂m) atTop (𝓝 0)) {F : Z → ℝ≥0∞} (hF : Measurable F) {N : ℝ≥0∞} (hN : N ≠ ∞)
    (hFN : ∀ z, F z ≤ N) : Tendsto (fun k => ∫⁻ z, F z * ‖u k z‖ₑ ^ 2 ∂m) atTop (𝓝 (∫⁻ z, F z * ‖v z‖ₑ ^ 2 ∂m)) := by
  have key : ∀ {g : Z → ℂ}, Measurable g → eLpNorm g 2 (m.withDensity F) ^ 2 = ∫⁻ z, F z * ‖g z‖ₑ ^ 2 ∂m := fun {g} hg => by
    rw [Flow.eLpNorm_two_sq hg.aestronglyMeasurable, lintegral_withDensity_eq_lintegral_mul _ hF (hg.eNorm.pow_const 2)]; rfl
  have hd : Tendsto (fun k => eLpNorm (fun z => u k z - v z) 2 (m.withDensity F)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ∫⁻ z, F z * ‖u k z - v z‖ₑ ^ 2 ∂m) atTop (𝓝 0) := by
      have h2 := ENNReal.Tendsto.const_mul (a := N) hl (Or.inr hN)
      rw [mul_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun k => zero_le) fun k => ?_
      dsimp only
      rw [← lintegral_const_mul' _ _ hN]
      exact lintegral_mono fun z => mul_le_mul_left (hFN z) _
    have h3 := h1.ennrpow_const (1 / 2 : ℝ)
    have h4 : ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ)) = 0 := by simp
    rw [h4] at h3
    refine h3.congr fun k => ?_
    rw [← key ((hu k).fun_sub hv), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp
  have hs : ∀ a b : Z → ℂ, eLpNorm a 2 (m.withDensity F) ≤ eLpNorm b 2 (m.withDensity F) + eLpNorm (fun z => a z - b z) 2 (m.withDensity F) :=
    fun a b => by
      have : a = b + fun z => a z - b z := by ext1 z; simp
      conv_lhs => rw [this]
      exact eLpNorm_add_le (by norm_num)
  have h5 : Tendsto (fun k => eLpNorm (u k) 2 (m.withDensity F)) atTop (𝓝 (eLpNorm v 2 (m.withDensity F))) := by
    have hcomm : ∀ k, eLpNorm (fun z => v z - u k z) 2 (m.withDensity F) = eLpNorm (fun z => u k z - v z) 2 (m.withDensity F) := fun k => by
      rw [← eLpNorm_neg]; congr 1; ext1 z; simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k => eLpNorm v 2 (m.withDensity F) - eLpNorm (fun z => u k z - v z) 2 (m.withDensity F))
      (h := fun k => eLpNorm v 2 (m.withDensity F) + eLpNorm (fun z => u k z - v z) 2 (m.withDensity F)) ?_ ?_ ?_ ?_
    · have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm v 2 (m.withDensity F))) hd (Or.inr ENNReal.zero_ne_top)
      rwa [tsub_zero] at this
    · have := (tendsto_const_nhds (x := eLpNorm v 2 (m.withDensity F))).add hd
      rwa [add_zero] at this
    · intro k
      dsimp only
      rw [tsub_le_iff_right, ← hcomm]; exact hs _ _
    · exact fun k => hs _ _
  have h6 := ENNReal.Tendsto.pow (n := 2) h5
  rw [key hv] at h6
  exact h6.congr fun k => key (hu k)

/-- Lower semi-continuity for the unbounded weights. -/
lemma weight_le_liminf (hu : ∀ k, Measurable (u k)) (hv : Measurable v)
    (hl : Tendsto (fun k => ∫⁻ z, ‖u k z - v z‖ₑ ^ 2 ∂m) atTop (𝓝 0)) {F : Z → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z * ‖v z‖ₑ ^ 2 ∂m ≤ liminf (fun k => ∫⁻ z, F z * ‖u k z‖ₑ ^ 2 ∂m) atTop := by
  have h1 : ∀ N : ℕ, ∫⁻ z, min (F z) N * ‖v z‖ₑ ^ 2 ∂m ≤ liminf (fun k => ∫⁻ z, F z * ‖u k z‖ₑ ^ 2 ∂m) atTop := fun N => by
    have h2 := tendsto_weight hu hv hl (hF.min measurable_const) (ENNReal.natCast_ne_top N) (fun z => min_le_right (F z) N)
    rw [← h2.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun k => lintegral_mono fun z => ?_)
    exact mul_le_mul_left (min_le_left _ _) _
  have h3 : ∀ z, F z * ‖v z‖ₑ ^ 2 = ⨆ N : ℕ, min (F z) N * ‖v z‖ₑ ^ 2 := fun z => by
    rw [← ENNReal.iSup_mul]
    congr 1
    refine le_antisymm ?_ (iSup_le fun N => min_le_left _ _)
    by_cases hz : F z = ∞
    · rw [hz]
      simp only [min_eq_right (le_top)]
      rw [ENNReal.iSup_natCast]
    · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hz
      exact le_iSup_of_le N (by rw [min_eq_left hN.le])
  simp only [h3]
  rw [lintegral_iSup (fun N => (hF.min measurable_const).fun_mul (hv.eNorm.pow_const 2)) (fun N N' hN z => by
    dsimp only
    gcongr)]
  exact iSup_le h1

/-- Lower semi-continuity of the energies. -/
lemma energy_le_liminf (τ : Flow Z m) (hu : ∀ k, Measurable (u k)) (hv : Measurable v)
    (hl : Tendsto (fun k => ∫⁻ z, ‖u k z - v z‖ₑ ^ 2 ∂m) atTop (𝓝 0)) :
    τ.energy v ≤ liminf (fun k => τ.energy (u k)) atTop := by
  refine iSup_le fun j => ?_
  refine le_trans ?_ (liminf_le_liminf (Eventually.of_forall fun k => τ.quot_le_energy (u k) j))
  have hc : ∀ {f : Z → ℂ}, Measurable f → Measurable fun z => f (τ.act (step j) z) := fun hf => hf.comp (τ.mp _).measurable
  have h1 : Tendsto (fun k => ∫⁻ z, ‖(u k (τ.act (step j) z) - u k z) - (v (τ.act (step j) z) - v z)‖ₑ ^ 2 ∂m) atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := 4) hl (Or.inr (by norm_num))
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun k => zero_le) fun k => ?_
    have hm : Measurable fun z => ‖u k z - v z‖ₑ ^ 2 := ((hu k).sub hv).eNorm.pow_const 2
    calc ∫⁻ z, ‖(u k (τ.act (step j) z) - u k z) - (v (τ.act (step j) z) - v z)‖ₑ ^ 2 ∂m
        ≤ ∫⁻ z, 2 * (‖u k (τ.act (step j) z) - v (τ.act (step j) z)‖ₑ ^ 2 + ‖u k z - v z‖ₑ ^ 2) ∂m := by
          refine lintegral_mono fun z => ?_
          have := Flow.enorm_add_sq_le (u k (τ.act (step j) z) - v (τ.act (step j) z)) (-(u k z - v z))
          rw [eNorm_neg] at this
          refine le_trans (le_of_eq ?_) this
          congr 2; ring
      _ = 4 * ∫⁻ z, ‖u k z - v z‖ₑ ^ 2 ∂m := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ hm, (τ.mp (step j)).lintegral_comp hm, ← two_mul, ← mul_assoc]
          norm_num
  have h3 := tendsto_weight (fun k => (hc (hu k)).fun_sub (hu k)) ((hc hv).fun_sub hv) h1 (F := fun _ => 4 ^ j) measurable_const
    (N := 4 ^ j) (ENNReal.pow_ne_top (by norm_num)) (fun _ => le_rfl)
  have h4 : ∀ {f : Z → ℂ}, ∫⁻ z, 4 ^ j * ‖f (τ.act (step j) z) - f z‖ₑ ^ 2 ∂m = τ.quot f j := fun {f} => by
    unfold Flow.quot Flow.incr
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num))]
  simp only [h4] at h3
  exact h3.liminf_eq.ge

end weight

/-! ### Limits of components -/

section lim

lemma Stat.sgn_mul' (s : Stat) (π ρ : Equiv.Perm (Fin n)) : s.sgn (π * ρ) = s.sgn π * s.sgn ρ := by
  cases s <;> simp [Stat.sgn]

lemma Stat.sgn_mul_self' (s : Stat) (π : Equiv.Perm (Fin n)) : s.sgn π * s.sgn π = 1 := by
  rcases s.sgn_cases π with h | h <;> rw [h] <;> norm_num

/-- The component with the auxiliary space `ℕ` and the wave function `v`. -/
noncomputable def Comp.ofN (v : ℕ × (Fin n → Pt d q) → ℂ) (hv : Measurable v)
    (hs : ∀ (π : Equiv.Perm (Fin n)) m z, v (m, z ∘ π) = s.sgn π * v (m, z))
    (hf : ∫⁻ z, ‖v z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) ≠ ∞) : Comp d q s n where
  Ω := ℕ
  mΩ := inferInstance
  μ := Measure.count
  sf := inferInstance
  ψ := v
  meas := hv
  symm := hs
  fin := hf

/-- The wave function of the reduced component. -/
noncomputable def Comp.rψ (C : Comp d q s n) : ℕ × (Fin n → Pt d q) → ℂ := C.red.ψ

lemma Comp.rψ_meas (C : Comp d q s n) : Measurable C.rψ := C.red.meas

lemma Comp.rψ_fin (C : Comp d q s n) : ∫⁻ z, ‖C.rψ z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) ≠ ∞ := C.red.fin

/-- The components `C_k` converge to `B`: up to a change of the auxiliary spaces, the wave functions converge strongly in `L²`. -/
def Comp.Lim (C : ℕ → Comp d q s n) (B : Comp d q s n) : Prop :=
  ∃ v hv hs hf, B = Comp.ofN v hv hs hf ∧
    Tendsto (fun k => ∫⁻ z, ‖(C k).rψ z - v z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n)))) atTop (𝓝 0)

/-- Symmetrization. -/
noncomputable def symW (s : Stat) (v : ℕ × (Fin n → Pt d q) → ℂ) (p : ℕ × (Fin n → Pt d q)) : ℂ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n), s.sgn π * v (p.1, p.2 ∘ π)

lemma measurable_permN (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun p : ℕ × (Fin n → Pt d q) => (p.1, p.2 ∘ π)) (natMeas (confMeas d q (Fin n))) (natMeas (confMeas d q (Fin n))) :=
  (MeasurePreserving.id _).prod (measurePreserving_relabel π)

lemma measurable_symW {v : ℕ × (Fin n → Pt d q) → ℂ} (hv : Measurable v) : Measurable (symW s v) := by
  have h1 : Measurable fun p : ℕ × (Fin n → Pt d q) => ∑ π : Equiv.Perm (Fin n), s.sgn π * v (p.1, p.2 ∘ π) :=
    Finset.measurable_fun_sum _ fun π _ => (hv.comp (measurable_permN π).measurable).const_mul _
  exact h1.const_mul _

lemma symW_symm (v : ℕ × (Fin n → Pt d q) → ℂ) (π : Equiv.Perm (Fin n)) (m : ℕ) (z : Fin n → Pt d q) :
    symW s v (m, z ∘ π) = s.sgn π * symW s v (m, z) := by
  unfold symW
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft π) (fun ρ => s.sgn ρ * v (m, (z ∘ π) ∘ ρ))
    (fun ρ => s.sgn π * (s.sgn ρ * v (m, z ∘ ρ))) fun ρ => ?_
  rw [Equiv.coe_mulLeft, Stat.sgn_mul', ← mul_assoc, ← mul_assoc, Stat.sgn_mul_self', one_mul]
  rfl

/-- A strong limit of symmetric functions is symmetric. -/
lemma lim_symm {u : ℕ → ℕ × (Fin n → Pt d q) → ℂ} {v : ℕ × (Fin n → Pt d q) → ℂ} (hu : ∀ k, Measurable (u k)) (hv : Measurable v)
    (hs : ∀ k (π : Equiv.Perm (Fin n)) m z, u k (m, z ∘ π) = s.sgn π * u k (m, z))
    (hl : Tendsto (fun k => ∫⁻ z, ‖u k z - v z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n)))) atTop (𝓝 0)) :
    symW s v =ᵐ[natMeas (confMeas d q (Fin n))] v := by
  have h1 : ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂(natMeas (confMeas d q (Fin n))), v (p.1, p.2 ∘ π) = s.sgn π * v p := fun π => by
    have hmp := measurable_permN (d := d) (q := q) π
    have hm : Measurable fun p => ‖v (p.1, p.2 ∘ π) - s.sgn π * v p‖ₑ ^ 2 := ((hv.comp hmp.measurable).sub (hv.const_mul _)).eNorm.pow_const 2
    have h2 : ∫⁻ p, ‖v (p.1, p.2 ∘ π) - s.sgn π * v p‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) = 0 := by
      have h3 := ENNReal.Tendsto.const_mul (a := 4) hl (Or.inr (by norm_num))
      rw [mul_zero] at h3
      refine le_antisymm (ge_of_tendsto' h3 fun k => ?_) zero_le
      have hmk : Measurable fun z => ‖u k z - v z‖ₑ ^ 2 := ((hu k).sub hv).eNorm.pow_const 2
      calc _ ≤ ∫⁻ p, 2 * (‖u k (p.1, p.2 ∘ π) - v (p.1, p.2 ∘ π)‖ₑ ^ 2 + ‖u k p - v p‖ₑ ^ 2) ∂(natMeas (confMeas d q (Fin n))) := by
            refine lintegral_mono fun p => ?_
            have h4 := Flow.enorm_add_sq_le (-(u k (p.1, p.2 ∘ π) - v (p.1, p.2 ∘ π))) (s.sgn π * (u k p - v p))
            rw [eNorm_neg, eNorm_mul, Stat.enorm_sgn, one_mul] at h4
            refine le_trans (le_of_eq ?_) h4
            congr 2
            rw [hs k π p.1 p.2]; ring
        _ = 4 * ∫⁻ z, ‖u k z - v z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) := by
            rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ hmk, hmp.lintegral_comp hmk, ← two_mul, ← mul_assoc]
            norm_num
    filter_upwards [(lintegral_eq_zero_iff hm).1 h2] with p hp
    exact sub_eq_zero.1 (by simpa using hp)
  filter_upwards [ae_all_iff.2 h1] with p hp
  unfold symW
  have h2 : ∀ π : Equiv.Perm (Fin n), s.sgn π * v (p.1, p.2 ∘ π) = v p := fun π => by
    rw [hp π, ← mul_assoc, Stat.sgn_mul_self', one_mul]
  simp only [h2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

section props

variable {ρ : Measure (X d)} (hρ : TightM ρ) {T : ℝ≥0∞} (hT : T ≠ ∞) {C : ℕ → Comp d q s n} {B : Comp d q s n}
  (hC : ∀ k, (C k).Bdd ρ T) (h : Comp.Lim C B)
include hρ hT hC h

/-- The laws converge. -/
lemma Comp.Lim.ex' {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F) {N : ℝ≥0∞} (hN : N ≠ ∞) (hFN : ∀ z, F z ≤ N) :
    Tendsto (fun k => (C k).ex F) atTop (𝓝 (B.ex F)) := by
  obtain ⟨v, hv, hs, hf, rfl, hl⟩ := h
  have h1 := tendsto_weight (fun k => (C k).rψ_meas) hv hl (F := fun p => F p.2) (hF.comp measurable_snd) hN fun p => hFN p.2
  refine h1.congr fun k => ?_
  exact (hC k).ex_red' hρ hT hF

lemma Comp.Lim.ex_le' {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F) : B.ex F ≤ liminf (fun k => (C k).ex F) atTop := by
  obtain ⟨v, hv, hs, hf, rfl, hl⟩ := h
  have h1 := weight_le_liminf (fun k => (C k).rψ_meas) hv hl (F := fun p => F p.2) (hF.comp measurable_snd)
  refine h1.trans (le_of_eq ?_)
  congr 1
  ext1 k
  exact (hC k).ex_red' hρ hT hF

omit hρ hT hC in
lemma Comp.Lim.kinetic_le : B.kinetic ≤ liminf (fun k => (C k).kinetic) atTop := by
  obtain ⟨v, hv, hs, hf, rfl, hl⟩ := h
  have h1 : ∀ (i : Fin n) (c : Fin d), ((partFlow d q (Fin n) i (coord c)).prodRight (Measure.count : Measure ℕ)).energy v
      ≤ liminf (fun k => ((partFlow d q (Fin n) i (coord c)).prodRight (Measure.count : Measure ℕ)).energy (C k).rψ) atTop := fun i c =>
    energy_le_liminf _ (fun k => (C k).rψ_meas) hv hl
  have hsum : ∀ {ι : Type} (S : Finset ι) (a : ι → ℕ → ℝ≥0∞), ∑ i ∈ S, liminf (a i) atTop ≤ liminf (fun k => ∑ i ∈ S, a i k) atTop := by
    intro ι S a
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      refine (add_le_add_right ih _).trans ?_
      refine (ENNReal.le_liminf_add _ _).trans (le_of_eq ?_)
      congr 1; ext1 k; rw [Finset.sum_insert hi]; rfl
  show ∑ i : Fin n, ∑ c : Fin d, ((partFlow d q (Fin n) i (coord c)).prodRight (Measure.count : Measure ℕ)).energy v ≤ _
  refine le_trans (Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun c _ => h1 i c).trans (hsum _ _)) ((hsum _ _).trans ?_)
  exact liminf_le_liminf (Eventually.of_forall fun k => (C k).kinetic_red_le)

end props

section props2

variable {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {T : ℝ≥0∞} (hT : T ≠ ∞) {C : ℕ → Comp d q s n} {B : Comp d q s n}
  (hC : ∀ k, (C k).Bdd ρ T) (h : Comp.Lim C B)
include hρ hT hC h

/-- The laws converge. -/
lemma Comp.Lim.ex {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F) {N : ℝ≥0∞} (hN : N ≠ ∞) (hFN : ∀ z, F z ≤ N) :
    Tendsto (fun k => (C k).ex F) atTop (𝓝 (B.ex F)) := h.ex' (tight_of_fin hρ) hT hC hF hN hFN

lemma Comp.Lim.ex_le {F : (Fin n → Pt d q) → ℝ≥0∞} (hF : Measurable F) : B.ex F ≤ liminf (fun k => (C k).ex F) atTop :=
  h.ex_le' (tight_of_fin hρ) hT hC hF

end props2

end lim

/-! ### Compactness of the states -/

/-- **Compactness.** A sequence of grand-canonical states with a bounded kinetic energy and densities bounded by a fixed finite measure has a
subsequence along which all the components converge strongly. -/
theorem GC.exists_lim' {ρ : Measure (X d)} (hρ : TightM ρ) {T : ℝ≥0∞} (hT : T ≠ ∞) (Γ : ℕ → GC d q s) (h : ∀ k n, (Γ k n).Bdd ρ T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ' : GC d q s, ∀ n, Comp.Lim (fun k => Γ (φ k) n) (Γ' n) := by
  choose K hK hKC using fun n => exists_isCompact_red' d q n ρ hρ hT
  let x : ℕ → ∀ n, Lp ℂ 2 (natMeas (confMeas d q (Fin n))) := fun k n =>
    (memLp_two_of (Γ k n).rψ_meas (Γ k n).rψ_fin).toLp
  obtain ⟨y, hy, φ, hφ, hlim⟩ := (isCompact_univ_pi hK).tendsto_subseq (x := x) fun k n _ => hKC n s (Γ k n) (h k n)
  refine ⟨φ, hφ, ?_⟩
  have key : ∀ n, ∃ B : Comp d q s n, Comp.Lim (fun k => Γ (φ k) n) B := by
    intro n
    have h1 : Tendsto (fun k => x (φ k) n) atTop (𝓝 (y n)) := (tendsto_pi_nhds.1 hlim) n
    set v₀ : ℕ × (Fin n → Pt d q) → ℂ := fun p => y n p with hv₀
    have hv₀m : Measurable v₀ := (Lp.stronglyMeasurable (y n)).measurable
    have hl0 : Tendsto (fun k => ∫⁻ z, ‖(Γ (φ k) n).rψ z - v₀ z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n)))) atTop (𝓝 0) := by
      have h2 := ENNReal.Tendsto.pow (n := 2) ((tendsto_iff_edist_tendsto_0).1 h1)
      rw [zero_pow two_ne_zero] at h2
      refine h2.congr fun k => ?_
      rw [Lp.edist_def, Flow.eLpNorm_two_sq (((Lp.stronglyMeasurable _).sub (Lp.stronglyMeasurable _)).aestronglyMeasurable)]
      refine lintegral_congr_ae ?_
      filter_upwards [(memLp_two_of (Γ (φ k) n).rψ_meas (Γ (φ k) n).rψ_fin).coeFn_toLp] with p hp
      rw [Pi.sub_apply]
      have hp' : (x (φ k) n) p = (Γ (φ k) n).rψ p := hp
      show ‖(x (φ k) n) p - v₀ p‖ₑ ^ 2 = _
      rw [hp']
    have hsy := lim_symm (s := s) (fun k => (Γ (φ k) n).rψ_meas) hv₀m (fun k => (Γ (φ k) n).red.symm) hl0
    have hfin : ∫⁻ z, ‖symW s v₀ z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) ≠ ∞ := by
      rw [lintegral_congr_ae (g := fun z => ‖v₀ z‖ₑ ^ 2) (by filter_upwards [hsy] with z hz; rw [hz])]
      exact lintegral_sq_of_memLp (Lp.memLp (y n))
    refine ⟨Comp.ofN (symW s v₀) (measurable_symW hv₀m) (fun π m z => symW_symm v₀ π m z) hfin, _, _, _, _, rfl, ?_⟩
    refine hl0.congr fun k => lintegral_congr_ae ?_
    filter_upwards [hsy] with z hz
    rw [hz]
  choose Γ' hΓ' using key
  exact ⟨Γ', hΓ'⟩

theorem GC.exists_lim {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {T : ℝ≥0∞} (hT : T ≠ ∞) (Γ : ℕ → GC d q s) (h : ∀ k n, (Γ k n).Bdd ρ T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ' : GC d q s, ∀ n, Comp.Lim (fun k => Γ (φ k) n) (Γ' n) := GC.exists_lim' (tight_of_fin hρ) hT Γ h

end GCOT
