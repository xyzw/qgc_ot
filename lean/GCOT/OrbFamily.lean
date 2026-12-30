import GCOT.Gram
import GCOT.CompRed
import GCOT.OrbOcc
import GCOT.Existence

/-!
# The one-particle density matrix of a fermionic state

The one-particle density matrix of a state is written as `γ = ∑_j |v_j⟩⟨v_j|` with a sequence of orbitals `v_j`. By the Pauli principle we have
`∑_j |⟨φ, v_j⟩|² ≤ 1` for every normalized `φ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q m : ℕ} {s : Stat}

lemma measurePreserving_const_one : MeasurePreserving (fun p : Pt d q => fun _ : Fin 1 => p) (ptMeas d q) (confMeas d q (Fin 1)) := by
  have h := (measurePreserving_funUnique (ptMeas d q) (Fin 1)).symm
  have e0 : (fun p : Pt d q => fun _ : Fin 1 => p) = ⇑(MeasurableEquiv.funUnique (Fin 1) (Pt d q)).symm := by
    ext1 p
    apply (MeasurableEquiv.funUnique (Fin 1) (Pt d q)).injective
    rw [MeasurableEquiv.apply_symm_apply]; rfl
  rw [e0]
  unfold confMeas
  convert h

/-- The change of variables. -/
def kap (i : Fin (m + 1)) {Ω : Type} (z : (Ω × (Fin m → Pt d q)) × (Fin 1 → Pt d q)) : Ω × (Fin (m + 1) → Pt d q) := insO i (z.1, z.2 0)

lemma measurePreserving_kap (i : Fin (m + 1)) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] :
    MeasurePreserving (kap (d := d) (q := q) i (Ω := Ω)) ((cfgM (ptMeas d q) μ m).prod (confMeas d q (Fin 1))) (μ.prod (confMeas d q (Fin (m + 1)))) := by
  have h1 := measurePreserving_insO (ptMeas d q) μ i
  have h2 : MeasurePreserving (fun z : Fin 1 → Pt d q => z 0) (confMeas d q (Fin 1)) (ptMeas d q) := measurePreserving_funUnique (ptMeas d q) (Fin 1)
  exact h1.comp ((MeasurePreserving.id _).prod h2)

lemma kap_move (i : Fin (m + 1)) {Ω : Type} (v : X d) (y : Ω × (Fin m → Pt d q)) (z : Fin 1 → Pt d q) :
    kap i (y, moveOne 0 v z) = ((kap i (y, z)).1, moveOne i v (kap i (y, z)).2) := by
  unfold kap insO
  refine Prod.ext rfl ?_
  ext1 j
  dsimp only
  rw [moveOne_same]
  refine Fin.succAboveCases i ?_ (fun l => ?_) j
  · rw [moveOne_same]; simp
  · rw [moveOne_of_ne (Fin.succAbove_ne i l)]; simp

/-- One particle of a component, as a one-particle state. -/
noncomputable def Comp.part1 (C : Comp d q s (m + 1)) (i : Fin (m + 1)) : Comp d q s 1 where
  Ω := C.Ω × (Fin m → Pt d q)
  mΩ := inferInstance
  μ := cfgM (ptMeas d q) C.μ m
  sf := inferInstance
  ψ := C.ψ ∘ kap i
  meas := C.meas.comp (measurePreserving_kap i C.μ).measurable
  symm := fun π p z => by rw [Subsingleton.elim π 1]; cases s <;> simp [Stat.sgn]
  fin := by
    have h := (measurePreserving_kap (d := d) (q := q) i C.μ).lintegral_comp C.measurable_sq
    have h2 := C.fin
    unfold mass at h2 ⊢
    rw [← h] at h2
    exact h2

variable (C : Comp d q s (m + 1)) (i : Fin (m + 1))

lemma Comp.part1_ex {f : Pt d q → ℝ≥0∞} (hf : Measurable f) : (C.part1 i).ex (fun z => f (z 0)) = C.ex fun z => f (z i) := by
  have h := (measurePreserving_kap (d := d) (q := q) i C.μ).lintegral_comp (f := fun z => f (z.2 i) * ‖C.ψ z‖ₑ ^ 2)
    ((hf.comp (by fun_prop)).mul C.measurable_sq)
  refine Eq.trans ?_ h
  refine lintegral_congr fun z => ?_
  show f (z.2 0) * _ = f ((kap i z).2 i) * _
  unfold kap
  rw [insO_at]; rfl

lemma Comp.part1_trace : (C.part1 i).trace = C.trace := by
  have := C.part1_ex i (f := 1) measurable_one
  rw [Comp.trace_eq_ex, Comp.trace_eq_ex]
  exact this

lemma Comp.part1_kinetic : (C.part1 i).kinetic = kinOne C.μ i C.ψ := by
  unfold Comp.kinetic kin
  rw [Fin.sum_univ_one]
  unfold kinOne
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Flow.energy_comp _ _ (measurePreserving_kap i C.μ) (fun t y => kap_move i _ y.1 y.2) C.meas

/-- The orbitals of a component. -/
noncomputable def Comp.orb (j : ℕ) (p : Pt d q) : ℂ := (C.part1 i).red.ψ (j, fun _ => p)

lemma Comp.measurable_orb (j : ℕ) : Measurable (C.orb i j) :=
  (C.part1 i).red.meas.comp (measurable_const.prodMk measurePreserving_const_one.measurable)

lemma Comp.lintegral_orb_prod {F : ℕ × Pt d q → ℝ≥0∞} {G : ℕ × (Fin 1 → Pt d q) → ℝ≥0∞} (hG : Measurable G) (h : ∀ j p, F (j, p) = G (j, fun _ => p)) :
    ∑' j, ∫⁻ p, F (j, p) ∂(ptMeas d q) = ∫⁻ z, G z ∂(natMeas (confMeas d q (Fin 1))) := by
  unfold natMeas
  rw [lintegral_countable_prod _ hG]
  refine tsum_congr fun j => ?_
  simp_rw [h]
  exact measurePreserving_const_one.lintegral_comp (hG.comp measurable_prodMk_left)

/-- The density of the orbitals. -/
lemma Comp.lintegral_orb {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {T : ℝ≥0∞} (hT : T ≠ ∞) (hC : C.Bdd ρ T) {f : Pt d q → ℝ≥0∞} (hf : Measurable f) :
    ∑' j, ∫⁻ p, f p * ‖C.orb i j p‖ₑ ^ 2 ∂(ptMeas d q) = C.ex fun z => f (z i) := by
  have hB : (C.part1 i).Bdd ρ T := by
    refine ⟨by rw [C.part1_trace]; exact hC.tr, ?_, ?_⟩
    · rw [C.part1_kinetic]
      exact (Finset.single_le_sum (f := fun i => kinOne C.μ i C.ψ) (fun _ _ => zero_le) (Finset.mem_univ i)).trans hC.kin
    · refine le_trans ?_ hC.dens
      refine Measure.le_iff.2 fun A hA => ?_
      rw [Comp.dens_apply _ hA, Comp.dens_apply _ hA]
      have e1 : (oneSum (A.indicator 1) Finset.univ : (Fin 1 → Pt d q) → ℝ≥0∞) = fun z => (A.indicator 1 (z 0).1 : ℝ≥0∞) := by
        ext1 z; unfold oneSum; rw [Fin.sum_univ_one]
      rw [e1, C.part1_ex i (f := fun p => A.indicator 1 p.1) ((measurable_one.indicator hA).comp measurable_fst)]
      refine lintegral_mono fun z => ?_
      gcongr
      unfold oneSum
      exact Finset.single_le_sum (f := fun i => (A.indicator 1 (z.2 i).1 : ℝ≥0∞)) (fun _ _ => zero_le) (Finset.mem_univ i)
  have hF : Measurable fun z : Fin 1 → Pt d q => f (z 0) := hf.comp (measurable_pi_apply 0)
  rw [← C.part1_ex i hf, ← hB.ex_red hρ hT hF]
  exact Comp.lintegral_orb_prod (F := fun x => f x.2 * ‖C.orb i x.1 x.2‖ₑ ^ 2) (G := fun z => f (z.2 0) * ‖(C.part1 i).red.ψ z‖ₑ ^ 2)
    ((hF.comp measurable_snd).mul (C.part1 i).red.measurable_sq) fun j p => rfl

/-- The kinetic energy of the orbitals. -/
lemma Comp.ptE_orb_le : ∑' j, ptE (C.orb i j) ≤ kinOne C.μ i C.ψ := by
  rw [← C.part1_kinetic]
  refine le_trans (le_of_eq ?_) (C.part1 i).kinetic_red_le
  unfold ptE Comp.kinetic kin
  rw [Fin.sum_univ_one]
  unfold kinOne
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold Flow.energy
  rw [tsum_iSup_of_monotone fun j => Flow.quot_mono _ (C.measurable_orb i j)]
  refine iSup_congr fun k => ?_
  unfold Flow.quot Flow.incr
  rw [ENNReal.tsum_mul_left]
  congr 1
  set τ := partFlow d q (Fin 1) 0 (coord c) with hτ
  have hm : Measurable fun z : ℕ × (Fin 1 → Pt d q) => ‖(C.part1 i).red.ψ (z.1, τ.act (step k) z.2) - (C.part1 i).red.ψ z‖ₑ ^ 2 :=
    (((C.part1 i).red.meas.comp (measurable_fst.prodMk ((τ.mp _).measurable.comp measurable_snd))).sub (C.part1 i).red.meas).eNorm.pow_const 2
  refine Comp.lintegral_orb_prod (F := fun x => ‖C.orb i x.1 ((ptFlow d q (coord c)).act (step k) x.2) - C.orb i x.1 x.2‖ₑ ^ 2) hm fun j p => ?_
  have e : τ.act (step k) (fun _ => p) = fun _ => Pt.shift (step k • coord c) p := by
    ext1 l
    rw [Subsingleton.elim l 0]
    exact moveOne_same (0 : Fin 1) (step k • coord c) (fun _ => p)
  show _ = ‖(C.part1 i).red.ψ (j, τ.act (step k) fun _ => p) - (C.part1 i).red.ψ (j, fun _ => p)‖ₑ ^ 2
  rw [e]; rfl

/-- The scalar products with the orbitals. -/
lemma Comp.inner_orb_le {φ : Pt d q → ℂ} (hφ : Measurable φ) (hφ2 : ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂(ptMeas d q) ≠ ∞) :
    ∑' j, ‖∫ p, conj (φ p) * C.orb i j p ∂(ptMeas d q)‖ₑ ^ 2 ≤ ∫⁻ y, ‖ann (ptMeas d q) φ i C.ψ y‖ₑ ^ 2 ∂(cfgM (ptMeas d q) C.μ m) := by
  rcases isEmpty_or_nonempty (Pt d q) with hE | ⟨⟨p₀⟩⟩
  · have h0 : ptMeas d q = 0 := Measure.eq_zero_of_isEmpty _
    simp [h0]
  set e' := evec (C.part1 i).μ (confMeas d q (Fin 1)) (hcell d q 1) (C.part1 i).ψ with he'
  let e : ℕ → C.Ω × (Fin m → Pt d q) → ℂ := fun j y => e' j y
  have hem : ∀ j, Measurable (e j) := fun j => (Lp.stronglyMeasurable (e' j)).measurable
  have hg : Measurable fun z : (C.Ω × (Fin m → Pt d q)) × (Fin 1 → Pt d q) => ann (ptMeas d q) φ i C.ψ z.1 := (measurable_ann _ hφ i C.meas).comp measurable_fst
  refine le_trans (le_of_eq (tsum_congr fun j => ?_)) (redu_bessel (C.part1 i).μ (confMeas d q (Fin 1)) (h := hcell d q 1) (f := (C.part1 i).ψ) hg fun _ => p₀)
  congr 2
  have hH : MemLp (fun z : (C.Ω × (Fin m → Pt d q)) × Pt d q => C.ψ (insO i z)) 2 ((cfgM (ptMeas d q) C.μ m).prod (ptMeas d q)) := by
    have h1 := measurePreserving_insO (ptMeas d q) C.μ i
    refine memLp_two_of (C.meas.comp h1.measurable) ?_
    have h2 := h1.lintegral_comp C.measurable_sq
    exact ne_of_eq_of_ne h2 C.fin
  have hG : MemLp (fun z : (C.Ω × (Fin m → Pt d q)) × Pt d q => e j z.1 * φ z.2) 2 ((cfgM (ptMeas d q) C.μ m).prod (ptMeas d q)) := by
    refine memLp_two_of (((hem j).comp measurable_fst).mul (hφ.comp measurable_snd)) ?_
    simp_rw [eNorm_mul, mul_pow]
    rw [lintegral_prod_mul (f := fun y => ‖e j y‖ₑ ^ 2) (g := fun p => ‖φ p‖ₑ ^ 2) ((hem j).eNorm.pow_const 2).aemeasurable (hφ.eNorm.pow_const 2).aemeasurable]
    refine ENNReal.mul_ne_top ?_ hφ2
    have h3 := (Lp.memLp (e' j)).eLpNorm_lt_top
    have h4 := Flow.eLpNorm_two_sq (μ := (C.part1 i).μ) (hem j).aestronglyMeasurable
    exact ne_of_eq_of_ne h4.symm (ENNReal.pow_ne_top h3.ne)
  have hint := (integrable_conj_mul hG hH).swap
  have hsw := integral_integral_swap (f := fun (p : Pt d q) (y : C.Ω × (Fin m → Pt d q)) => conj (e j y * φ p) * C.ψ (insO i (y, p))) hint
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (hsw.trans (integral_congr_ae (ae_of_all _ fun y => ?_)))
  · show conj (φ p) * ∫ y, conj (e j y) * C.ψ (insO i (y, p)) ∂(cfgM (ptMeas d q) C.μ m) = ∫ y, conj (e j y * φ p) * C.ψ (insO i (y, p)) ∂(cfgM (ptMeas d q) C.μ m)
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [map_mul]; ring
  · show ∫ p, conj (e j y * φ p) * C.ψ (insO i (y, p)) ∂(ptMeas d q) = conj (e j y) * ∫ p, conj (φ p) * C.ψ (insO i (y, p)) ∂(ptMeas d q)
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [map_mul]; ring

/-- **The one-particle density matrix** of a fermionic state: a sequence of orbitals with the density of the state, no more kinetic energy, and
with `γ = ∑_j |v_j⟩⟨v_j| ≤ 1`. -/
theorem GC.exists_orbitals {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) {Γ : GC d q .fermion} (ht : Γ.tot = 1) (hd : Γ.dens = ρ) (hk : Γ.kinetic ≠ ∞) :
    ∃ v : ℕ → Pt d q → ℂ, (∀ j, Measurable (v j)) ∧
      (∀ f : X d → ℝ≥0∞, Measurable f → ∑' j, ∫⁻ p, f p.1 * ‖v j p‖ₑ ^ 2 ∂(ptMeas d q) = ∫⁻ x, f x ∂ρ) ∧
      ∑' j, ptE (v j) ≤ Γ.kinetic ∧
      ∀ φ : Pt d q → ℂ, Measurable φ → ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂(ptMeas d q) = 1 → ∑' j, ‖∫ p, conj (φ p) * v j p ∂(ptMeas d q)‖ₑ ^ 2 ≤ 1 := by
  obtain ⟨hden⟩ := nonempty_denumerable (PIdx × ℕ)
  let E : ℕ ≃ PIdx × ℕ := (Denumerable.eqv (PIdx × ℕ)).symm
  let V : PIdx × ℕ → Pt d q → ℂ := fun a => (Γ (a.1.1 + 1)).orb a.1.2 a.2
  have hsum : ∀ g : PIdx × ℕ → ℝ≥0∞, ∑' j, g (E j) = ∑' n, ∑ i : Fin (n + 1), ∑' j, g (⟨n, i⟩, j) := fun g => by
    rw [E.tsum_eq g, tsum_prod', tsum_pidx]
  refine ⟨fun j => V (E j), fun j => Comp.measurable_orb _ _ _, fun f hf => ?_, ?_, fun φ hφ hφ1 => ?_⟩
  · rw [hsum fun a => ∫⁻ p, f p.1 * ‖V a p‖ₑ ^ 2 ∂(ptMeas d q)]
    have e1 : ∀ (n : ℕ) (i : Fin (n + 1)), ∑' j, ∫⁻ p, f p.1 * ‖V (⟨n, i⟩, j) p‖ₑ ^ 2 ∂(ptMeas d q) = (Γ (n + 1)).ex fun z => f (z i).1 := fun n i =>
      (Γ (n + 1)).lintegral_orb i hρ hk (GC.bdd ht hd le_rfl (n + 1)) (f := fun p => f p.1) (hf.comp measurable_fst)
    simp_rw [e1]
    rw [← hd, GC.dens, lintegral_sum_measure, tsum_drop (g := fun n => ∫⁻ x, f x ∂(Γ n).dens)]
    · refine tsum_congr fun n => ?_
      rw [← Comp.ex_oneSum _ hf, Comp.lintegral_dens _ hf]
    · rw [Comp.lintegral_dens _ hf]
      unfold Comp.ex expect oneSum
      simp
  · rw [hsum fun a => ptE (V a)]
    refine (tsum_le_tsum fun n => Finset.sum_le_sum fun i _ => (Γ (n + 1)).ptE_orb_le i).trans ?_
    exact tsum_comp_le_tsum_of_injective (add_left_injective 1) fun n => (Γ n).kinetic
  · rw [hsum fun a => ‖∫ p, conj (φ p) * V a p ∂(ptMeas d q)‖ₑ ^ 2]
    refine (tsum_le_tsum fun n => Finset.sum_le_sum fun i _ => (Γ (n + 1)).inner_orb_le i hφ (by rw [hφ1]; exact ENNReal.one_ne_top)).trans ?_
    refine (tsum_le_tsum fun n => ((Γ (n + 1)).occ_le hφ hφ1)).trans ?_
    rw [← ht]
    exact tsum_comp_le_tsum_of_injective (add_left_injective 1) fun n => (Γ n).trace

end GCOT
