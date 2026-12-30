import GCOT.PotMin
import GCOT.Exchange

/-!
# Localizing by independent particle removal (`eq:exc_removal`)

A subset of the particles is retained independently with probability `a(x)²`
at position `x`. Only the gradients in the retained variables enter the
kinetic energy. The localization works in every particle sector at once.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section
namespace GCOT

variable {d q n : ℕ} {s : Stat} {w : X d → ℝ≥0∞}

namespace Removal

variable {I : Type} [Fintype I] [DecidableEq I]

lemma sum_keep (A B : I → ℝ≥0∞) (h : ∀ i, A i + B i = 1) (i : I) :
    ∑ S, loc S A B * (if i ∈ S then 1 else 0) = A i := by
  have e (S : Finset I) :
      loc S A B * (if i ∈ S then 1 else 0) = loc S A (Function.update B i 0) := by
    have hu := loc_update S A B i (A i) 0
    have hv := loc_update S A B i (A i) (B i)
    rw [Function.update_eq_self] at hu
    rw [Function.update_eq_self, Function.update_eq_self] at hv
    rw [hu, hv]
    split_ifs <;> simp
  simp_rw [e]
  rw [sum_loc, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Function.update_of_ne hj, h]
  · simp

lemma one_body (A B : I → ℝ≥0∞) (h : ∀ i, A i + B i = 1) (f : I → ℝ≥0∞) :
    ∑ S, loc S A B * (∑ i ∈ S, f i) = ∑ i, A i * f i := by
  have e (S : Finset I) : ∑ i ∈ S, f i = ∑ i, (if i ∈ S then 1 else 0) * f i := by
    simp [ite_mul, Finset.sum_ite_mem]
  simp_rw [e, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, sum_keep A B h]

lemma two_body (A B : I → ℝ≥0∞) (h : ∀ i, A i + B i = 1) (z : I → Pt d q) :
    ∑ S, loc S A B * pairSum w S z =
      ∑ i, ∑ j ∈ Finset.univ.erase i, A i * A j * w ((z i).1 - (z j).1) := by
  simp_rw [pairSum_eq, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_mul, sum_loc_mem A B h (Finset.ne_of_mem_erase hj).symm]

/-- If `i` is retained, all the other selection factors form a partition of unity,
constant along translations of `i`. -/
lemma incr_keep (θ : X d → ℝ) (i : I) (z : I → Pt d q) (v : X d) (x y : ℂ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset I => i ∈ S),
      ‖(partU (fun _ => true) θ S (moveOne i v z) : ℂ) * x -
        (partU (fun _ => true) θ S z : ℂ) * y‖ₑ ^ 2 =
    ‖(Real.cos (θ ((moveOne i v z) i).1) : ℂ) * x - (Real.cos (θ (z i).1) : ℂ) * y‖ₑ ^ 2 := by
  rw [moveOne_same]
  simp only [Pt.shift]
  let A (j : I) := Real.cos (θ (z j).1)
  let B (j : I) := Real.sin (θ (z j).1)
  let U (S : Finset I) := loc S (Function.update A i 1) (Function.update B i 0)
  have hU : ∑ S, ENNReal.ofReal (U S ^ 2) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    unfold U
    simp_rw [loc_pow]
    rw [sum_loc, Finset.prod_eq_one, ENNReal.ofReal_one]
    intro j _
    by_cases hj : j = i
    · simp [hj]
    rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact Real.cos_sq_add_sin_sq _
  let b := (Real.cos (θ ((z i).1 + v)) : ℂ) * x - (Real.cos (θ (z i).1) : ℂ) * y
  calc
    _ = ∑ S, ENNReal.ofReal (U S ^ 2) * ‖b‖ₑ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
        have h0 : partU (fun _ => true) θ S z = U S * A i := by
          have h := loc_update S A B i (A i) (B i)
          rw [Function.update_eq_self, Function.update_eq_self, ite_eq_left hi] at h
          change loc S A B = _ * _
          rw [h, show U S = _ from loc_update S A B i 1 0, ite_eq_left hi]; ring
        have h1 : partU (fun _ => true) θ S (moveOne i v z) =
            U S * Real.cos (θ ((z i).1 + v)) := by
          let a := Real.cos (θ ((z i).1 + v))
          let b' := Real.sin (θ ((z i).1 + v))
          have hu : partU (fun _ => true) θ S (moveOne i v z) =
              loc S (Function.update A i a) (Function.update B i b') := by
            unfold partU
            congr 1
            · ext1 j; by_cases hj : j = i
              · subst j; rw [moveOne_same, Function.update_self]; rfl
              rw [moveOne_of_ne hj, Function.update_of_ne hj]; rfl
            · ext1 j; by_cases hj : j = i
              · subst j; rw [moveOne_same, Function.update_self]; rfl
              rw [moveOne_of_ne hj, Function.update_of_ne hj]; rfl
          rw [hu, loc_update, show U S = _ from loc_update S A B i 1 0, ite_eq_left hi, ite_eq_left hi]
          unfold a; ring
        rw [h0, h1, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, mul_assoc, ← mul_sub,
          eNorm_mul, mul_pow, Flow.enorm_sq_eq_ofReal (U S : ℂ), Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp [hi, U, loc_update]
    _ = _ := by rw [← Finset.sum_mul, hU, one_mul]


lemma kinetic_keep (C : Comp d q s n) {θ : X d → ℝ} (hθ : Measurable θ) (i : Fin n) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
      kinOne C.μ i (fun z => (partU (fun _ => true) θ S z.2 : ℂ) * C.ψ z) =
    kinOne C.μ i (fun z => (Real.cos (θ (z.2 i).1) : ℂ) * C.ψ z) := by
  let T := Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S)
  let f (S : Finset (Fin n)) (z : C.Ω × (Fin n → Pt d q)) :=
    (partU (fun _ => true) θ S z.2 : ℂ) * C.ψ z
  let g (z : C.Ω × (Fin n → Pt d q)) := (Real.cos (θ (z.2 i).1) : ℂ) * C.ψ z
  have hf (S) : Measurable (f S) :=
    (Complex.measurable_ofReal.comp ((measurable_partU _ hθ S).comp measurable_snd)).mul C.meas
  have hg : Measurable g :=
    (Complex.measurable_ofReal.comp (Real.measurable_cos.comp (hθ.comp (by fun_prop)))).mul C.meas
  unfold kinOne
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  let τ := (partFlow d q (Fin n) i (coord c)).prodRight C.μ
  have he (k : ℕ) : ∑ S ∈ T, τ.quot (f S) k = τ.quot g k := by
    unfold Flow.quot Flow.incr
    have hfm (S) : Measurable fun z => ‖f S (τ.act (step k) z) - f S z‖ₑ ^ 2 :=
      (((hf S).comp (τ.mp (step k)).measurable).sub (hf S)).eNorm.pow_const 2
    rw [← Finset.mul_sum, ← lintegral_finsetSum _ (fun S _ => hfm S)]
    apply congrArg ((4 : ℝ≥0∞) ^ k * ·)
    refine lintegral_congr fun z => ?_
    exact incr_keep θ i z.2 (step k • coord c) (C.ψ (τ.act (step k) z)) (C.ψ z)
  have h := tendsto_finsetSum T (fun S _ => τ.tendsto_quot (hf S))
  simp_rw [he] at h
  exact tendsto_nhds_unique h (τ.tendsto_quot hg)

set_option maxHeartbeats 650000 in
lemma admissible (C : Comp d q s n) (θ : X d → ℝ) (S : Finset (Fin n)) :
    s.Adm S (fun z => (partU (fun _ => true) θ S z.2 : ℂ) * C.ψ z) := by
  cases s with
  | boson => trivial
  | fermion =>
    intro π hπ p z
    have hmem (i : Fin n) : π i ∈ S ↔ i ∈ S := by
      by_cases hi : i ∈ S
      · refine iff_of_true ?_ hi
        by_contra hn
        exact hn ((π.injective (hπ (π i) hn)).symm ▸ hi)
      rw [hπ i hi]
    have hpart : partU (fun _ => true) θ S (z ∘ π) = partU (fun _ => true) θ S z := by
      unfold partU loc
      apply congrArg₂ (· * ·)
      · refine Finset.prod_bij (fun i _ => π i) (fun i hi => (hmem i).mpr hi)
          (fun _ _ _ _ he => π.injective he) ?_ (fun _ _ => rfl)
        intro i hi
        exact ⟨π.symm i, (hmem _).mp (by simpa), π.apply_symm_apply i⟩
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp only [Function.comp_apply, hπ i (Finset.mem_compl.mp hi)]
    dsimp only
    rw [hpart, C.symm]
    simp only [Stat.sgn]; ring


set_option maxHeartbeats 850000 in
/-- Localization of a single sector. The resulting state can have any particle
number between zero and the original one. -/
lemma sector (C : Comp d q s n) (ħ : ℝ) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {a : X d → ℝ} (ham : Measurable a) (ha : ∀ x, |a x| ≤ 1) :
    ∃ R : GC d q s, R.tot = C.trace ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂R.dens =
        ∫⁻ x, ENNReal.ofReal (a x ^ 2) * φ x ∂C.dens) ∧
      R.energy ħ w ≤
        ENNReal.ofReal (ħ ^ 2) * ∑ i, kinOne C.μ i (fun z => (a (z.2 i).1 : ℂ) * C.ψ z) +
        2⁻¹ * ∫⁻ p, ENNReal.ofReal (a p.1 ^ 2) * ENNReal.ofReal (a p.2 ^ 2) *
          w (p.1 - p.2) ∂C.pair := by
  let θ x := Real.arccos (a x)
  have hθ : Measurable θ := Real.continuous_arccos.measurable.comp ham
  have hcos (x) : Real.cos (θ x) = a x :=
    Real.cos_arccos (abs_le.mp (ha x)).1 (abs_le.mp (ha x)).2
  let f (S : Finset (Fin n)) (z : C.Ω × (Fin n → Pt d q)) :=
    (partU (fun _ => true) θ S z.2 : ℂ) * C.ψ z
  have hf (S) : Measurable (f S) :=
    (Complex.measurable_ofReal.comp ((measurable_partU _ hθ S).comp measurable_snd)).mul C.meas
  have ht : ∑ S, mass C.μ (f S) = C.trace := by
    unfold f
    simp_rw [mass_eq_expect]
    rw [sum_expect_partU _ _ hθ C.meas (fun _ => measurable_one)]
    simp only [Pi.one_apply, mul_one, sum_ofReal_partU_sq]
    exact C.trace_eq_ex.symm
  have hfin (S) : mass C.μ (f S) ≠ ∞ :=
    ne_top_of_le_ne_top C.trace_ne_top (ht ▸
      Finset.single_le_sum (f := fun S => mass C.μ (f S)) (fun _ _ => zero_le) (Finset.mem_univ S))
  choose D h₁ h₂ h₃ h₄ using fun S => exists_comp s C.μ S (hf S) (hfin S) (admissible C θ S)
  obtain ⟨R, htR, hdR, heR⟩ := GC.exists_finite_sum ħ hw Finset.univ _ D
  refine ⟨R, by rw [htR]; simp_rw [h₁]; exact ht, ?_, ?_⟩
  · intro φ hφ
    rw [hdR, lintegral_finsetSum_measure]
    simp_rw [fun S => h₂ S φ hφ]
    unfold f
    have hm : Measurable (fun x => ENNReal.ofReal (a x ^ 2) * φ x) :=
      (ham.pow_const 2).ennreal_ofReal.fun_mul hφ
    rw [sum_expect_partU _ _ hθ C.meas (fun S => measurable_oneSum hφ S), C.lintegral_dens hm]
    unfold Comp.ex
    apply congrArg (expect C.μ C.ψ)
    ext1 z
    simp_rw [ofReal_partU_sq]
    have e := one_body _ _ (fun i => ofReal_amp_sq true (θ (z i).1)) (fun i => φ (z i).1)
    simpa only [ampA, ite_true, hcos, oneSum] using e
  have hcost : 2 * ∑ S, (D S).cost w =
      ∫⁻ p, ENNReal.ofReal (a p.1 ^ 2) * ENNReal.ofReal (a p.2 ^ 2) *
        w (p.1 - p.2) ∂C.pair := by
    rw [Finset.mul_sum]
    simp_rw [fun S => h₃ S w hw hwe]
    unfold f
    have hm : Measurable (fun p : X d × X d =>
        ENNReal.ofReal (a p.1 ^ 2) * ENNReal.ofReal (a p.2 ^ 2) * w (p.1 - p.2)) := by fun_prop
    rw [sum_expect_partU _ _ hθ C.meas (fun S => measurable_pairSum hw S), C.lintegral_pair hm]
    unfold Comp.ex
    apply congrArg (expect C.μ C.ψ)
    ext1 z
    simp_rw [ofReal_partU_sq]
    have e := two_body (w := w) _ _ (fun i => ofReal_amp_sq true (θ (z i).1)) z
    simpa only [ampA, ite_true, hcos] using e
  have hkin : ∑ S, (D S).kinetic ≤
      ∑ i, kinOne C.μ i (fun z => (a (z.2 i).1 : ℂ) * C.ψ z) := by
    refine (Finset.sum_le_sum fun S _ => h₄ S).trans_eq ?_
    have eq (S : Finset (Fin n)) : ∑ i ∈ S, kinOne C.μ i (f S) =
        ∑ i, if i ∈ S then kinOne C.μ i (f S) else 0 := by simp [Finset.sum_ite_mem]
    simp_rw [eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    simpa only [hcos] using kinetic_keep C hθ i
  refine heR.trans ?_
  unfold Comp.energy
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hcost, ← mul_assoc (2 : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  exact add_le_add (mul_le_mul_right hkin _) le_rfl


/-- Merge countably many contributions with the same particle number, using
the disjoint union of their auxiliary spaces. -/
lemma combine (C : ℕ → Comp d q s n) (hfin : ∑' j, (C j).trace ≠ ∞)
    (ħ : ℝ) (hw : Measurable w) :
    ∃ D : Comp d q s n, D.trace = ∑' j, (C j).trace ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂D.dens =
        ∑' j, ∫⁻ x, φ x ∂(C j).dens) ∧
      D.energy ħ w ≤ ∑' j, (C j).energy ħ w := by
  let m (j) := (C j).μ
  let f (z : (Σ j, (C j).Ω) × (Fin n → Pt d q)) :=
    (C z.1.1).ψ (z.1.2, z.2)
  have hf : Measurable f := measurable_sigma_prod fun j => (C j).meas
  have ht : mass (sigmaMeas m) f = ∑' j, (C j).trace :=
    lintegral_sigma_prod m _ (hf.eNorm.pow_const 2)
  let D : Comp d q s n := {
    Ω := Σ j, (C j).Ω
    mΩ := inferInstance
    μ := sigmaMeas m
    sf := inferInstance
    ψ := f
    meas := hf
    symm := fun π ω z => (C ω.1).symm π ω.2 z
    fin := ht.symm ▸ hfin }
  have hex (F : (Fin n → Pt d q) → ℝ≥0∞) (hF : Measurable F) :
      D.ex F = ∑' j, (C j).ex F := by
    have hm : Measurable (fun z => F z.2 * ‖f z‖ₑ ^ 2) :=
      (hF.comp measurable_snd).fun_mul (hf.eNorm.pow_const 2)
    exact lintegral_sigma_prod m _ hm
  refine ⟨D, ht, ?_, ?_⟩
  · intro φ hφ
    simp_rw [Comp.lintegral_dens _ hφ]
    exact hex _ (measurable_oneSum hφ _)
  have hk (i : Fin n) (c : Fin d) :
      ((partFlow d q (Fin n) i (coord c)).prodRight (sigmaMeas m)).energy f ≤
        ∑' j, ((partFlow d q (Fin n) i (coord c)).prodRight (C j).μ).energy (C j).ψ := by
    let τ := partFlow d q (Fin n) i (coord c)
    let T := τ.prodRight (sigmaMeas m)
    refine iSup_le fun k => ?_
    have hm : Measurable fun z => ‖f (T.act (step k) z) - f z‖ₑ ^ 2 :=
      ((hf.comp (T.mp (step k)).measurable).sub hf).eNorm.pow_const 2
    unfold Flow.quot Flow.incr
    rw [lintegral_sigma_prod m _ hm, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun j => (τ.prodRight (C j).μ).quot_le_energy (C j).ψ k
  have hkin : D.kinetic ≤ ∑' j, (C j).kinetic := by
    unfold Comp.kinetic kin kinOne
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    exact Finset.sum_le_sum fun c _ => hk i c
  have hcost : D.cost w = ∑' j, (C j).cost w := hex _ (Comp.measurable_cost hw)
  unfold Comp.energy
  rw [tsum_add, ENNReal.tsum_mul_left, hcost]
  exact add_le_add (mul_le_mul_right hkin _) le_rfl

lemma assemble (R : ℕ → GC d q s) (ht : ∑' j, (R j).tot = 1) (ħ : ℝ) (hw : Measurable w) :
    ∃ D : GC d q s, D.tot = 1 ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂D.dens =
        ∑' j, ∫⁻ x, φ x ∂(R j).dens) ∧
      D.energy ħ w ≤ ∑' j, (R j).energy ħ w := by
  have htot : ∑' n, ∑' j, (R j n).trace = 1 := by rw [tsum_comm]; exact ht
  have hf (n) : ∑' j, (R j n).trace ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [htot]; simp : ∑' n, ∑' j, (R j n).trace ≠ ∞)
      (le_tsum (fun n => ∑' j, (R j n).trace) n)
  choose D htD hdD heD using fun n => combine (fun j => R j n) (hf n) ħ hw
  refine ⟨D, (tsum_congr htD).trans htot, ?_, ?_⟩
  · intro φ hφ
    simp_rw [GC.lintegral_dens]
    rw [tsum_comm (f := fun j n => ∫⁻ x, φ x ∂(R j n).dens)]
    exact (GC.lintegral_dens D φ).trans (tsum_congr fun n => hdD n φ hφ)
  simp_rw [GC.energy_eq_tsum]
  rw [tsum_comm (f := fun j n => (R j n).energy ħ w)]
  exact (GC.energy_eq_tsum ħ w D).le.trans (tsum_le_tsum heD)

end Removal

/-- A grand-canonical trial state obtained by independently retaining each
particle at `x` with probability `a(x)²`. -/
theorem GC.exists_localize_removal (Γ : GC d q s) (ht : Γ.tot = 1) (hk : Γ.kinetic ≠ ∞)
    (hd : Γ.dens univ ≠ ∞) (ħ : ℝ) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {a : X d → ℝ} {L : ℝ≥0} (hL : LipschitzWith L a) (ha : ∀ x, |a x| ≤ 1) :
    ∃ D : GC d q s, D.tot = 1 ∧
      D.dens = Γ.dens.withDensity (fun x => ENNReal.ofReal (a x ^ 2)) ∧
      D.energy ħ w ≤ ENNReal.ofReal (ħ ^ 2) *
        ((∫⁻ x, ENNReal.ofReal (a x ^ 2) * Γ.theta x) + weiz fun x => a x * Γ.sqrtD x) +
        2⁻¹ * ∫⁻ p, ENNReal.ofReal (a p.1 ^ 2) * ENNReal.ofReal (a p.2 ^ 2) *
          w (p.1 - p.2) ∂Γ.pairS := by
  choose R htR hdR heR using fun n => Removal.sector (Γ n) ħ hw hwe hL.continuous.measurable ha
  obtain ⟨D, htD, hdD, heD⟩ := Removal.assemble R ((tsum_congr htR).trans ht) ħ hw
  refine ⟨D, htD, Comp.measure_ext_lintegral fun φ hφ => ?_, ?_⟩
  · rw [hdD φ hφ, lintegral_withDensity_eq_lintegral_mul _
      (hL.continuous.measurable.pow_const 2).ennreal_ofReal hφ, Γ.lintegral_dens]
    exact tsum_congr fun n => hdR n φ hφ
  refine heD.trans ((tsum_le_tsum heR).trans_eq ?_)
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, Γ.sum_kinOne_loc hk hd hL ha,
    GC.pairS, lintegral_sum_measure]

/-- The variational bound used in `eq:exc_removal_expansion`. It applies to
both statistics, including states with unbounded particle-number support. -/
theorem GC.localize_removal (Γ : GC d q s) (ht : Γ.tot = 1) (hk : Γ.kinetic ≠ ∞)
    (hd : Γ.dens univ ≠ ∞) (ħ : ℝ) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {a : X d → ℝ} {L : ℝ≥0} (hL : LipschitzWith L a) (ha : ∀ x, |a x| ≤ 1) :
    GC.universalF d q s ħ w (Γ.dens.withDensity fun x => ENNReal.ofReal (a x ^ 2)) ≤
      ENNReal.ofReal (ħ ^ 2) *
        ((∫⁻ x, ENNReal.ofReal (a x ^ 2) * Γ.theta x) + weiz fun x => a x * Γ.sqrtD x) +
      2⁻¹ * ∫⁻ p, ENNReal.ofReal (a p.1 ^ 2) * ENNReal.ofReal (a p.2 ^ 2) *
        w (p.1 - p.2) ∂Γ.pairS := by
  obtain ⟨D, htD, hdD, heD⟩ := Γ.exists_localize_removal ht hk hd ħ hw hwe hL ha
  exact iInf_le_of_le D (iInf_le_of_le htD (iInf_le_of_le hdD heD))

end GCOT
