import GCOT.Split

/-!
# The variational inequality for trial states built from several particles

If `Γ` is a minimizer, and if a finite family of functions `f a` with subsets `S a` of the particles
has the total mass and the total density of the product of the components `Γ_N` and `Γ_K`, then the
energy of the trial states obtained by separating the particles in `S a` from the other ones is at
least the energy of `Γ_N` plus that of `Γ_K` (suitably normalized). This is `lem:optimality_AB`
(Lemma 4.1), combined with the extraction of the particles of `GCOT.Split`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

lemma Comp.energy_smul {d q n : ℕ} {s : Stat} (ħ : ℝ) (w : X d → ℝ≥0∞) (c : ℝ≥0)
    (C : Comp d q s n) : (C.smul c).energy ħ w = c * C.energy ħ w := by
  unfold Comp.energy
  rw [Comp.kinetic_smul, Comp.cost_smul]; ring

/-- The weights used to modify the components `N` and `K`. -/
noncomputable def mixWeight (N K : ℕ) (a b : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  2⁻¹ * ((if n = N then b else 0) + if n = K then a else 0)

lemma mixWeight_le_one (N K : ℕ) {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) (n : ℕ) :
    mixWeight N K a b n ≤ 1 := by
  have h1 : (if n = N then b else 0) ≤ 1 := by split_ifs <;> simp [hb]
  have h2 : (if n = K then a else 0) ≤ 1 := by split_ifs <;> simp [ha]
  calc mixWeight N K a b n ≤ 2⁻¹ * (1 + 1) := by unfold mixWeight; gcongr
    _ = 1 := by rw [one_add_one_eq_two]; exact inv_mul_cancel₀ (by norm_num)

lemma tsum_mixWeight (N K : ℕ) (a b : ℝ≥0) (u : ℕ → ℝ≥0∞) :
    ∑' n, (mixWeight N K a b n : ℝ≥0∞) * u n = 2⁻¹ * (b * u N + a * u K) := by
  have h : ∀ n, (mixWeight N K a b n : ℝ≥0∞) * u n
      = 2⁻¹ * ((if n = N then (b : ℝ≥0∞) * u n else 0) + if n = K then (a : ℝ≥0∞) * u n else 0) := by
    intro n
    unfold mixWeight
    rw [ENNReal.coe_mul, ENNReal.coe_inv_two, ENNReal.coe_add, mul_assoc, add_mul]
    congr 2
    · split_ifs <;> simp
    · split_ifs <;> simp
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, tsum_add, tsum_ite_eq N (fun n => (b : ℝ≥0∞) * u n),
    tsum_ite_eq K (fun n => (a : ℝ≥0∞) * u n)]

/-- **Variational inequality for the separation of particles.** -/
theorem GC.IsMinimizer.master {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q s} (h : Γ.IsMinimizer ħ w) (N K : ℕ)
    {A : Type} [Fintype A] [DecidableEq A] {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    (S : A → Finset ι) {f : A → P × (ι → Pt d q) → ℂ} (hf : ∀ a, Measurable (f a))
    (h1 : ∀ a, s.Adm (S a) (f a)) (h2 : ∀ a, s.Adm (S a)ᶜ (f a))
    (hm : ∑ a, mass μ (f a) = (Γ K).trace * (Γ N).trace)
    (hd : ∀ φ : X d → ℝ≥0∞, Measurable φ → ∑ a, expect μ (f a) (oneSum φ Finset.univ)
      = (Γ K).trace * ∫⁻ x, φ x ∂(Γ N).dens + (Γ N).trace * ∫⁻ x, φ x ∂(Γ K).dens) :
    2 * ((Γ K).trace * (Γ N).energy ħ w + (Γ N).trace * (Γ K).energy ħ w)
      ≤ ∑ a, (2 * (ENNReal.ofReal (ħ ^ 2) * kin μ (f a))
        + (expect μ (f a) (pairSum w (S a)) + expect μ (f a) (pairSum w (S a)ᶜ))) := by
  have htN := (Γ N).trace_ne_top
  have htK := (Γ K).trace_ne_top
  have hmf : ∀ a, mass μ (f a) ≠ ∞ := fun a =>
    ne_top_of_le_ne_top (hm ▸ ENNReal.mul_ne_top htK htN)
      (Finset.single_le_sum (f := fun a => mass μ (f a)) (fun _ _ => bot_le) (Finset.mem_univ a))
  choose C hC1 hC2 hC3 hC4 using fun a => exists_comp s μ (S a) (hf a) (hmf a) (h1 a)
  choose C' hC1' hC2' hC3' hC4' using fun a => exists_comp s μ (S a)ᶜ (hf a) (hmf a) (h2 a)
  -- the trial state
  let D : (a : A ⊕ A) → Comp d q s (Sum.elim (fun a => (S a).card) (fun a => (S a)ᶜ.card) a) :=
    fun a => match a with
      | .inl a => (C a).smul 2⁻¹
      | .inr a => (C' a).smul 2⁻¹
  obtain ⟨R, hR1, hR2, hR3⟩ := GC.exists_finite_sum ħ hw Finset.univ _ D
  -- the weights
  set lN : ℝ≥0 := (Γ N).trace.toNNReal with hlN
  set lK : ℝ≥0 := (Γ K).trace.toNNReal with hlK
  have elN : (lN : ℝ≥0∞) = (Γ N).trace := ENNReal.coe_toNNReal htN
  have elK : (lK : ℝ≥0∞) = (Γ K).trace := ENNReal.coe_toNNReal htK
  have lN1 : lN ≤ 1 := by
    have := h.trace_le_one N; rw [← elN] at this; exact_mod_cast this
  have lK1 : lK ≤ 1 := by
    have := h.trace_le_one K; rw [← elK] at this; exact_mod_cast this
  set e : ℕ → ℝ≥0 := mixWeight N K lN lK with he
  have hce : ∀ n, (1 - e n) + e n = 1 := fun n =>
    tsub_add_cancel_of_le (mixWeight_le_one N K lN1 lK1 n)
  have hmass : R.tot = (Γ.smul e).tot := by
    have e1 : (Γ.smul e).tot = 2⁻¹ * (lK * (Γ N).trace + lN * (Γ K).trace) := by
      unfold GC.tot GC.smul
      simp_rw [Comp.trace_smul]
      exact tsum_mixWeight N K lN lK fun n => (Γ n).trace
    rw [hR1, e1, Fintype.sum_sum_type]
    have e2 : ∀ a, (D (Sum.inl a)).trace = 2⁻¹ * mass μ (f a) := fun a => by
      rw [← ENNReal.coe_inv_two, ← hC1 a]; exact Comp.trace_smul _ _
    have e3 : ∀ a, (D (Sum.inr a)).trace = 2⁻¹ * mass μ (f a) := fun a => by
      rw [← ENNReal.coe_inv_two, ← hC1' a]; exact Comp.trace_smul _ _
    simp_rw [e2, e3]
    rw [← Finset.mul_sum, hm, elN, elK, ← mul_add, mul_comm (Γ N).trace]
  have hdens : R.dens = (Γ.smul e).dens := by
    refine Comp.measure_ext_lintegral fun φ hφ => ?_
    have e1 : ∫⁻ x, φ x ∂(Γ.smul e).dens
        = 2⁻¹ * (lK * ∫⁻ x, φ x ∂(Γ N).dens + lN * ∫⁻ x, φ x ∂(Γ K).dens) := by
      rw [GC.lintegral_dens]
      refine Eq.trans (tsum_congr fun n => ?_)
        (tsum_mixWeight N K lN lK fun n => ∫⁻ x, φ x ∂(Γ n).dens)
      unfold GC.smul
      rw [Comp.dens_smul, lintegral_smul_measure]; rfl
    rw [e1, hR2, lintegral_finsetSum_measure, Fintype.sum_sum_type]
    have e2 : ∀ a, ∫⁻ x, φ x ∂(D (Sum.inl a)).dens = 2⁻¹ * expect μ (f a) (oneSum φ (S a)) := by
      intro a
      have : (D (Sum.inl a)).dens = (2⁻¹ : ℝ≥0) • (C a).dens := Comp.dens_smul _ _
      rw [this, lintegral_smul_measure, hC2 a φ hφ, ← ENNReal.coe_inv_two]; rfl
    have e3 : ∀ a, ∫⁻ x, φ x ∂(D (Sum.inr a)).dens = 2⁻¹ * expect μ (f a) (oneSum φ (S a)ᶜ) := by
      intro a
      have : (D (Sum.inr a)).dens = (2⁻¹ : ℝ≥0) • (C' a).dens := Comp.dens_smul _ _
      rw [this, lintegral_smul_measure, hC2' a φ hφ, ← ENNReal.coe_inv_two]; rfl
    simp_rw [e2, e3]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib, elN, elK, ← hd φ hφ]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold expect
    have hmeas : Measurable fun z : P × (ι → Pt d q) => oneSum φ (S a) z.2 * ‖f a z‖ₑ ^ 2 :=
      ((measurable_oneSum hφ _).comp measurable_snd).mul ((hf a).eNorm.pow_const 2)
    rw [← lintegral_add_left hmeas]
    refine lintegral_congr fun z => ?_
    rw [← add_mul]; congr 1
    exact Finset.sum_add_sum_compl (S a) _
  -- optimality
  have key := h.replace hw (c := fun n => 1 - e n) (e := e) hce hmass hdens
  have e1 : (Γ.smul e).energy ħ w
      = 2⁻¹ * (lK * (Γ N).energy ħ w + lN * (Γ K).energy ħ w) := by
    rw [GC.energy_eq_tsum]
    refine Eq.trans (tsum_congr fun n => Comp.energy_smul ħ w (e n) (Γ n))
      (tsum_mixWeight N K lN lK fun n => (Γ n).energy ħ w)
  have e2 : ∀ a, (D (Sum.inl a)).energy ħ w = 2⁻¹ * (C a).energy ħ w := fun a => by
    rw [← ENNReal.coe_inv_two]; exact Comp.energy_smul ħ w _ _
  have e3 : ∀ a, (D (Sum.inr a)).energy ħ w = 2⁻¹ * (C' a).energy ħ w := fun a => by
    rw [← ENNReal.coe_inv_two]; exact Comp.energy_smul ħ w _ _
  rw [Fintype.sum_sum_type] at hR3
  simp_rw [e2, e3] at hR3
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib] at hR3
  rw [e1, elN, elK] at key
  have key2 := mul_le_mul_right (key.trans hR3) 2
  rw [ENNReal.mul_inv_cancel_left (by norm_num) (by norm_num),
    ENNReal.mul_inv_cancel_left (by norm_num) (by norm_num)] at key2
  refine (mul_le_mul_right key2 2).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hk : (C a).kinetic + (C' a).kinetic ≤ kin μ (f a) := by
    refine (add_le_add (hC4 a) (hC4' a)).trans (le_of_eq ?_)
    exact Finset.sum_add_sum_compl (S a) _
  rw [← hC3 a w hw hwe, ← hC3' a w hw hwe]
  unfold Comp.energy
  calc 2 * (ENNReal.ofReal (ħ ^ 2) * (C a).kinetic + (C a).cost w
        + (ENNReal.ofReal (ħ ^ 2) * (C' a).kinetic + (C' a).cost w))
      = 2 * (ENNReal.ofReal (ħ ^ 2) * ((C a).kinetic + (C' a).kinetic))
        + (2 * (C a).cost w + 2 * (C' a).cost w) := by ring
    _ ≤ _ := by gcongr

end GCOT
