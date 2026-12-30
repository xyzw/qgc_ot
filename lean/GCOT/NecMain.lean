import GCOT.NecLower
import GCOT.Face
import GCOT.Bumps

/-!
# Minimizers with the support `{1,N}`
-/

open MeasureTheory Filter Topology Set Laplacian
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d q n : ℕ} {s : Stat}

/-! ### Kinetic energy of smooth functions -/

/-- Integration by parts. -/
lemma weiz_c2 {b : X d → ℝ} (hb : ContDiff ℝ 2 b) (hbc : HasCompactSupport b) :
    Integrable (fun x => b x * Δ b x) ∧ weiz b ≠ ∞ ∧ (weiz b).toReal = -∫ x, b x * Δ b x := by
  have hc : Continuous fun x => b x * Δ b x := hb.continuous.mul (continuous_laplacian hb)
  have hcs : HasCompactSupport fun x => b x * Δ b x := hbc.mul_right
  have hi : Integrable (fun x => b x * Δ b x) := hc.integrable_of_hasCompactSupport hcs
  have hbl : BL fun _ : X d => (1 : ℝ) := ⟨⟨0, LipschitzWith.const _⟩, 1, fun _ => by simp⟩
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hbc (hb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) one_ne_zero
  have h1 := weiz_ibp (d := d) hb hbc hbl (F := b) (reg_of_lip hL hbc) (by simp)
  have h2 : ∫⁻ x, gradSq (fun _ : X d => (1 : ℝ)) x * ENNReal.ofReal (b x ^ 2) = 0 := by
    rw [lintegral_eq_zero_iff' (by unfold gradSq; simp [lineDeriv])]
    refine ae_of_all _ fun x => ?_
    simp [gradSq, lineDeriv]
  rw [h2, zero_add] at h1
  simp only [one_pow, one_mul] at h1
  have h3 : ∫⁻ x, ENNReal.ofReal (b x * Δ b x) ≠ ∞ := hi.lintegral_lt_top.ne
  have h4 : ∫⁻ x, ENNReal.ofReal (-(b x * Δ b x)) ≠ ∞ := hi.neg.lintegral_lt_top.ne
  have h5 : weiz b ≠ ∞ := ne_top_of_le_ne_top h4 (h1 ▸ le_self_add)
  refine ⟨hi, h5, ?_⟩
  have h6 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add h5 h3] at h6
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  linarith

/-- Integrals against the squares. -/
lemma integral_sqDens {g f : X d → ℝ} (hg : Measurable g) {ν : Measure (X d)}
    (hν : ∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂ν = ∫⁻ x, φ x * ‖g x‖ₑ ^ 2) :
    (Integrable f ν ↔ Integrable fun x => f x * g x ^ 2) ∧ ∫ x, f x ∂ν = ∫ x, f x * g x ^ 2 := by
  have hm : Measurable fun x => ‖g x‖₊ ^ 2 := hg.nnNorm.pow_const 2
  have e : ν = volume.withDensity fun x => ((‖g x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    refine Comp.measure_ext_lintegral fun φ hφ => ?_
    rw [hν φ hφ, lintegral_withDensity_eq_lintegral_mul _ hm.coe_nnreal_ennreal hφ]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]; push_cast; rw [mul_comm]; rfl
  have e2 : ∀ x, (‖g x‖₊ ^ 2 : ℝ≥0) • f x = f x * g x ^ 2 := fun x => by
    rw [NNReal.smul_def, smul_eq_mul, mul_comm]; push_cast; simp
  constructor
  · rw [e, integrable_withDensity_iff_integrable_smul hm]; simp_rw [e2]
  · rw [e, integral_withDensity_eq_integral_smul hm]; simp_rw [e2]

/-! ### The energy of the bump -/

/-- The bump is a one-particle ground state. -/
lemma NecBump.exists_comp {ħ m μ₀ δ : ℝ} {B b₀ : X d → ℝ} (E : NecBump d b₀ δ) (σ₀ : Fin q) :
    ∃ C : Comp d q s 1, C.trace = 1 ∧ C.dens {x | b₀ x ≠ 0}ᶜ = 0 ∧ C.FinE (potV ħ B m b₀ μ₀) ∧ C.eV ħ (potV ħ B m b₀ μ₀) = -μ₀ := by
  have hm := E.hb.continuous.measurable
  have hr2 : ∫⁻ x, ‖b₀ x‖ₑ ^ 2 ≠ ∞ := by rw [E.norm]; exact ENNReal.one_ne_top
  obtain ⟨h1, h2, h3⟩ := weiz_c2 E.hb E.hbc
  set C : Comp d q s 1 := oneComp s hm hr2 σ₀ with hC
  have hd : ∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂C.dens = ∫⁻ x, φ x * ‖b₀ x‖ₑ ^ 2 := fun φ hφ => oneComp_dens hm hr2 σ₀ hφ
  have hk : C.kinetic = weiz b₀ := oneComp_kinetic hm hr2 σ₀
  have hs : Integrable fun x => b₀ x ^ 2 := by
    refine (E.hb.continuous.pow 2).integrable_of_hasCompactSupport ?_
    simp_rw [sq]; exact E.hbc.mul_right
  have hs1 : ∫ x, b₀ x ^ 2 = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) hs.aestronglyMeasurable]
    simp_rw [← Flow.enorm_real_sq]; rw [E.norm]; simp
  have hpt : ∀ x, potV ħ B m b₀ μ₀ x * b₀ x ^ 2 = ħ ^ 2 * (b₀ x * Δ b₀ x) - μ₀ * b₀ x ^ 2 := fun x => by
    unfold potV
    split_ifs with h
    · rw [h]; ring
    · field_simp
  obtain ⟨i1, i2⟩ := integral_sqDens (f := potV ħ B m b₀ μ₀) hm hd
  refine ⟨C, by rw [← E.norm]; exact oneComp_trace hm hr2 σ₀, ?_, ⟨by rw [hk]; exact h2, by rw [C.cost_zero_one]; exact ENNReal.zero_ne_top, ?_⟩, ?_⟩
  · have hA : MeasurableSet {x | b₀ x ≠ 0}ᶜ := ((isOpen_ne_fun E.hb.continuous continuous_const).measurableSet).compl
    rw [← lintegral_indicator_one hA, hd _ (measurable_one.indicator hA), lintegral_eq_zero_iff' (by
      have : Measurable ({x | b₀ x ≠ 0}ᶜ.indicator (1 : X d → ℝ≥0∞)) := measurable_one.indicator hA
      exact (this.mul (hm.eNorm.pow_const 2)).aemeasurable)]
    refine ae_of_all _ fun x => ?_
    by_cases hx : b₀ x = 0
    · simp [hx]
    · simp [hx]
  · rw [i1]; simp_rw [hpt]
    exact (h1.const_mul _).sub (hs.const_mul _)
  · unfold Comp.eV
    rw [hk, h3, i2, C.cost_zero_one]
    simp_rw [hpt]
    rw [integral_sub (h1.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul, hs1]
    simp only [ENNReal.toReal_zero]
    ring

/-! ### Sums over the numbers of particles -/

lemma GC.hasSum_eV {ħ : ℝ} {v : X d → ℝ} (Γ : GC d q s) (hk : Γ.kinetic ≠ ∞) (hc : Γ.cost coul ≠ ∞) (hv : Integrable v Γ.dens) :
    (∀ n, (Γ n).FinE v) ∧ HasSum (fun n => (Γ n).eV ħ v) (ħ ^ 2 * Γ.kinetic.toReal + ∫ x, v x ∂Γ.dens + (Γ.cost coul).toReal) := by
  have hkn : ∀ n, (Γ n).kinetic ≠ ∞ := fun n => ne_top_of_le_ne_top hk (le_tsum (fun n => (Γ n).kinetic) n)
  have hcn : ∀ n, (Γ n).cost coul ≠ ∞ := fun n => ne_top_of_le_ne_top hc (le_tsum (fun n => (Γ n).cost coul) n)
  have hvn : ∀ n, Integrable v (Γ n).dens := fun n => hv.mono_measure (Measure.le_sum (fun n => (Γ n).dens) n)
  refine ⟨fun n => ⟨hkn n, hcn n, hvn n⟩, ?_⟩
  have h1 : HasSum (fun n => (Γ n).kinetic.toReal) Γ.kinetic.toReal := by
    unfold GC.kinetic; rw [ENNReal.tsum_toReal_eq hkn]
    exact (ENNReal.summable_toReal hk).hasSum
  have h2 : HasSum (fun n => ((Γ n).cost coul).toReal) (Γ.cost coul).toReal := by
    unfold GC.cost; rw [ENNReal.tsum_toReal_eq hcn]
    exact (ENNReal.summable_toReal hc).hasSum
  have h3 : HasSum (fun n => ∫ x, v x ∂(Γ n).dens) (∫ x, v x ∂Γ.dens) := hasSum_integral_measure hv
  exact ((h1.mul_left _).add h3).add h2

/-- The probabilities of the numbers of particles. -/
lemma num_lemma {p : ℕ → ℝ} {t : ℝ} {N : ℕ} (hp : ∀ n, 0 ≤ p n) (h1 : HasSum p 1) (h2 : HasSum (fun n : ℕ => (n : ℝ) * p n) (t + (1 - t) * N))
    (_h0 : p 0 = 0) (hp1 : p 1 = t) (ht : t < 1) (hN : 1 < N) :
    (∃ n, N ≤ n ∧ p n ≠ 0) ∧ (Summable (fun n : ℕ => p n * ((n : ℝ) - (t + (1 - t) * N)) ^ 2) →
      t * (1 - t) * ((N : ℝ) - 1) ^ 2 ≤ ∑' n : ℕ, p n * ((n : ℝ) - (t + (1 - t) * N)) ^ 2) := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  constructor
  · by_contra hcon
    push Not at hcon
    have h3 : HasSum (fun n : ℕ => ((N : ℝ) - n) * p n) (N * 1 - (t + (1 - t) * N)) := by
      refine ((h1.mul_left (N : ℝ)).sub h2).congr_fun fun n => by ring
    have h4 := h3.update 1 0
    have h5 : HasSum (Function.update (fun n : ℕ => ((N : ℝ) - n) * p n) 1 0) 0 := by
      convert h4 using 1
      rw [hp1]; push_cast; ring
    have h6 : ∀ n, 0 ≤ Function.update (fun n : ℕ => ((N : ℝ) - n) * p n) 1 0 n := fun n => by
      by_cases hn : n = 1
      · subst hn; simp
      · rw [Function.update_of_ne hn]
        by_cases hnN : N ≤ n
        · rw [hcon n hnN, mul_zero]
        · have : (n : ℝ) ≤ N := by exact_mod_cast (not_le.1 hnN).le
          exact mul_nonneg (by linarith) (hp n)
    have h7 := (hasSum_zero_iff_of_nonneg h6).1 h5
    have h8 : ∀ n, n ≠ 1 → p n = 0 := fun n hn => by
      by_cases hnN : N ≤ n
      · exact hcon n hnN
      · have h9 := congrFun h7 n
        rw [Function.update_of_ne hn] at h9
        have : (n : ℝ) < N := by exact_mod_cast not_le.1 hnN
        simp only [Pi.zero_apply, mul_eq_zero] at h9
        rcases h9 with h9 | h9
        · linarith
        · exact h9
    have h9 := h1.unique (hasSum_single 1 h8)
    linarith
  · intro hs
    set c : ℝ := t * (N - 1) with hc
    set l : ℝ := t + (1 - t) * N with hl
    have e1 : (N : ℝ) - l = c := by rw [hl, hc]; ring
    have h3 : HasSum (fun n : ℕ => p n * (c ^ 2 + 2 * c * (n - N))) (c ^ 2 * 1 + 2 * c * (l - N * 1)) := by
      refine ((h1.mul_left (c ^ 2)).add ((h2.sub (h1.mul_left (N : ℝ))).mul_left (2 * c))).congr_fun fun n => by ring
    have h4 := h3.update 1 (t * (1 - l) ^ 2)
    have h5 := hasSum_le (g := fun n : ℕ => p n * ((n : ℝ) - l) ^ 2) (fun n => ?_) h4 hs.hasSum
    · refine le_trans (le_of_eq ?_) h5
      rw [hp1]; push_cast
      have e2 : l = N - c := by linarith
      rw [e2, hc]; ring
    · by_cases hn : n = 1
      · subst hn; rw [Function.update_self, hp1]; push_cast; exact le_rfl
      · rw [Function.update_of_ne hn]
        refine mul_le_mul_of_nonneg_left ?_ (hp n)
        have e2 : (n : ℝ) - l = c + (n - N) := by linarith
        rw [e2]; nlinarith [sq_nonneg ((n : ℝ) - N)]

end GCOT
