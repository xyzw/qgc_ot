import GCOT.CanOptimal

/-! # The three-copy trial, with an arbitrary normalized insertion rate -/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
set_option maxHeartbeats 1200000

namespace GCOT.CanEx
variable {d q N : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {C : Comp d q s N}

lemma grad_fin {a : X d → ℝ} (C : Comp d q s N) (ha : BL a) : ∫⁻ x, gradSq a x ∂C.dens ≠ ∞ := by
  obtain ⟨⟨L, hL⟩, _⟩ := ha
  have hh : (∫⁻ x, gradSq a x ∂C.dens) ≤ ∫⁻ _ : X d, ENNReal.ofReal ((L : ℝ) ^ 2) ∂C.dens := by
    refine lintegral_mono_ae ?_
    filter_upwards [C.dens_ac.ae_le (gradSq_ae_eq hL)] with x hx
    rw [hx, Flow.enorm_sq_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hL) 2)
  rw [lintegral_const, Comp.dens_univ] at hh
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by finiteness) C.trace_ne_top)) hh

/-- Cancellation of the common terms in the variational inequality. -/
lemma cancel {U D V E K T H P G W J m n L B R S : ℝ≥0∞}
    (hn : 1 ≤ n) (hnt : n ≠ ∞) (ht : T ≠ 0) (htt : T ≠ ∞)
    (hK : K ≠ ∞) (hH : H ≠ ∞) (hG : G ≠ ∞) (hW : W ≠ ∞)
    (hu : U + D + T*n*(L + H*W) ≤ K + T*n*(H*G) + T*n*(T*n*R))
    (hv : V + E + T*n*(H*G) ≤ n*K + P*(T*n*m) + H*(T*n*(W + J) + T*(T*S)))
    (ho : (1+n)*K ≤ U + D + (V+E) + T*n*m*B) :
    L ≤ (B + P) * m + H * J + T * (n*R + H*S) := by
  have hfin : (1+n)*K + T*n*(H*W) + T*n*(H*G) ≠ ∞ := by finiteness
  have hn0 := one_pos.trans_le hn
  refine (ENNReal.mul_le_mul_iff_right (mul_ne_zero ht hn0.ne') (ENNReal.mul_ne_top htt hnt)).mp ?_
  apply (ENNReal.add_le_add_iff_left hfin).mp
  have he := add_le_add (add_le_add hu hv) (le_refl (T*n*m*B))
  calc
    _ = (1+n)*K + (T*n*(L+H*W)+T*n*(H*G)) := by ring
    _ ≤ _ := add_le_add ho le_rfl
    _ = _ := by ring
    _ ≤ _ := he
    _ ≤ _ + (T * (T * (H * S)) * n) := by
      have h1 := mul_le_mul_right hn (T * (T * (H * S)))
      rw [mul_one] at h1
      refine (le_of_eq ?_).trans (add_le_add (le_refl
        (K + T*n*(H*G) + T*n*(T*n*R) + (n*K + P*(T*n*m) + H*(T*n*(W + J))) + T*n*m*B)) h1)
      ring
    _ = _ := by ring

variable [NeZero q]

theorem trial (hN : 1 ≤ N) (h : C.IsCanonical ħ w) (hħ : ħ ≠ 0)
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {B : ℝ≥0∞} (hrp : Repair C ħ w B)
    {a : X d → ℝ} (ha : BL a) (ha0 : ∀ x, 0 ≤ a x)
    {u : Fin N → (I N → X d) → ℝ} {r : ℝ} {k : ℝ≥0∞}
    (hu : EquivRate u) (hs : Clear s u) (hr : Far r u) (hb : ∀ j, BL (u j))
    (hn : ∀ j, Normal C a (u j)) (hg : ∀ j, Grad C k (u j)) :
    loss C ħ w a ≤ (B + ((N-1 : ℕ) : ℝ≥0∞) * supW w r) * (∫⁻ x, wt a x ∂C.dens) +
      ENNReal.ofReal (ħ ^ 2) * k := by
  have hgfin := grad_fin C ha
  have hwfin := weiz_fin (kin_fin h hħ) ha
  obtain ⟨⟨L₁,hL₁⟩,M₁,hM₁⟩ := ha
  obtain ⟨L₂,M₂,hL₂,hM₂⟩ := BL.uniform hb
  have hM₀ := (abs_nonneg _).trans (hM₂ ⟨0,hN⟩ 0)
  let H := ENNReal.ofReal (ħ ^ 2)
  let R := H * ((N * d : ℕ) * ENNReal.ofReal ((2 * N * M₁ * L₁) ^ 2) * C.trace)
  let S := err d N M₂ L₂ N
  have htop : N*R + H*S ≠ ∞ := by
    have ht := C.trace_ne_top
    unfold S R H err
    finiteness
  obtain ⟨t₀, ht₀, ht₁, ht₂⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧
      t₀ * (N * (N * M₁ ^ 2)) ≤ 1 / 2 ∧ t₀ * (N * M₂ ^ 2) ≤ 1 / 2 := by
    let A : ℝ := N * (N * M₁ ^ 2)
    let B : ℝ := N * M₂ ^ 2
    have ha : 0 ≤ A := by unfold A; positivity
    have hb : 0 ≤ B := by unfold B; positivity
    refine ⟨1 / (2*(1+A+B)), by positivity, ?_, ?_⟩
    · change 1 / _ * A ≤ _
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · change 1 / _ * B ≤ _
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  refine le_of_small htop ht₀ fun t ht htt => ?_
  have h1 : t * N * (N * M₁ ^ 2) ≤ 1 / 2 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right htt (by positivity)).trans ht₁
  have h2 : t * (N * M₂ ^ 2) ≤ 1 / 2 := (mul_le_mul_of_nonneg_right htt (by positivity)).trans ht₂
  obtain ⟨U,D,htU,htD,hdU,heU⟩ := removal hN h hħ hw hwe hL₁ hM₁ (by positivity) h1
  obtain ⟨V,E,htV,htE,hdV,heV⟩ := insert_bound h hħ hw hwe hu hs hr hL₂ hM₂ hM₀ ha0 hn hg ht.le h2
  have et : ENNReal.ofReal (t*N) = ENNReal.ofReal t * N := by
    rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_natCast]
  rw [et] at htD heU
  have key := optimal h hw hrp U V D E htU htV (htE.trans htD.symm) (by
    intro φ hφ
    have e := hdU φ hφ
    rw [et] at e
    rw [hdV φ hφ, add_comm _ (ENNReal.ofReal t * N * _), ← add_assoc, e, add_mul, one_mul])
  rw [htD] at key
  rw [htE] at heV
  exact cancel (by exact_mod_cast hN) (by finiteness) (ENNReal.ofReal_pos.mpr ht).ne'
    ENNReal.ofReal_ne_top h.finite ENNReal.ofReal_ne_top hgfin hwfin heU heV key

end GCOT.CanEx
