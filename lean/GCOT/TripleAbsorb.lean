import GCOT.TripleIntegrated
import GCOT.TripleRows

/-!
# Absorption for the three-particle test

Eliminating the overlap norm and variance first gives a bound on the
three-body mass H in terms of T and √(T H). Completing a square then gives
the desired linear bound without dividing by H.
-/

open scoped NNReal

noncomputable section
namespace GCOT.Triple

variable {M : ℝ} {N : ℕ}

private def denominator (M γ c b K : ℝ) : ℝ :=
  (2 * M * K)^2 + 2*c * ((24*M^2*b + 2*c) * (2*M/γ))

private lemma denominator_pos {γ c b : ℝ} (K : ℝ) (hm : 0 < M) (hγ : 0 < γ)
    (hc : 0 < c) (hb : 0 ≤ b) : 0 < denominator M γ c b K := by
  unfold denominator
  positivity

private lemma complete_square {T H A B c : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ H)
    (hc : 0 < c) (h : c*H ≤ A*√T*√H + B*T) :
    c^2*H ≤ (A^2 + 2*c*B)*T := by
  have hw := sq_nonneg (c * √H - A * √T)
  rw [sub_sq, mul_pow, Real.sq_sqrt hh, mul_pow, Real.sq_sqrt ht] at hw
  linear_combination 2*c*h + hw

private lemma absorb {γ c b K P T H S V E : ℝ} (hm : 0 < M) (hγ : 0 < γ)
    (hc : 0 < c) (hb : 0 ≤ b)
    (ht : 0 ≤ T) (hh : 0 ≤ H) (hP : P * M / (N + 1 : ℝ)^5 ≤ H)
    (hE : E = 2 * M * T / γ) (hH : H ≤ 2 * M * S + 2 * E)
    (hV : V ≤ 12 * M * E) (hS : c * S ≤ K * √T * √H + b * V) :
    c^2 * (M / (N + 1 : ℝ)^5) / denominator M γ c b K * P ≤ T := by
  have he : E = (2*M/γ)*T := hE.trans (by ring)
  rw [he] at hH hV
  have h : c*H ≤ (2*M*K)*√T*√H + ((24*M^2*b + 2*c) * (2*M/γ))*T := by
    linear_combination c*hH + (2*M)*hS + (2*M*b)*hV
  rw [div_mul_eq_mul_div, div_le_iff₀ (denominator_pos K hm hγ hc hb), mul_comm T]
  calc
    _ = c^2 * (P * M / (N + 1 : ℝ)^5) := by ring
    _ ≤ c^2 * H := mul_le_mul_of_nonneg_left hP (sq_nonneg c)
    _ ≤ _ := complete_square ht hh hc h

/-- Uniform coefficient for the linear lower bound, depending on the test
data, Planck's constant and the Lipschitz bound of the three-body test. -/
def coef (t : Linear.Tests M N) (ħ : ℝ) (L : ℝ≥0) : ℝ :=
  let c := gain M (2*t.c*t.D)
  let b := loss M (2*t.c*t.D) (√(kernelBoundSq t))
  let K := ħ^2 * (2 * ((2 : ℝ)*N) * 3 * (L : ℝ))
  c^2 * (M / (N + 1 : ℝ)^5) / denominator M t.γ c b K

private lemma positive_gain (t : Linear.Tests M N) : 0 < gain M (2*t.c*t.D) :=
  gain_pos t.mass_pos (mul_ne_zero (mul_ne_zero two_ne_zero t.hc.ne') t.hD)

lemma coef_pos (t : Linear.Tests M N) (ħ : ℝ) (L : ℝ≥0) : 0 < coef t ħ L := by
  have hm := t.mass_pos
  have hc := positive_gain t
  exact div_pos (by positivity) (denominator_pos _ hm t.hγ hc (loss_nn _ _ _))

theorem coef_absorb (t : Linear.Tests M N) (ħ : ℝ) (L : ℝ≥0) {P T H S V E : ℝ}
    (ht : 0 ≤ T) (hh : 0 ≤ H) (hP : P * M / (N + 1 : ℝ)^5 ≤ H)
    (hE : E = 2 * M * T / t.γ) (hH : H ≤ 2 * M * S + 2 * E)
    (hV : V ≤ 12 * M * E)
    (hS : gain M (2*t.c*t.D) * S ≤ ħ^2 * (2 * ((2:ℝ)*N) * 3 * (L:ℝ) * √T * √H) +
      loss M (2*t.c*t.D) (√(kernelBoundSq t)) * V) :
    coef t ħ L * P ≤ T := by
  refine absorb (K := ħ^2 * (2 * ((2:ℝ)*N) * 3 * (L:ℝ)))
    t.mass_pos t.hγ (positive_gain t) (loss_nn M (2*t.c*t.D) (√(kernelBoundSq t)))
    ht hh hP hE hH hV ?_
  exact hS.trans_eq (by ring)

end GCOT.Triple
end
