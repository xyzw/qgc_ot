import GCOT.PaperLocalization
import GCOT.CanSuppress
import GCOT.ExcUpper

/-!
# The diagonal constants in three dimensions

Keep the dimension-independent estimates in terms of the ball Rayleigh
quotient. For the spinless paper statements below we use the explicit trial
wave, which suffices for the upper bounds without identifying the infimum.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GCOT
noncomputable section

def Stat.bThree : Stat → ℝ≥0∞
  | .boson => 0
  | .fermion => 4 * ENNReal.ofReal (Real.pi^2)

lemma Stat.bC_le_bThree (s : Stat) : s.bC 3 ≤ s.bThree := by
  cases s
  · exact le_rfl
  · exact bC_three_le

variable {s : Stat} {ħ r R κ p : ℝ} {w : X 3 → ℝ≥0∞} {N : ℕ} {Γ : GC 3 1 s}

/-- The constant C_{ρ,r} of `eq:def_diag_constant`. -/
def GC.Cdiag (Γ : GC 3 1 s) (ħ : ℝ) (w : X 3 → ℝ≥0∞) (r κ : ℝ) : ℝ≥0∞ :=
  Γ.Bdiag ħ w r κ s.bThree

lemma GC.Bdiag_le_Cdiag : Γ.Bdiag ħ w r κ (s.bC 3) ≤ Γ.Cdiag ħ w r κ := by
  unfold Cdiag Bdiag
  gcongr
  exact s.bC_le_bThree

lemma GC.Cdiag_ne_top (h : Γ.IsMinimizer ħ w) (hM : supW w r ≠ ∞) (hκ : κ < 1) :
    Γ.Cdiag ħ w r κ ≠ ∞ :=
  GC.Bdiag_ne_top h.dens_fin hM hκ (by cases s <;> simp [Stat.bThree]; finiteness)

/-- The constant C_can in `eq:canonical_constant`. -/
def Ccan (N : ℕ) (s : Stat) (ħ : ℝ) (w : X 3 → ℝ≥0∞) (r R p : ℝ) : ℝ≥0∞ :=
  2 * ((N-1 : ℕ) : ℝ≥0∞) * supW w r + 2 * s.bThree * ENNReal.ofReal (ħ^2/r^2) +
    ENNReal.ofReal (ħ^2) * ENNReal.ofReal (4*p / ((1-2*p)*(R-r)^2))

lemma canB_le_Ccan : canB N s ħ w r R p ≤ Ccan N s ħ w r R p := by
  unfold canB Ccan
  gcongr
  exact s.bC_le_bThree

lemma GC.DiagBound.enlarge {d q : ℕ} {A : GC d q s} {W : X d → ℝ≥0∞}
    {b b' : ℝ≥0∞} (h : A.DiagBound ħ W b) (hb : b ≤ b') : A.DiagBound ħ W b' := by
  intro n G hG he
  refine (h n G hG he).trans (Finset.sum_le_sum fun i _ => lintegral_mono fun x => ?_)
  gcongr

theorem diagBound_three (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (h : Γ.IsMinimizer ħ w) (hr : 0 < r) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) :
    Γ.DiagBound ħ w (Γ.Cdiag ħ w r κ) :=
  (diagBound hw hwe h hr hκ0 hκ hρ).enlarge GC.Bdiag_le_Cdiag

/-- **The weighted diagonal estimate** (`eq:weighted_diagonal_estimate`) for every bounded Lipschitz
function `G`, with an arbitrary marked particle `i`. -/
theorem weighted_diagonal_three (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (h : Γ.IsMinimizer ħ w) (hr : 0 < r) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ)
    (i : Fin N) {G : (Fin N → X 3) → ℝ} (hG : BL G) :
    ∫⁻ x, ENNReal.ofReal (G x ^ 2) * selfP w i x ∂(Γ N).plaw ≤
      ∫⁻ x, ENNReal.ofReal (G x ^ 2) * Γ.Cdiag ħ w r κ +
        ENNReal.ofReal (ħ ^ 2) * gradSqP G x ∂(Γ N).plaw :=
  (diagBound_three hw hwe h hr hκ0 hκ hρ).marked hw i hG

theorem diagonal_estimate_three (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (h : Γ.IsMinimizer ħ w) (hr : 0 < r) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ)
    (hN : N ∈ Γ.supp) (hN1 : 1 ≤ N) :
    (N : ℝ≥0∞)⁻¹ * ∫⁻ z, w (z.1 - z.2) ∂(Γ.npair N) ≤ Γ.Cdiag ħ w r κ :=
  (diagBound_three hw hwe h hr hκ0 hκ hρ).diagonal hw hN hN1

theorem canonical_diagBound_three (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {C : Comp 3 1 s N} (h : C.IsCanonical ħ w) (hs : CanScale C r R p) :
    (GC.single N C).DiagBound ħ w (Ccan N s ħ w r R p) :=
  (canonical_diagBound hw hwe h hs).enlarge canB_le_Ccan

/-- **The canonical weighted estimate** (`eq:canonical_diagonal`) for every bounded Lipschitz
function `G`, with an arbitrary marked particle `i`. -/
theorem canonical_diagonal_three (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {C : Comp 3 1 s N} (h : C.IsCanonical ħ w) (hs : CanScale C r R p)
    (i : Fin N) {G : (Fin N → X 3) → ℝ} (hG : BL G) :
    ∫⁻ x, ENNReal.ofReal (G x ^ 2) * selfP w i x ∂C.plaw ≤
      ∫⁻ x, ENNReal.ofReal (G x ^ 2) * Ccan N s ħ w r R p +
        ENNReal.ofReal (ħ ^ 2) * gradSqP G x ∂C.plaw := by
  simpa only [GC.single_same] using (canonical_diagBound_three hw hwe h hs).marked hw i hG

theorem canonical_pair_three (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {C : Comp 3 1 s N} (h : C.IsCanonical ħ w) (hs : CanScale C r R p) (hN : 1 ≤ N) :
    (N : ℝ≥0∞)⁻¹ * ∫⁻ z, w (z.1 - z.2) ∂C.pair ≤ Ccan N s ħ w r R p :=
  (canonical_pair hw hwe h hs hN).trans canB_le_Ccan

theorem canonical_exponential_three (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {C : Comp 3 1 s N} (h : C.IsCanonical ħ w) (hs : CanScale C r R p)
    {a t δ : ℝ} (hħ : 0 < ħ) (hM : supW w r ≠ ∞) (ha : 0 < a) (hat : a < t) (hδ : 0 < δ)
    (hm : Ccan N s ħ w r R p + ENNReal.ofReal δ ≤ infW w t) :
    C.plaw (closeSet 3 N a) ≤ N * Ccan N s ħ w r R p / ENNReal.ofReal δ *
      ENNReal.ofReal (Real.exp (-((t-a)*√δ / ħ))) := by
  refine (canonical_exponential hw hwe h hs hħ hM ha hat hδ
    ((add_le_add canB_le_Ccan le_rfl).trans hm)).trans ?_
  gcongr
  exact canB_le_Ccan


/-- Close-pair suppression under the barrier in the spinless statement. -/
theorem exponential_diagonal_three (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (h : Γ.IsMinimizer ħ w) (hħ : 0 < ħ) (hr : 0 < r) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ)
    (hM : supW w r ≠ ∞) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hm : Γ.Cdiag ħ w r κ + ENNReal.ofReal δ ≤ infW w (2*a)) :
    Γ.glaw {c | c.2 ∈ closeSet 3 c.1 a} ≤ Γ.dens univ * Γ.Cdiag ħ w r κ / ENNReal.ofReal δ *
      ENNReal.ofReal (Real.exp (-(a*√δ/ħ))) :=
  (diagBound_three hw hwe h hr hκ0 hκ hρ).suppression_total hħ
    (GC.Cdiag_ne_top h hM hκ) ha hδ hm

theorem exc_diagonal_sector_three (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (h : Γ.IsMinimizer ħ w) (hr : 0 < r)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) {χ : X 3 → ℝ} (hχ : BL χ)
    {N : ℕ} (hN : N ∈ Γ.supp) :
    ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.thetaN N x)
        + ∫⁻ p, ENNReal.ofReal (χ p.1 ^ 2) * w (p.1 - p.2) ∂(Γ.npair N)
      ≤ ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.Cdiag ħ w r κ + ENNReal.ofReal (ħ ^ 2) * ‖fderiv ℝ χ x‖ₑ ^ 2
          ∂(Γ.ndens N) := by
  refine (exc_diagonal_sector hħ hw hwe h hr hκ0 hκ hρ hχ hN).trans (lintegral_mono fun x => ?_)
  gcongr
  exact GC.Bdiag_le_Cdiag

theorem exc_diagonal_three (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (h : Γ.IsMinimizer ħ w) (hr : 0 < r)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hρ : ∀ x, Γ.dens (Metric.ball x (2 * r)) ≤ ENNReal.ofReal κ) {χ : X 3 → ℝ} (hχ : BL χ) :
    ENNReal.ofReal (ħ ^ 2) * (∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.theta x)
        + ∫⁻ p, ENNReal.ofReal (χ p.1 ^ 2) * w (p.1 - p.2) ∂Γ.pairS
      ≤ ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * Γ.Cdiag ħ w r κ + ENNReal.ofReal (ħ ^ 2) * ‖fderiv ℝ χ x‖ₑ ^ 2 ∂Γ.dens := by
  refine (exc_diagonal hħ hw hwe h hr hκ0 hκ hρ hχ).trans (lintegral_mono fun x => ?_)
  gcongr
  exact GC.Bdiag_le_Cdiag

end
end GCOT
