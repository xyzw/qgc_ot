import GCOT.AvgGrad

/-!
# The weighted diagonal estimate

The transfer inequality, averaged over the second system, bounds the interaction of one particle
with its companions (`eq:weighted_diagonal_estimate`). The estimate is proved for a variable length
`ℓ(x)` and for weights `Gᵢ` depending on the whole configuration.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-- `M(r) = sup_{|x| ≥ r} w(x)`. -/
noncomputable def supW (w : X d → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ := ⨆ x, ⨆ _ : r ≤ ‖x‖, w x

/-- `m(r) = inf_{|x| ≤ r} w(x)`. -/
noncomputable def infW (w : X d → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ := ⨅ x, ⨅ _ : ‖x‖ ≤ r, w x

lemma le_supW (w : X d → ℝ≥0∞) {r : ℝ} {x : X d} (h : r ≤ ‖x‖) : w x ≤ supW w r :=
  le_iSup₂_of_le x h le_rfl

lemma infW_le (w : X d → ℝ≥0∞) {r : ℝ} {x : X d} (h : ‖x‖ ≤ r) : infW w r ≤ w x :=
  iInf₂_le_of_le x h le_rfl

lemma supW_anti (w : X d → ℝ≥0∞) : Antitone (supW w) := fun _ _ h =>
  iSup₂_le fun _ hx => le_supW w (h.trans hx)

lemma infW_anti (w : X d → ℝ≥0∞) : Antitone (infW w) := fun _ _ h =>
  le_iInf₂ fun _ hx => infW_le w (hx.trans h)

/-- A family of weights: `Gᵢ` is symmetric in the particles which are not `i`. -/
def EquivG {N : ℕ} (G : Fin N → (Fin N → X d) → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) i x, G i (x ∘ π) = G (π i) x

/-- Summation over the sectors of the second system. -/
lemma GC.tsum_jlaw (Γ : GC d q s) {N : ℕ} {H : ∀ K, (Fin N ⊕ Fin K → X d) → ℝ≥0∞}
    (hH : ∀ K, Measurable (H K)) :
    ∑' K, ∫⁻ x, H K x ∂(Γ.jlaw N K)
      = ∫⁻ x, ∫⁻ a : Cfg d, H a.1 (joinP (x, a.2)) ∂Γ.glaw ∂(Γ N).plaw := by
  have h1 : ∀ K, Measurable fun p : (Fin N → X d) × (Fin K → X d) => H K (joinP p) := fun K =>
    (hH K).comp measurable_joinP
  simp_rw [fun K => Γ.lintegral_jlaw (hH K)]
  rw [← lintegral_tsum fun K => (h1 K).lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun x => ?_
  have h2 : Measurable fun a : Cfg d => H a.1 (joinP (x, a.2)) := measurable_of_mk fun K =>
    (h1 K).comp measurable_prodMk_left
  exact (Γ.lintegral_glaw h2).symm

/-- The bound `B(x)` in the diagonal estimate. For a constant `ℓ = r` and `L = 0` it is
`(ρ(ℝ^d) M(r) + 2κħ²/r²)/(1-κ) + bħ²/r²`. -/
noncomputable def GC.diagB (Γ : GC d q s) (ħ : ℝ) (w : X d → ℝ≥0∞) (ℓ : X d → ℝ) (κ : ℝ) (L : ℝ≥0)
    (b : ℝ≥0∞) (x : X d) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - κ)⁻¹) * (supW w (ℓ x) * Γ.dens Set.univ) + ENNReal.ofReal (ħ ^ 2) *
    (ENNReal.ofReal ((1 + (1 + 4 * L) ^ 2) * κ / ((1 - κ) * ℓ x ^ 2)) +
      b * ENNReal.ofReal (1 / ℓ x ^ 2))

namespace GC.Scale

variable {Γ : GC d q s} {ℓ : X d → ℝ} {m κ : ℝ} {L : ℝ≥0} {N : ℕ}

lemma equivar_ampl {G : Fin N → (Fin N → X d) → ℝ} (hG : EquivG G) (K : ℕ) :
    Equivar (K := K) fun i => Γ.ampl ℓ (G i) i K := by
  intro π σ i x
  have e1 : (x ∘ Equiv.Perm.sumCongr π σ) ∘ Sum.inl = (x ∘ Sum.inl) ∘ π := by ext1 k; simp
  have e2 : (x ∘ Equiv.Perm.sumCongr π σ) ∘ Sum.inr = (x ∘ Sum.inr) ∘ σ := by ext1 k; simp
  have e3 : (x ∘ Equiv.Perm.sumCongr π σ) (Sum.inl i) = x (Sum.inl (π i)) := by simp
  simp only [GC.ampl, GC.bn]
  rw [e1, e2, e3, hG, bet_comp_perm]

/-- The interaction with the second system after the transfer. -/
lemma lintegral_mutP_le (h : Γ.Scale ℓ m κ L) (w : X d → ℝ≥0∞) (x : X d) :
    ∫⁻ a : Cfg d, ENNReal.ofReal (Γ.bn ℓ x a.2 ^ 2) * mutP w x a.2 ∂Γ.glaw
      ≤ ENNReal.ofReal ((1 - κ)⁻¹) * (supW w (ℓ x) * Γ.dens Set.univ) := by
  have h1 := Γ.lintegral_glaw_sum (φ := fun _ => supW w (ℓ x)) measurable_const
  rw [lintegral_const] at h1
  rw [← h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun a => ?_
  beta_reduce
  by_cases hb : bet ℓ x a.2 = 0
  · simp [GC.bn, hb]
  · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (Finset.sum_le_sum fun k _ => ?_)
    · unfold GC.bn
      rw [mul_pow]
      calc _ ≤ 1 * Γ.gZ ℓ x ^ 2 := by
            gcongr
            exact pow_le_one₀ (bet_nonneg _ _) (bet_le_one _ _)
        _ ≤ _ := by rw [one_mul]; exact h.gZ_sq_le x
    · refine le_supW w ?_
      rw [← dist_eq_norm]
      by_contra hcon
      exact hb (bet_eq_zero h.ell_pos (not_le.1 hcon).le)

lemma ampl_eq_zero (h : Γ.Scale ℓ m κ L) (G : (Fin N → X d) → ℝ) (i : Fin N) {K : ℕ}
    {x : Fin N ⊕ Fin K → X d} {k : Fin K}
    (hx : dist (x (Sum.inl i)) (x (Sum.inr k)) < ℓ (x (Sum.inl i))) : Γ.ampl ℓ G i K x = 0 := by
  have h1 : bet ℓ (x (Sum.inl i)) (x ∘ Sum.inr) = 0 := bet_eq_zero h.ell_pos (k := k) hx.le
  unfold GC.ampl GC.bn
  rw [h1, zero_mul, mul_zero]

/-- The transfer inequality for the amplitudes `Gᵢ(X) b(xᵢ, Y)`. -/
lemma transfer_ampl (h : Γ.Scale ℓ m κ L) {ħ : ℝ} {w : X d → ℝ≥0∞} {b : ℝ≥0∞}
    (hT : Γ.TransferBound ħ w ℓ b) {G : Fin N → (Fin N → X d) → ℝ}
    (hG : ∀ i, BL (G i)) (hGe : EquivG G) (K : ℕ) :
    ∑ i, ∫⁻ x, ENNReal.ofReal (Γ.ampl ℓ (G i) i K x ^ 2) * selfP w i (x ∘ Sum.inl) ∂(Γ.jlaw N K)
      ≤ ∑ i, ∫⁻ x, ENNReal.ofReal (Γ.ampl ℓ (G i) i K x ^ 2)
          * mutP w (x (Sum.inl i)) (x ∘ Sum.inr) ∂(Γ.jlaw N K)
        + ENNReal.ofReal (ħ ^ 2) * ∑ i, ∫⁻ x, gradSqP (Γ.ampl ℓ (G i) i K) x
            + b * ENNReal.ofReal (Γ.ampl ℓ (G i) i K x ^ 2 / ℓ (x (Sum.inl i)) ^ 2)
              ∂(Γ.jlaw N K) := by
  have h1 : ∀ i, BL (Γ.ampl ℓ (G i) i K) := fun i => h.bl_ampl (hG i) i K
  have h2 := equivar_ampl (Γ := Γ) (ℓ := ℓ) hGe K
  have h3 : ∀ (i : Fin N) (x : Fin N ⊕ Fin K → X d) (k : Fin K),
      dist (x (Sum.inl i)) (x (Sum.inr k)) < ℓ (x (Sum.inl i)) → Γ.ampl ℓ (G i) i K x = 0 :=
    fun i x k hx => h.ampl_eq_zero (G i) i hx
  exact hT N K _ h1 h2 h3

section avg

variable (h : Γ.Scale ℓ m κ L) {w : X d → ℝ≥0∞} {G : (Fin N → X d) → ℝ} (i : Fin N)
include h

lemma measurable_ampl_sq (hG : BL G) (K : ℕ) :
    Measurable fun x => ENNReal.ofReal (Γ.ampl ℓ G i K x ^ 2) :=
  ((h.bl_ampl hG i K).continuous.measurable.pow_const 2).ennreal_ofReal

lemma measurable_ampl_join (x : Fin N → X d) : Measurable fun a : Cfg d =>
    ENNReal.ofReal (Γ.ampl ℓ G i a.1 (joinP (x, a.2)) ^ 2) := by
  simp_rw [ampl_joinP]
  exact (((h.measurable_bn (x i)).const_mul (G x)).pow_const 2).ennreal_ofReal

lemma norm_ampl (x : Fin N → X d) :
    ∫⁻ a : Cfg d, ENNReal.ofReal (Γ.ampl ℓ G i a.1 (joinP (x, a.2)) ^ 2) ∂Γ.glaw
      = ENNReal.ofReal (G x ^ 2) := by
  simp_rw [ampl_joinP, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h.norm_bn, mul_one]

lemma avg_self (hw : Measurable w) (hG : BL G) :
    ∑' K, ∫⁻ x, ENNReal.ofReal (Γ.ampl ℓ G i K x ^ 2) * selfP w i (x ∘ Sum.inl) ∂(Γ.jlaw N K)
      = ∫⁻ x, ENNReal.ofReal (G x ^ 2) * selfP w i x ∂(Γ N).plaw := by
  have m1 : ∀ K, Measurable fun x : Fin N ⊕ Fin K → X d =>
      ENNReal.ofReal (Γ.ampl ℓ G i K x ^ 2) * selfP w i (x ∘ Sum.inl) := fun K =>
    (h.measurable_ampl_sq i hG K).mul ((measurable_selfP hw i).comp (by fun_prop))
  rw [Γ.tsum_jlaw m1]
  refine lintegral_congr fun x => ?_
  have e : ∀ a : Cfg d, joinP (x, a.2) ∘ Sum.inl = x := fun a => rfl
  simp_rw [e]
  rw [lintegral_mul_const _ (h.measurable_ampl_join i x), h.norm_ampl]

lemma avg_mut (hw : Measurable w) (hG : BL G) :
    ∑' K, ∫⁻ x, ENNReal.ofReal (Γ.ampl ℓ G i K x ^ 2) * mutP w (x (Sum.inl i)) (x ∘ Sum.inr)
        ∂(Γ.jlaw N K)
      ≤ ∫⁻ x, ENNReal.ofReal (G x ^ 2) *
        (ENNReal.ofReal ((1 - κ)⁻¹) * (supW w (ℓ (x i)) * Γ.dens Set.univ)) ∂(Γ N).plaw := by
  have m2 : ∀ K, Measurable fun x : Fin N ⊕ Fin K → X d =>
      ENNReal.ofReal (Γ.ampl ℓ G i K x ^ 2) * mutP w (x (Sum.inl i)) (x ∘ Sum.inr) := fun K =>
    (h.measurable_ampl_sq i hG K).mul ((measurable_mutP (K := K) hw).comp
      (f := fun x : Fin N ⊕ Fin K → X d => (x (Sum.inl i), x ∘ Sum.inr)) (by fun_prop))
  rw [Γ.tsum_jlaw m2]
  refine lintegral_mono fun x => ?_
  have e : ∀ a : Cfg d, joinP (x, a.2) ∘ Sum.inr = a.2 := fun a => rfl
  simp_rw [e, joinP_inl, ampl_joinP, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact h.lintegral_mutP_le w (x i)

lemma avg_err (hG : BL G) (b : ℝ≥0∞) :
    ∑' K, ∫⁻ x, gradSqP (Γ.ampl ℓ G i K) x
        + b * ENNReal.ofReal (Γ.ampl ℓ G i K x ^ 2 / ℓ (x (Sum.inl i)) ^ 2) ∂(Γ.jlaw N K)
      ≤ ∫⁻ x, gradSqP G x + ENNReal.ofReal (G x ^ 2) *
        (ENNReal.ofReal ((1 + (1 + 4 * L) ^ 2) * κ / ((1 - κ) * ℓ (x i) ^ 2)) +
          b * ENNReal.ofReal (1 / ℓ (x i) ^ 2)) ∂(Γ N).plaw := by
  have m4 : ∀ K, Measurable fun x : Fin N ⊕ Fin K → X d =>
      b * ENNReal.ofReal (Γ.ampl ℓ G i K x ^ 2 / ℓ (x (Sum.inl i)) ^ 2) := fun K => by
    have a1 : Measurable fun x : Fin N ⊕ Fin K → X d => ℓ (x (Sum.inl i)) ^ 2 := by
      have := h.lip.continuous.measurable
      fun_prop
    exact ((((h.bl_ampl hG i K).continuous.measurable.pow_const 2).div a1).ennreal_ofReal).const_mul b
  have m3 : ∀ K, Measurable fun x : Fin N ⊕ Fin K → X d => gradSqP (Γ.ampl ℓ G i K) x
      + b * ENNReal.ofReal (Γ.ampl ℓ G i K x ^ 2 / ℓ (x (Sum.inl i)) ^ 2) := fun K =>
    (measurable_gradSqP (h.bl_ampl hG i K).continuous).add (m4 K)
  rw [Γ.tsum_jlaw m3]
  refine lintegral_mono_ae ?_
  filter_upwards [(Γ N).plaw_ac.ae_le (h.avg_grad hG i)] with x hx
  have e : ∀ a : Cfg d, b * ENNReal.ofReal (Γ.ampl ℓ G i a.1 (joinP (x, a.2)) ^ 2
      / ℓ (joinP (x, a.2) (Sum.inl i)) ^ 2) = b * ENNReal.ofReal (1 / ℓ (x i) ^ 2) *
        ENNReal.ofReal (Γ.ampl ℓ G i a.1 (joinP (x, a.2)) ^ 2) := by
    intro a
    rw [joinP_inl, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  simp_rw [e]
  rw [lintegral_add_right _ ((h.measurable_ampl_join i x).const_mul _),
    lintegral_const_mul _ (h.measurable_ampl_join i x), h.norm_ampl]
  calc _ ≤ _ := add_le_add_left hx _
    _ = _ := by ring

end avg

/-- **The weighted diagonal estimate** (`eq:weighted_diagonal_estimate`), for a variable length. -/
theorem weighted_diagonal (h : Γ.Scale ℓ m κ L) {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    {b : ℝ≥0∞} (hT : Γ.TransferBound ħ w ℓ b) {G : Fin N → (Fin N → X d) → ℝ}
    (hG : ∀ i, BL (G i)) (hGe : EquivG G) :
    ∑ i, ∫⁻ x, ENNReal.ofReal (G i x ^ 2) * selfP w i x ∂(Γ N).plaw
      ≤ ∑ i, ∫⁻ x, ENNReal.ofReal (G i x ^ 2) * Γ.diagB ħ w ℓ κ L b (x i)
          + ENNReal.ofReal (ħ ^ 2) * gradSqP (G i) x ∂(Γ N).plaw := by
  have hsum := tsum_le_tsum fun K => h.transfer_ampl hT hG hGe K
  have hfin : ∀ g : ℕ → Fin N → ℝ≥0∞, ∑' K, ∑ i, g K i = ∑ i, ∑' K, g K i := fun g =>
    Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
  rw [tsum_add, ENNReal.tsum_mul_left, hfin, hfin, hfin] at hsum
  rw [Finset.sum_congr rfl fun i _ => h.avg_self i hw (hG i)] at hsum
  have mW : Measurable fun x : X d => supW w (ℓ x) :=
    (supW_anti w).measurable.comp h.lip.continuous.measurable
  have m5 : ∀ i : Fin N, Measurable fun x : Fin N → X d => ENNReal.ofReal (G i x ^ 2) *
        (ENNReal.ofReal ((1 - κ)⁻¹) * (supW w (ℓ (x i)) * Γ.dens Set.univ)) := fun i => by
    have a1 : Measurable fun x : Fin N → X d => supW w (ℓ (x i)) := mW.comp (measurable_pi_apply i)
    have a2 : Measurable (G i) := (hG i).continuous.measurable
    fun_prop
  refine hsum.trans ((add_le_add (Finset.sum_le_sum fun i _ => h.avg_mut i hw (hG i))
    (mul_le_mul_right (Finset.sum_le_sum fun i _ => h.avg_err i (hG i) b) _)).trans (le_of_eq ?_))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (m5 i)]
  refine lintegral_congr fun x => ?_
  unfold GC.diagB
  ring

end GC.Scale

end GCOT
