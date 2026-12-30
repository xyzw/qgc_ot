import GCOT.PaperVariance
import GCOT.FisherId
import GCOT.IBP
import GCOT.ExcKin

/-!
# Hardy's inequality and the three-dimensional variance estimate

Integrating the square of `2 ∇u + u (x-y) / (δ + |x-y|²)` gives an estimate
uniform in the regularization parameter. Fatou's lemma then removes it.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT
namespace HardyThree

private lemma ibp {τ : Flow (X 3) volume} {u v : X 3 → ℝ} (hu : τ.Reg u) (hv : τ.Reg v) :
    (∫ z, v z * τ.deriv u z) = - ∫ z, τ.deriv v z * u z := by
  obtain ⟨hu', hd⟩ := deriv_ofReal hu
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, ← integral_complex_ofReal, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  rw [← hu'.ibp hv]
  refine integral_congr_ae ?_
  filter_upwards [hd] with z hz
  rw [hz]

noncomputable def G (δ : ℝ) (y : X 3) (i : Fin 3) (x : X 3) : ℝ :=
  (x - y) i / (δ + ‖x - y‖ ^ 2)

private lemma coord_bound (x : X 3) (i : Fin 3) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := abs_real_inner_le_norm x (coord i)
  rw [inner_coord, norm_coord, mul_one] at h
  exact sq_le_sq.2 (by simpa using h)

private lemma reg_G {δ : ℝ} (hδ : 0 < δ) (y : X 3) (i : Fin 3) {u : X 3 → ℝ}
    (hu : (transFlow (coord i)).Reg u) :
    (transFlow (coord i)).Reg (fun x => G δ y i x * u x) := by
  refine hu.smul_bl (G := G δ y i) (L := ⟨1 / δ, by positivity⟩) (M := 1 + 1 / δ)
    (by unfold G; fun_prop) ?_ ?_
  · intro x
    rw [G, abs_div, abs_of_pos (show 0 < δ + ‖x - y‖ ^ 2 by positivity), div_le_iff₀ (by positivity)]
    have hh := coord_bound (x - y) i
    field_simp
    have hb : |(x - y) i| ≤ ‖x - y‖ ^ 2 + 1 := by
      have hx := sq_nonneg (|(x - y) i| - 1)
      rw [sub_sq, sq_abs] at hx
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hb hδ.le, sq_nonneg ‖x - y‖]
  intro t x
  let R := δ + ‖x - y‖ ^ 2
  let S := δ + ‖x - y + t • coord i‖ ^ 2
  have hr : 0 < R := by unfold R; positivity
  have hs : 0 < S := by unfold S; positivity
  have hr' : δ ≤ R := le_add_of_nonneg_right (sq_nonneg _)
  have hs' : δ ≤ S := le_add_of_nonneg_right (sq_nonneg _)
  have he : S = R + t ^ 2 + 2 * t * (x - y) i := by
    unfold S R
    rw [norm_sq_add_coord]
    ring
  have he' : G δ y i ((transFlow (coord i)).act t x) - G δ y i x =
      t * (R - 2 * ((x - y) i) ^ 2 - t * (x - y) i) / (R * S) := by
    change (x + t • coord i - y) i / (δ + ‖x + t • coord i - y‖ ^ 2) - (x - y) i / R = _
    rw [show x + t • coord i - y = x - y + t • coord i by abel]
    have hcoord : (x - y + t • coord i) i = (x - y) i + t := by simp [coord]
    rw [hcoord]
    change ((x - y) i + t) / S - (x - y) i / R = _
    field_simp
    rw [he]
    ring
  have hmid : |R - 2 * ((x - y) i) ^ 2 - t * (x - y) i| ≤ (R + S) / 2 := by
    have hi : (x - y) i ^ 2 ≤ R := (coord_bound _ _).trans (le_add_of_nonneg_left hδ.le)
    rw [he, abs_le]
    constructor <;> nlinarith [sq_nonneg (2 * (x - y) i + t)]
  rw [he', abs_div, abs_mul, abs_of_pos (mul_pos hr hs)]
  change _ ≤ 1 / δ * |t|
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmid (abs_nonneg t))
    (mul_pos hr hs).le) ?_
  rw [mul_comm (1 / δ), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [div_le_div_iff₀ (mul_pos hr hs) hδ]
  nlinarith [mul_le_mul_of_nonneg_left hs' hr.le, mul_le_mul_of_nonneg_left hr' hs.le]

private lemma deriv_G {δ : ℝ} (hδ : 0 < δ) (y : X 3) (i : Fin 3) (x : X 3) :
    HasDerivAt (fun t => G δ y i ((transFlow (coord i)).act t x))
      (1 / (δ + ‖x - y‖ ^ 2) - 2 * (G δ y i x) ^ 2) 0 := by
  have e : (fun t => G δ y i ((transFlow (coord i)).act t x)) =
      fun t => ((x - y) i + t) / (δ + (‖x - y‖ ^ 2 + t ^ 2 + 2 * t * (x - y) i)) := by
    ext t
    unfold G
    change (x + t • coord i - y) i / (δ + ‖x + t • coord i - y‖ ^ 2) = _
    rw [show x + t • coord i - y = x - y + t • coord i by abel, norm_sq_add_coord]
    simp [coord]
  rw [e]
  have ht := hasDerivAt_id' (0 : ℝ)
  have h1 := ht.const_add ((x - y) i)
  have h2 := (((ht.pow 2).const_add (‖x - y‖ ^ 2)).add
    ((ht.const_mul 2).mul_const ((x - y) i))).const_add δ
  convert h1.div h2 (by simp; positivity) using 1
  simp [G]
  field_simp

private noncomputable def J (τ : Flow (X 3) volume) (u v : X 3 → ℝ) (x : X 3) : ℝ :=
  4 * τ.deriv u x ^ 2 + 2 * (v x * τ.deriv u x + τ.deriv v x * u x)

private lemma integral_J {τ : Flow (X 3) volume} {u v : X 3 → ℝ} (hu : τ.Reg u) (hv : τ.Reg v) :
    Integrable (J τ u v) ∧ (∫ x, J τ u v x) = 4 * ∫ x, τ.deriv u x ^ 2 := by
  have h1 := Flow.memLp_two hu.meas hu.sq
  have h2 := Flow.memLp_two hv.meas hv.sq
  have h3 : MemLp (τ.deriv u) 2 volume :=
    Flow.memLp_two (Flow.measurable_deriv _) (by rw [hu.lintegral_deriv]; exact hu.en)
  have h4 : MemLp (τ.deriv v) 2 volume :=
    Flow.memLp_two (Flow.measurable_deriv _) (by rw [hv.lintegral_deriv]; exact hv.en)
  have h5 : Integrable (fun x => τ.deriv u x ^ 2) := by
    simp_rw [sq]
    exact h3.integrable_mul h3
  have h6 : Integrable (fun x => v x * τ.deriv u x) := h2.integrable_mul h3
  have h7 : Integrable (fun x => τ.deriv v x * u x) := h4.integrable_mul h1
  have h8 := h5.const_mul (4 : ℝ)
  have h9 := (h6.add h7).const_mul (2 : ℝ)
  simp only [Pi.add_apply] at h9
  refine ⟨h8.add h9, ?_⟩
  unfold J
  rw [integral_add h8 h9, integral_const_mul, integral_const_mul, integral_add h6 h7, ibp hu hv]
  ring

private lemma pointwise {δ : ℝ} (hδ : 0 < δ) (y x : X 3) (u : ℝ) (p : Fin 3 → ℝ) :
    u ^ 2 / (δ + ‖x - y‖ ^ 2) ≤
      ∑ i, (4 * p i ^ 2 + 2 * ((G δ y i x * u) * p i +
        ((1 / (δ + ‖x - y‖ ^ 2) - 2 * G δ y i x ^ 2) * u + G δ y i x * p i) * u)) := by
  let R := δ + ‖x - y‖ ^ 2
  have hr : 0 < R := by unfold R; positivity
  have hG : ∑ i, G δ y i x ^ 2 = ‖x - y‖ ^ 2 / R ^ 2 := by
    simp only [G, div_pow, ← Finset.sum_div]
    have he : ‖x - y‖ ^ 2 = ∑ i, ((x - y) i) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
    rw [← he]
  calc
    _ ≤ (∑ i, (2 / R - 5 * G δ y i x ^ 2)) * u ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hG, Finset.sum_const]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      change u ^ 2 / R ≤ _
      field_simp
      unfold R
      nlinarith [mul_nonneg hδ.le (sq_nonneg u)]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold R
      simp only [div_eq_mul_inv]
      linarith [sq_nonneg (2 * p i + G δ y i x * u)]

private lemma regularized {δ : ℝ} (hδ : 0 < δ) (y : X 3) {u : X 3 → ℝ}
    (hr : ∀ i : Fin 3, (transFlow (coord i)).Reg u) :
    ∫⁻ x, ENNReal.ofReal (u x ^ 2 / (δ + ‖x - y‖ ^ 2)) ≤ 4 * gradE u := by
  let T := fun i : Fin 3 => transFlow (coord i)
  let v := fun i x => G δ y i x * u x
  have hv : ∀ i, (T i).Reg (v i) := fun i => reg_G hδ y i (hr i)
  have hi := fun i => integral_J (hr i) (hv i)
  have hd : ∀ᵐ x, ∀ i, (T i).deriv (v i) x =
      (1 / (δ + ‖x - y‖ ^ 2) - 2 * G δ y i x ^ 2) * u x + G δ y i x * (T i).deriv u x := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [(hr i).deriv_smul (G := G δ y i) (hv i)] with x hx
    exact hx _ (deriv_G hδ y i x)
  have hpt : ∀ᵐ x, u x ^ 2 / (δ + ‖x - y‖ ^ 2) ≤ ∑ i, J (T i) u (v i) x := by
    filter_upwards [hd] with x hx
    simp only [J, hx]
    exact pointwise hδ y x (u x) (fun i => (T i).deriv u x)
  have hint : Integrable (fun x => ∑ i, J (T i) u (v i) x) :=
    integrable_finsetSum _ fun i _ => (hi i).1
  have hnn : 0 ≤ᵐ[volume] (fun x => ∑ i, J (T i) u (v i) x) := by
    filter_upwards [hpt] with x hx using le_trans (by positivity) hx
  have hn : ∀ i, 0 ≤ ∫ x, (T i).deriv u x ^ 2 :=
    fun i => integral_nonneg fun x => sq_nonneg _
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (∑ i, J (T i) u (v i) x) :=
      lintegral_mono_ae (hpt.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
    _ = ENNReal.ofReal (4 * ∑ i, ∫ x, (T i).deriv u x ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_finsetSum _ fun i _ => (hi i).1,
        Finset.mul_sum]
      exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun i _ => (hi i).2)
    _ = 4 * gradE u := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
      refine congrArg (4 * ·) (Finset.sum_congr rfl fun i _ => ?_)
      have h2 := Flow.memLp_two (Flow.measurable_deriv (τ := T i) u)
        (by rw [(hr i).lintegral_deriv]; exact (hr i).en)
      have hint2 : Integrable (fun x => (T i).deriv u x ^ 2) := by
        simp_rw [sq]
        exact h2.integrable_mul h2
      rw [ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun x => sq_nonneg _),
        ← (hr i).lintegral_deriv]
      exact lintegral_congr fun x => (Flow.enorm_real_sq _).symm

/-- The sharp inverse-square Hardy inequality for the difference quotient energy. -/
theorem hardy {u : X 3 → ℝ} (hu : Measurable u) (h2 : ∫⁻ x, ‖u x‖ₑ ^ 2 ≠ ∞)
    (hg : gradE u ≠ ∞) (y : X 3) :
    (∫⁻ x, ‖u x‖ₑ ^ 2 * coul (x - y) ^ 2) ≤ 4 * gradE u := by
  have hr : ∀ i : Fin 3, (transFlow (coord i)).Reg u := fun i =>
    ⟨hu, h2, ENNReal.sum_ne_top.1 hg i (Finset.mem_univ _)⟩
  let F := fun k (x : X 3) => ENNReal.ofReal (u x ^ 2 / (step k + ‖x - y‖ ^ 2))
  have hm : ∀ k, Measurable (F k) := fun k => by unfold F; fun_prop
  have hlim : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (‖u x‖ₑ ^ 2 * coul (x - y) ^ 2)) := by
    intro x
    have he : ∀ k, F k x =
        ‖u x‖ₑ ^ 2 * (ENNReal.ofReal (step k + ‖x - y‖ ^ 2))⁻¹ := by
      intro k
      have hk := step_pos k
      rw [Flow.enorm_real_sq, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (by positivity)]
    simp_rw [he]
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by finiteness))
    have hs := ENNReal.tendsto_ofReal (tendsto_step.add_const (‖x - y‖ ^ 2))
    rw [zero_add, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hs
    rw [coul, ← ENNReal.inv_pow]
    exact (continuous_inv.tendsto _).comp hs
  calc
    _ = ∫⁻ x, liminf (fun k => F k x) atTop :=
      lintegral_congr fun x => (hlim x).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ x, F k x) atTop := lintegral_liminf_le hm
    _ ≤ 4 * gradE u :=
      liminf_le_of_frequently_le' (Frequently.of_forall fun k => regularized (step_pos k) y hr)

end HardyThree

theorem coulSqD_ne_top {ρ : Measure (X 3)} [IsFiniteMeasure ρ] (h : SqrtH1 ρ) :
    coulSqD ρ ρ ≠ ∞ := by
  obtain ⟨u, hu, _, he, hg⟩ := h
  have hfin : ∫⁻ x, ‖u x‖ₑ ^ 2 ≠ ∞ := by
    have hρ := measure_ne_top ρ univ
    rwa [he, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hρ
  have hm : Measurable fun x => ‖u x‖ₑ ^ 2 := hu.eNorm.pow_const 2
  have hbound : coulSqD ρ ρ ≤ ∫⁻ _x, 4 * gradE u ∂ρ := by
    refine lintegral_mono fun x => ?_
    have hc : Measurable fun y => coul (x - y) ^ 2 :=
      (measurable_coul.comp (measurable_const.sub measurable_id)).pow_const 2
    rw [he, lintegral_withDensity_eq_lintegral_mul _ hm hc]
    refine le_trans (le_of_eq ?_) (HardyThree.hardy hu hfin hg.ne x)
    refine lintegral_congr fun y => ?_
    rw [Pi.mul_apply, ← coul_neg (x - y), neg_sub]
  rw [lintegral_const] at hbound
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hg.ne)
    (measure_ne_top _ _)) hbound

/-- `eq:variance_3D`, including finiteness of the inverse-square interaction. -/
theorem coulomb_variance_inverse_sq {σ : Stat} {Γ : GC 3 1 σ} {ħ : ℝ}
    (hħ : 0 < ħ) (h : Γ.IsMinimizer ħ coul) :
    coulSqD Γ.dens Γ.dens ≠ ∞ ∧
    ∑' k : ℕ, (Γ k).trace.toReal * ((k : ℝ) - (Γ.dens univ).toReal) ^ 2
      ≤ (Γ.dens univ).toReal + 3 * (Real.pi ^ 2 / 6) ^ (1 / 3 : ℝ)
        * (ħ ^ 2 * (Γ.dens univ).toReal) ^ (2 / 3 : ℝ)
        * (coulSqD Γ.dens Γ.dens).toReal ^ (1 / 3 : ℝ) := by
  have : IsFiniteMeasure Γ.dens := ⟨h.dens_fin.lt_top⟩
  have hD := coulSqD_ne_top (GC.sqrtH1_dens hħ h.dens_fin h.energy_fin)
  exact ⟨hD, coulomb_variance_inverse_sq_of_finite hħ h hD⟩

end GCOT
