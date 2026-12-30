import GCOT.OrbOcc
import GCOT.SlaterPair

/-!
# Overlaps

For a normalized function `S` of the configuration, `C.ovl S = ⟨S, Γ_n S⟩`. If `Tr Γ_n ≤ 1` and `⟨S, Γ_n S⟩ → 1`, then `Γ_n` converges in the
trace class to the projection onto `S`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace GCOT

variable {d q n : ℕ} {s : Stat}

/-- The partial scalar product. -/
noncomputable def pscal {Ω : Type*} (S : (Fin n → Pt d q) → ℂ) (ψ : Ω × (Fin n → Pt d q) → ℂ) (ω : Ω) : ℂ :=
  ∫ z, conj (S z) * ψ (ω, z) ∂(confMeas d q (Fin n))

/-- The diagonal matrix element `⟨S, Γ_n S⟩`. -/
noncomputable def Comp.ovl (S : (Fin n → Pt d q) → ℂ) (C : Comp d q s n) : ℝ≥0∞ := ∫⁻ ω, ‖pscal S C.ψ ω‖ₑ ^ 2 ∂C.μ

variable {S : (Fin n → Pt d q) → ℂ} (hS : Measurable S) (hS2 : ∫⁻ z, ‖S z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) = 1)

include hS in
lemma measurable_pscal {Ω : Type*} [MeasurableSpace Ω] {ψ : Ω × (Fin n → Pt d q) → ℂ} (hψ : Measurable ψ) : Measurable (pscal S ψ) := by
  have h : Measurable fun z : Ω × (Fin n → Pt d q) => conj (S z.2) * ψ z :=
    (Complex.continuous_conj.measurable.comp (hS.comp measurable_snd)).mul hψ
  exact h.stronglyMeasurable.integral_prod_right'.measurable

include hS hS2

lemma pscal_sq_le {Ω : Type*} [MeasurableSpace Ω] {ψ : Ω × (Fin n → Pt d q) → ℂ} (hψ : Measurable ψ) (ω : Ω) :
    ‖pscal S ψ ω‖ₑ ^ 2 ≤ ∫⁻ z, ‖ψ (ω, z)‖ₑ ^ 2 ∂(confMeas d q (Fin n)) := by
  have h := enorm_integral_mul_sq_le (ν := confMeas d q (Fin n)) (Complex.continuous_conj.measurable.comp hS)
    (hψ.comp measurable_prodMk_left : Measurable fun z => ψ (ω, z))
  refine h.trans (le_of_eq ?_)
  have : ∫⁻ z, ‖((starRingEnd ℂ) ∘ S) z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) = 1 := by
    rw [← hS2]
    refine lintegral_congr fun z => ?_
    rw [Function.comp_apply, RCLike.eNorm_conj]
  rw [this, one_mul]; rfl

lemma lintegral_pscal_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] {ψ : Ω × (Fin n → Pt d q) → ℂ} (hψ : Measurable ψ) :
    ∫⁻ ω, ‖pscal S ψ ω‖ₑ ^ 2 ∂μ ≤ ∫⁻ z, ‖ψ z‖ₑ ^ 2 ∂(μ.prod (confMeas d q (Fin n))) := by
  rw [lintegral_prod _ (hψ.eNorm.pow_const 2).aemeasurable]
  exact lintegral_mono fun ω => pscal_sq_le hS hS2 hψ ω

lemma Comp.ovl_le (C : Comp d q s n) : C.ovl S ≤ C.trace := lintegral_pscal_le hS hS2 C.μ C.meas

/-- The overlap does not increase under the reduction of the auxiliary space. -/
lemma Comp.ovl_red_le (C : Comp d q s n) : C.red.ovl S ≤ C.ovl S := by
  have hg := measurable_pscal hS C.meas
  have key : ∀ m : ℕ, pscal S C.red.ψ m
      = ∫ ω, conj (evec C.μ (confMeas d q (Fin n)) (hcell d q n) C.ψ m ω) * pscal S C.ψ ω ∂C.μ := fun m => by
    set e := evec C.μ (confMeas d q (Fin n)) (hcell d q n) C.ψ m with he
    have hem : Measurable (e : C.Ω → ℂ) := (Lp.stronglyMeasurable _).measurable
    have he2 : ∫⁻ ω, ‖e ω‖ₑ ^ 2 ∂C.μ ≠ ∞ := by
      rw [← Flow.eLpNorm_two_sq hem.aestronglyMeasurable]
      exact ENNReal.pow_ne_top (Lp.memLp e).eLpNorm_ne_top
    have hu : Measurable fun z : C.Ω × (Fin n → Pt d q) => e z.1 * S z.2 := (hem.comp measurable_fst).mul (hS.comp measurable_snd)
    have hu2 : ∫⁻ z : C.Ω × (Fin n → Pt d q), ‖e z.1 * S z.2‖ₑ ^ 2 ∂(C.μ.prod (confMeas d q (Fin n))) ≠ ∞ := by
      simp_rw [eNorm_mul, mul_pow]
      rw [lintegral_prod_mul (hem.eNorm.pow_const 2).aemeasurable (hS.eNorm.pow_const 2).aemeasurable, hS2, mul_one]
      exact he2
    have hI := integrable_conj_mul (Flow.memLp_two hu hu2) (Flow.memLp_two C.meas C.fin)
    have h1 := integral_integral_swap (f := fun ω z => conj (e ω * S z) * C.ψ (ω, z)) hI
    unfold pscal
    calc _ = ∫ z, ∫ ω, conj (e ω * S z) * C.ψ (ω, z) ∂C.μ ∂(confMeas d q (Fin n)) := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          show conj (S z) * ∫ ω, conj (e ω) * C.ψ (ω, z) ∂C.μ = _
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          simp only [map_mul]; ring
      _ = _ := by
          rw [← h1]
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          dsimp only
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          simp only [map_mul]; ring
  show ∫⁻ m, ‖pscal S C.red.ψ m‖ₑ ^ 2 ∂(Measure.count : Measure ℕ) ≤ _
  rw [lintegral_count]
  simp_rw [key]
  rcases isEmpty_or_nonempty (Fin n → Pt d q) with hE | ⟨⟨z₀⟩⟩
  · have : ∀ ω, pscal S C.ψ ω = 0 := fun ω => by
      unfold pscal
      rw [Measure.eq_zero_of_isEmpty (confMeas d q (Fin n)), integral_zero_measure]
    simp [this]
  · exact redu_bessel C.μ (confMeas d q (Fin n)) (h := hcell d q n) (f := C.ψ) (g := fun p => pscal S C.ψ p.1) (hg.comp measurable_fst) z₀

/-- The overlaps converge. -/
lemma Comp.Lim.ovl {C : ℕ → Comp d q s n} {B : Comp d q s n} (h : Comp.Lim C B) : Tendsto (fun k => (C k).red.ovl S) atTop (𝓝 (B.ovl S)) := by
  obtain ⟨v, hv, hs, hf, rfl, hl⟩ := h
  have hmu := fun k => measurable_pscal hS (C k).rψ_meas
  have hmv := measurable_pscal hS hv
  have hSL : MemLp S 2 (confMeas d q (Fin n)) := Flow.memLp_two hS (by rw [hS2]; exact ENNReal.one_ne_top)
  have hslice : ∀ {u : ℕ × (Fin n → Pt d q) → ℂ}, Measurable u → ∫⁻ z, ‖u z‖ₑ ^ 2 ∂(natMeas (confMeas d q (Fin n))) ≠ ∞ →
      ∀ m, Integrable (fun z => conj (S z) * u (m, z)) (confMeas d q (Fin n)) := fun {u} hu hu2 m => by
    have hm : Measurable fun z => u (m, z) := hu.comp measurable_prodMk_left
    refine integrable_conj_mul hSL (Flow.memLp_two hm ?_)
    rw [lintegral_prod _ (hu.eNorm.pow_const 2).aemeasurable, lintegral_count] at hu2
    exact ne_top_of_tsum_ne_top hu2 m
  have h1 : Tendsto (fun k => ∫⁻ m, ‖pscal S (C k).rψ m - pscal S v m‖ₑ ^ 2 ∂(Measure.count : Measure ℕ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun k => zero_le) fun k => ?_
    have h2 := lintegral_pscal_le hS hS2 (Measure.count : Measure ℕ) ((C k).rψ_meas.fun_sub hv)
    refine le_trans (le_of_eq (lintegral_congr fun m => ?_)) h2
    congr 2
    unfold pscal
    rw [← integral_sub (hslice (C k).rψ_meas (C k).rψ_fin m) (hslice hv hf m)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only; ring
  have h3 := tendsto_weight hmu hmv h1 (F := fun _ => 1) measurable_const ENNReal.one_ne_top (fun _ => le_rfl)
  simp only [one_mul] at h3
  exact h3

/-- Multiples of `S`. -/
lemma Comp.ovl_of_mul (C : Comp d q s n) {c : C.Ω → ℂ} (hc : Measurable c)
    (h : C.ψ =ᵐ[C.μ.prod (confMeas d q (Fin n))] fun z => c z.1 * S z.2) :
    (∀ F : (Fin n → Pt d q) → ℝ≥0∞, Measurable F → C.ex F = (∫⁻ ω, ‖c ω‖ₑ ^ 2 ∂C.μ) * ∫⁻ z, F z * ‖S z‖ₑ ^ 2 ∂(confMeas d q (Fin n))) ∧
    C.trace = ∫⁻ ω, ‖c ω‖ₑ ^ 2 ∂C.μ ∧ C.ovl S = C.trace := by
  have h1 : ∀ F : (Fin n → Pt d q) → ℝ≥0∞, Measurable F →
      C.ex F = (∫⁻ ω, ‖c ω‖ₑ ^ 2 ∂C.μ) * ∫⁻ z, F z * ‖S z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) := fun F hF => by
    unfold Comp.ex expect
    have e : ∀ᵐ z ∂(C.μ.prod (confMeas d q (Fin n))), F z.2 * ‖C.ψ z‖ₑ ^ 2 = ‖c z.1‖ₑ ^ 2 * (F z.2 * ‖S z.2‖ₑ ^ 2) := by
      filter_upwards [h] with z hz
      rw [hz, eNorm_mul, mul_pow]; ring
    rw [lintegral_congr_ae e]
    exact lintegral_prod_mul (f := fun ω => ‖c ω‖ₑ ^ 2) (g := fun z => F z * ‖S z‖ₑ ^ 2) (hc.eNorm.pow_const 2).aemeasurable
      (hF.mul (hS.eNorm.pow_const 2)).aemeasurable
  have h2 : C.trace = ∫⁻ ω, ‖c ω‖ₑ ^ 2 ∂C.μ := by
    rw [C.trace_eq_ex, h1 1 measurable_one]
    simp only [Pi.one_apply, one_mul]
    rw [hS2, mul_one]
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  unfold Comp.ovl
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
  congr 2
  unfold pscal
  have e1 : ∀ᵐ z ∂(confMeas d q (Fin n)), conj (S z) * C.ψ (ω, z) = c ω * ((‖S z‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hω] with z hz
    rw [hz, mul_left_comm, Complex.conj_mul']; push_cast; rfl
  rw [integral_congr_ae e1, integral_const_mul, integral_complex_ofReal,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _) (hS.norm.pow_const 2).aestronglyMeasurable]
  have : ∫⁻ z, ENNReal.ofReal (‖S z‖ ^ 2) ∂(confMeas d q (Fin n)) = 1 := by
    rw [← hS2]; exact lintegral_congr fun z => (enorm_sq_ofReal _).symm
  rw [this, ENNReal.toReal_one]; simp

end GCOT
