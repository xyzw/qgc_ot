import GCOT.TripleMarginal
import GCOT.TripleMass
import GCOT.SwapMinimizer

/-!
# Local excess on a pair of sectors

A derivative in a particle coordinate acts on just one factor of the
tensor product. After centering, its local squared norm is multiplied
by the trace of the other sector, which is at most one.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GCOT.Triple

private lemma factor_integral {Z A D : Type} [MeasurableSpace Z] [MeasurableSpace A]
    [MeasurableSpace D] {μ : Measure Z} {ν : Measure A} {σ : Measure D}
    [SFinite ν] [SFinite σ] {τ : Flow Z μ} {η : Flow A ν} {u : Z → ℂ} {f : A → ℂ}
    {g : D → ℂ} {p : Z → A × D} {b : A → ℝ≥0∞} {l : A → ℝ}
    (hp : MeasurePreserving p μ (ν.prod σ)) (hu : τ.Reg u) (hf : η.Reg f)
    (hg : Measurable g) (hb : Measurable b) (hl : Measurable l)
    (he : ∀ z t, u (τ.act t z) = f (η.act t (p z).1) * g (p z).2) :
    (∫⁻ z, b (p z).1 * ‖τ.deriv u z - l (p z).1 • u z‖ₑ ^ 2 ∂μ) =
      (∫⁻ x, b x * ‖η.deriv f x - l x • f x‖ₑ ^ 2 ∂ν) * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂σ := by
  have he₀ (z) : u z = f (p z).1 * g (p z).2 := by
    simpa only [Flow.act_zero] using he z 0
  have hd : ∀ᵐ z ∂μ, τ.deriv u z = η.deriv f (p z).1 * g (p z).2 := by
    obtain ⟨φ,hφ,h₁⟩ := hu.exists_subseq strictMono_id
    obtain ⟨ψ,hψ,h₂⟩ := hf.exists_subseq hφ
    filter_upwards [h₁, hp.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae h₂)]
      with z hz hz'
    refine tendsto_nhds_unique ((hz.comp hψ.tendsto_atTop).congr fun k => ?_)
      (hz'.mul_const (g (p z).2))
    simp only [Function.comp_apply, id, Flow.dq, he, he₀, ← sub_mul, smul_mul_assoc]
  have h₁ : Measurable (fun x => b x * ‖η.deriv f x - l x • f x‖ₑ ^ 2) :=
    hb.mul (((η.measurable_deriv f).sub (hl.smul hf.meas)).eNorm.pow_const 2)
  have h₂ := hg.eNorm.pow_const 2
  refine Eq.trans (lintegral_congr_ae ?_) ((hp.lintegral_comp
    ((h₁.comp measurable_fst).fun_mul (h₂.comp measurable_snd))).trans
      (lintegral_prod_mul h₁.aemeasurable h₂.aemeasurable))
  filter_upwards [hd] with z hz
  simp only [Function.comp_apply, hz, he₀, ← smul_mul_assoc, ← sub_mul, eNorm_mul, mul_pow,
    mul_assoc]

variable {s : Stat} {Γ : GC 3 1 s} {ħ : ℝ} {w : X 3 → ℝ≥0∞} {n m : ℕ} {B : Set (X 3)}

/-- The centered kinetic energy of any labelled particle in a product of
two original sectors is bounded by the local kinetic excess. -/
lemma G_tens_le (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (hB : MeasurableSet B)
    (i : Fin n ⊕ Fin m) :
    G ((Γ n).μ.prod (Γ m).μ) Γ.sqrtD B (tens (Γ n).ψ (Γ m).ψ) i ≤
      ∫⁻ x in B, Γ.theta x := by
  have hu : Swap.Regular ((Γ n).μ.prod (Γ m).μ) (tens (Γ n).ψ (Γ m).ψ) :=
    ⟨measurable_tens (Γ n).meas (Γ m).meas, Swap.tens_mass_ne_top _ _,
      Swap.tens_kin_ne_top h hħ _ _⟩
  have hk (k : ℕ) := Comp.kinetic_ne_top_of_energy hħ (h.comp_energy_ne_top k)
  have hp := measurePreserving_unmix (d := 3) (q := 1) (ι₁ := Fin n) (ι₂ := Fin m)
    (Γ n).μ (Γ m).μ
  have hb {k : ℕ} (j : Fin k) : Measurable (fun z : (Γ k).Ω × (Fin k → Pt 3 1) =>
      B.indicator (1 : X 3 → ℝ≥0∞) (z.2 j).1) :=
    (measurable_one.indicator hB).comp (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))
  have hl {k : ℕ} (j : Fin k) (c : Fin 3) : Measurable (fun z : (Γ k).Ω × (Fin k → Pt 3 1) =>
      (trFlow 3 (coord c)).deriv Γ.sqrtD (z.2 j).1 / Γ.sqrtD (z.2 j).1) :=
    (((trFlow 3 (coord c)).measurable_deriv Γ.sqrtD).div Γ.measurable_sqrtD).comp
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))
  cases i with
  | inl j =>
    refine le_trans ?_ ((mul_le_of_le_one_right bot_le (h.trace_le_one m)).trans
      (G_le (h.kinetic_ne_top hħ) h.dens_fin hB j))
    unfold G
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    have hh := factor_integral hp (hu.reg (.inl j) c)
      ((Γ n).kinetic_reg (hk n) j c) (Γ m).meas (hb j) (hl j c) (by
        intro z t
        have e := moveOne_inl_comp j (t • coord c) z.2
        change (Γ n).ψ (z.1.1, moveOne (.inl j) (t • coord c) z.2 ∘ Sum.inl) *
          (Γ m).ψ (z.1.2, moveOne (.inl j) (t • coord c) z.2 ∘ Sum.inr) = _
        rw [e.1, e.2]; rfl)
    exact hh.le
  | inr j =>
    refine le_trans ?_ ((mul_le_of_le_one_right bot_le (h.trace_le_one n)).trans
      (G_le (h.kinetic_ne_top hħ) h.dens_fin hB j))
    unfold G
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    have hh := factor_integral
      (Measure.measurePreserving_swap.comp hp) (hu.reg (.inr j) c)
      ((Γ m).kinetic_reg (hk m) j c) (Γ n).meas (hb j) (hl j c) (by
        intro z t
        have e := moveOne_inr_comp j (t • coord c) z.2
        change (Γ n).ψ (z.1.1, moveOne (.inr j) (t • coord c) z.2 ∘ Sum.inl) *
          (Γ m).ψ (z.1.2, moveOne (.inr j) (t • coord c) z.2 ∘ Sum.inr) = _
        rw [e.1, e.2, mul_comm]; rfl)
    exact hh.le

end GCOT.Triple
