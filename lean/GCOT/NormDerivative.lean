import GCOT.Stability

/-!
# Differentiating a balance of squared amplitudes

The products need only have pointwise limits of difference quotients along a
common subsequence. The squares themselves need no finite kinetic energy.
-/

open MeasureTheory Filter Topology

namespace GCOT.Flow

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν}

private lemma tendsto_half_sq {g : Z → ℝ} {z : Z} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hg : Tendsto (fun n => τ.dq (φ n) g z) atTop (𝓝 (τ.deriv g z))) :
    Tendsto (fun n => τ.dq (φ n) (fun w => g w ^ 2) z / 2) atTop
      (𝓝 (g z * τ.deriv g z)) := by
  have ha := tendsto_act_of_dq hφ hg
  have h := (((ha.add_const (g z)).mul hg).div_const 2)
  rw [show (g z + g z) * τ.deriv g z / 2 = g z * τ.deriv g z by ring] at h
  refine h.congr fun n => ?_
  simp only [dq, smul_eq_mul]
  ring

lemma deriv_balance {u b f h : Z → ℝ} {c : ℝ}
    (hu : τ.Reg u) (hb : τ.Reg b) (hf : τ.Reg f) (hh : τ.Reg h)
    (he : ∀ z, f z ^ 2 + h z ^ 2 = c * u z ^ 2 + b z ^ 2) :
    ∀ᵐ z ∂ν, f z * τ.deriv f z + h z * τ.deriv h z =
      c * u z * τ.deriv u z + b z * τ.deriv b z := by
  obtain ⟨φ, hφ, h₁⟩ := exists_subseq₂ hu hb
  obtain ⟨ψ, hψ, h₂⟩ := hf.exists_subseq hφ
  obtain ⟨χ, hχ, h₃⟩ := hh.exists_subseq (hφ.comp hψ)
  have hp := hφ.comp (hψ.comp hχ)
  filter_upwards [h₁, h₂, h₃] with z hu' hf' hh'
  have L := (tendsto_half_sq hp (hf'.comp hχ.tendsto_atTop)).add (tendsto_half_sq hp hh')
  have R := ((tendsto_half_sq hp (hu'.1.comp (hψ.comp hχ).tendsto_atTop)).const_mul c).add
    (tendsto_half_sq hp (hu'.2.comp (hψ.comp hχ).tendsto_atTop))
  rw [mul_assoc c]
  refine tendsto_nhds_unique L (R.congr fun n => ?_)
  simp only [dq, smul_eq_mul]
  let k := (φ ∘ ψ ∘ χ) n
  linarith [congrArg (fun x => (2 : ℝ) ^ k * x) (he (τ.act (step k) z)),
    congrArg (fun x => (2 : ℝ) ^ k * x) (he z)]

end GCOT.Flow
