import GCOT.Exclusion
import GCOT.Tent

/-!
# Locality of the gap

On a measurable set, equality of two densities implies almost everywhere
equality of their square roots and their first derivatives. This suffices
to identify the gap, even if the states have different statistics.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GCOT

variable {d : ℕ} {s s' : Stat}

lemma GC.sqrtD_eq_restrict {Γ : GC d 1 s} {Λ : GC d 1 s'} {B : Set (X d)}
    (hd : Γ.dens univ ≠ ∞) (hd' : Λ.dens univ ≠ ∞) (hB : MeasurableSet B)
    (he : Γ.dens.restrict B = Λ.dens.restrict B) :
    Γ.sqrtD =ᵐ[volume.restrict B] Λ.sqrtD := by
  rw [Γ.dens_eq hd, Λ.dens_eq hd', restrict_withDensity hB, restrict_withDensity hB,
    withDensity_eq_iff_of_sigmaFinite
      (Γ.measurable_sqrtD.pow_const 2).ennreal_ofReal.aemeasurable
      (Λ.measurable_sqrtD.pow_const 2).ennreal_ofReal.aemeasurable] at he
  filter_upwards [he] with x hx
  have heq := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg (Γ.sqrtD x)) (sq_nonneg (Λ.sqrtD x))).mp hx
  exact (sq_eq_sq₀ (Γ.sqrtD_nonneg x) (Λ.sqrtD_nonneg x)).mp heq

private lemma gap_le_congr [NeZero d] {r t : X d → ℝ} {B : Set (X d)}
    (hr : ∀ c, (trFlow d (coord c)).Reg r) (ht : ∀ c, (trFlow d (coord c)).Reg t)
    (he : r =ᵐ[volume.restrict B] t) : gap r B ≤ gap t B := by
  refine le_iInf fun ⟨v, hv⟩ => ?_
  have hf : ∫⁻ x in B, ‖v x‖ₑ ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (hv.reg 0).sq (setLIntegral_le_lintegral _ _)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hv.ne) (Or.inl hf)]
  have ho : ∫ x in B, (r x : ℂ) * v x = 0 := by
    refine Eq.trans (integral_congr_ae ?_) hv.ortho
    filter_upwards [he] with x hx using by rw [hx]
  refine (gap_mul_le hv.reg ho).trans_eq ?_
  unfold gapNum
  refine Finset.sum_congr rfl fun c _ => lintegral_congr_ae ?_
  filter_upwards [he, ae_restrict_of_ae ((hr c).local_eq (ht c))] with x hx hd
  rw [hd hx, hx]

/-- The Neumann gap of a spinless state depends only on the density in B. -/
lemma GC.gap_local {Γ : GC 3 1 s} {Λ : GC 3 1 s'} {B : Set (X 3)}
    (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞)
    (hk' : Λ.kinetic ≠ ∞) (hd' : Λ.dens univ ≠ ∞)
    (hB : MeasurableSet B) (he : Γ.dens.restrict B = Λ.dens.restrict B) :
    gap Γ.sqrtD B = gap Λ.sqrtD B := by
  have h := GC.sqrtD_eq_restrict hd hd' hB he
  exact le_antisymm (gap_le_congr (Γ.reg_sqrtD hk hd) (Λ.reg_sqrtD hk' hd') h)
    (gap_le_congr (Λ.reg_sqrtD hk' hd') (Γ.reg_sqrtD hk hd) h.symm)

end GCOT
