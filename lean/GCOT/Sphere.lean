import GCOT.Profile

/-!
# Averages over the unit sphere

The constant `c_d`, the average of `|ν₁|` over the unit sphere of `ℝ^d`, and the exchange
inequality averaged over all directions.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Pointwise

set_option linter.unusedSectionVars false

namespace GCOT

variable {d : ℕ}

/-- The surface measure of the unit sphere. -/
noncomputable def sph (d : ℕ) : Measure (sphere (0 : X d) 1) := (volume : Measure (X d)).toSphere

instance : IsFiniteMeasure (sph d) := by unfold sph; infer_instance

/-- A linear isometry acting on the unit sphere. -/
def sphMap (U : X d ≃ₗᵢ[ℝ] X d) (ν : sphere (0 : X d) 1) : sphere (0 : X d) 1 :=
  ⟨U ν, by simp⟩

lemma measurable_sphMap (U : X d ≃ₗᵢ[ℝ] X d) : Measurable (sphMap U) :=
  (U.continuous.measurable.comp measurable_subtypeVal).subtype_mk

lemma map_sphMap (U : X d ≃ₗᵢ[ℝ] X d) : (sph d).map (sphMap U) = sph d := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (measurable_sphMap U) hs]
  unfold sph
  rw [Measure.toSphere_apply' _ hs, Measure.toSphere_apply' _ (measurable_sphMap U hs)]
  congr 1
  have h1 : Ioo (0 : ℝ) 1 • (Subtype.val '' (sphMap U ⁻¹' s))
      = U ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_smul, mem_image, mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨ν, hν, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨_, hν, rfl⟩, by simp [sphMap]⟩
    · rintro ⟨r, hr, _, ⟨ν, hν, rfl⟩, hx⟩
      refine ⟨r, hr, _, ⟨sphMap U.symm ν, ?_, rfl⟩, ?_⟩
      · have : sphMap U (sphMap U.symm ν) = ν := by ext; simp [sphMap]
        rwa [this]
      · apply U.injective
        rw [← hx]
        simp [sphMap]
  rw [h1]
  exact (U.measurePreserving).measure_preimage_equiv (f := U.toHomeomorph.toMeasurableEquiv) _

/-- The integral of `|z·ν|` over the sphere. -/
noncomputable def sphI (z : X d) : ℝ≥0∞ := ∫⁻ ν, ENNReal.ofReal |inner ℝ (ν : X d) z| ∂(sph d)

lemma sphI_isometry (U : X d ≃ₗᵢ[ℝ] X d) (z : X d) : sphI (U z) = sphI z := by
  unfold sphI
  have hm : Measurable fun ν : sphere (0 : X d) 1 =>
      ENNReal.ofReal |inner ℝ (ν : X d) (U z)| := by fun_prop
  conv_lhs => rw [← map_sphMap U]
  rw [lintegral_map hm (measurable_sphMap U)]
  simp [sphMap]

lemma sphI_smul (r : ℝ) (z : X d) : sphI (r • z) = ENNReal.ofReal |r| * sphI z := by
  unfold sphI
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ν => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), inner_smul_right, abs_mul]

lemma sphI_eq_of_norm_eq {z z' : X d} (h : ‖z‖ = ‖z'‖) : sphI z = sphI z' := by
  have := sphI_isometry (Submodule.reflection (ℝ ∙ (z - z'))ᗮ) z
  rw [Submodule.reflection_sub h] at this
  exact this.symm

variable [NeZero d]

/-- The constant `c_d`: the average of `|ν₁|` over the unit sphere. -/
noncomputable def cd (d : ℕ) [NeZero d] : ℝ :=
  ((sph d univ)⁻¹ * ∫⁻ ν : sphere (0 : X d) 1, ENNReal.ofReal |(ν : X d) 0| ∂(sph d)).toReal

lemma cd_nonneg : 0 ≤ cd d := ENNReal.toReal_nonneg

lemma sph_univ_ne_zero : sph d univ ≠ 0 := by
  have : Nonempty (Fin d) := ⟨0⟩
  have h := Measure.toSphere_ne_zero (volume : Measure (X d))
  unfold sph
  rwa [Ne, Measure.measure_univ_eq_zero]

lemma sphI_le (z : X d) : sphI z ≤ ENNReal.ofReal ‖z‖ * sph d univ := by
  unfold sphI
  rw [← lintegral_const]
  refine lintegral_mono fun ν => ENNReal.ofReal_le_ofReal ?_
  have h := abs_real_inner_le_norm (ν : X d) z
  simpa using h

lemma ofReal_cd : ENNReal.ofReal (cd d)
    = (sph d univ)⁻¹ * sphI (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) := by
  unfold cd
  have e : ∫⁻ ν : sphere (0 : X d) 1, ENNReal.ofReal |(ν : X d) 0| ∂(sph d)
      = sphI (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) := by
    unfold sphI
    refine lintegral_congr fun ν => ?_
    simp [EuclideanSpace.inner_single_right]
  rw [e, ENNReal.ofReal_toReal]
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 sph_univ_ne_zero)
    (ne_top_of_le_ne_top ?_ (sphI_le _))
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

lemma sphI_eq (z : X d) : (sph d univ)⁻¹ * sphI z = ENNReal.ofReal (cd d * ‖z‖) := by
  have h1 : sphI z = sphI (‖z‖ • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) :=
    sphI_eq_of_norm_eq (by simp [norm_smul])
  rw [h1, sphI_smul, mul_left_comm, ← ofReal_cd, ← ENNReal.ofReal_mul (abs_nonneg _), abs_norm,
    mul_comm]

lemma cd_pos : 0 < cd d := by
  rw [← ENNReal.ofReal_pos]
  by_contra h0
  have h1 : ENNReal.ofReal (cd d) = 0 := by simpa using h0
  have h2 : ∀ z : X d, sphI z = 0 := by
    intro z
    have h := sphI_eq z
    rw [ENNReal.ofReal_mul cd_nonneg, h1, zero_mul, mul_eq_zero] at h
    exact h.resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
  have h3 : ∀ i : Fin d, ∀ᵐ ν : sphere (0 : X d) 1 ∂(sph d), (ν : X d) i = 0 := by
    intro i
    have h4 := h2 (EuclideanSpace.single i (1 : ℝ))
    unfold sphI at h4
    rw [lintegral_eq_zero_iff (by fun_prop)] at h4
    filter_upwards [h4] with ν hν
    simpa [EuclideanSpace.inner_single_right] using hν
  have h5 : ∀ᵐ ν : sphere (0 : X d) 1 ∂(sph d), False := by
    filter_upwards [ae_all_iff.2 h3] with ν hν
    have : (ν : X d) = 0 := by ext i; simpa using hν i
    have h6 : ‖(ν : X d)‖ = 1 := by simp
    rw [this, norm_zero] at h6
    exact zero_ne_one h6
  have h6 : sph d univ = 0 := by simpa [ae_iff] using h5
  exact sph_univ_ne_zero h6

lemma cd_le_one : cd d ≤ 1 := by
  rw [← ENNReal.ofReal_le_one, ofReal_cd]
  calc _ ≤ (sph d univ)⁻¹ * (ENNReal.ofReal ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖
        * sph d univ) := by gcongr; exact sphI_le _
    _ = 1 := by
        have h1 : ‖(EuclideanSpace.single (0 : Fin d) (1 : ℝ) : X d)‖ = 1 := by simp
        rw [h1, ENNReal.ofReal_one, one_mul,
          ENNReal.inv_mul_cancel sph_univ_ne_zero (measure_ne_top _ _)]

/-- The exchange inequality averaged over all the directions, for a general interaction. -/
theorem GC.ExchangeBound.averaged {q : ℕ} {σ : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {a : ℝ≥0∞}
    (hw : Measurable w) (ha : a ≠ ∞) {Γ : GC d q σ} (hex : Γ.ExchangeBound ħ w a) {N K : ℕ}
    (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) {s : ℝ} (hs : 0 < s) :
    2⁻¹ * ∫⁻ p, w (p.1 - p.2) * ENNReal.ofReal (cd d * ‖p.1 - p.2‖) ∂(Γ.npair N + Γ.npair K)
      ≤ a * ∫⁻ x, ∫⁻ y, w (x - y) * ENNReal.ofReal (cd d * ‖x - y‖ + s)
          ∂(Γ.ndens K) ∂(Γ.ndens N)
        + ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal (1 / (2 * s)) * (N + K)) := by
  have hfN : IsFiniteMeasure (Γ.ndens N) := ⟨by
    rw [GC.ndens_univ hN]; exact ENNReal.natCast_lt_top _⟩
  have hfK : IsFiniteMeasure (Γ.ndens K) := ⟨by
    rw [GC.ndens_univ hK]; exact ENNReal.natCast_lt_top _⟩
  have hpN : IsFiniteMeasure (Γ.npair N) := ⟨by
    rw [GC.npair_univ hN]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)⟩
  have hpK : IsFiniteMeasure (Γ.npair K) := ⟨by
    rw [GC.npair_univ hK]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)⟩
  set τ : Measure (sphere (0 : X d) 1) := (sph d univ)⁻¹ • sph d with hτ
  have hτ1 : τ univ = 1 := by
    rw [hτ, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel sph_univ_ne_zero (measure_ne_top _ _)]
  have hτf : IsFiniteMeasure τ := ⟨by rw [hτ1]; exact ENNReal.one_lt_top⟩
  have hI : ∀ z : X d, ∫⁻ ν, ENNReal.ofReal |inner ℝ (ν : X d) z| ∂τ
      = ENNReal.ofReal (cd d * ‖z‖) := by
    intro z
    rw [hτ, lintegral_smul_measure, smul_eq_mul]
    exact sphI_eq z
  have hI2 : ∀ z : X d, ∫⁻ ν, (ENNReal.ofReal |inner ℝ (ν : X d) z| + ENNReal.ofReal s) ∂τ
      = ENNReal.ofReal (cd d * ‖z‖ + s) := by
    intro z
    rw [lintegral_add_right _ measurable_const, hI, lintegral_const, hτ1, mul_one,
      ENNReal.ofReal_add (mul_nonneg cd_pos.le (norm_nonneg _)) hs.le]
  have hwp : Measurable fun p : X d × X d => w (p.1 - p.2) :=
    hw.comp (measurable_fst.sub measurable_snd)
  have hin : Measurable fun q : sphere (0 : X d) 1 × (X d × X d) =>
      ENNReal.ofReal |inner ℝ (q.1 : X d) (q.2.1 - q.2.2)| := by fun_prop
  have key := lintegral_mono (μ := τ) fun ν : sphere (0 : X d) 1 =>
    GC.ExchangeBound.halfspaces hw ha hex hN hK (ν : X d) hs
  have hn : ∀ ν : sphere (0 : X d) 1, ‖(ν : X d)‖ = 1 := fun ν => by simp
  simp_rw [hn, one_pow] at key
  rw [lintegral_add_right _ measurable_const, lintegral_const, hτ1, mul_one,
    lintegral_param_swap (c := 2⁻¹) (by simp) hwp hin,
    lintegral_param_swap₂ ha hwp (hin.add_const (ENNReal.ofReal s))] at key
  simp_rw [hI, hI2] at key
  exact key

end GCOT
