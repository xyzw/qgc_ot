import GCOT.Archimedes
import GCOT.ExpKernel

/-!
# The averaged exchange inequality in `ℝ³`, with the exact kernel

We compute `φ(r) = ∫ (g(u+r)g(-u) + g(-u-r)g(u)) du = r coth r` (`phiE_eq`, in the form of a
geometric series) and deduce that the kernel `Φ_s` of `eq:after_average` is equal to `1/2 + H_s`
where `H_s` is a superposition of the functions `e^{-t|z|}` (`avgK_eq`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-- The function `φ(r) = r coth r`, defined by the integral. -/
noncomputable def phiE (r : ℝ) : ℝ≥0∞ := ∫⁻ u, ENNReal.ofReal (profM (u + r) u)

lemma measurable_phiE : Measurable phiE := by
  unfold phiE
  have : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (profM (p.2 + p.1) p.2) :=
    (continuous_profM.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2 + p.1, p.2))).measurable
      |>.ennreal_ofReal
  exact this.lintegral_prod_right'

/-- The ratio of the two terms in `profM`. -/
lemma profM_ratio (r u : ℝ) : (1 - prof (u + r)) * prof u
    = Real.exp (-2 * r) * (prof (u + r) * (1 - prof u)) := by
  unfold prof
  have h1 := Real.exp_pos (-2 * u)
  have h2 := Real.exp_pos (-2 * r)
  have e : Real.exp (-2 * (u + r)) = Real.exp (-2 * u) * Real.exp (-2 * r) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  field_simp
  ring

lemma profM_eq {r : ℝ} (hr : r ≠ 0) (u : ℝ) : profM (u + r) u
    = (1 + 2 * (Real.exp (-(2 * |r|)) / (1 - Real.exp (-(2 * |r|))))) * |prof (u + r) - prof u| := by
  have hq1 : Real.exp (-(2 * |r|)) < 1 := by
    rw [Real.exp_lt_one_iff]; have := abs_pos.2 hr; linarith
  set q := Real.exp (-(2 * |r|)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have h1q : 0 < 1 - q := by linarith
  have a1 := prof_pos (u + r); have a2 := prof_lt_one (u + r)
  have b1 := prof_pos u; have b2 := prof_lt_one u
  have hP : 0 < prof (u + r) * (1 - prof u) := mul_pos a1 (by linarith)
  have hN : 0 < (1 - prof (u + r)) * prof u := mul_pos (by linarith) b1
  have hd : prof (u + r) - prof u
      = prof (u + r) * (1 - prof u) - (1 - prof (u + r)) * prof u := by ring
  have h := profM_ratio r u
  unfold profM
  rw [hd]
  set P := prof (u + r) * (1 - prof u)
  set N := (1 - prof (u + r)) * prof u
  rcases lt_or_gt_of_ne hr with hr' | hr'
  · have e : P = q * N := by
      have : Real.exp (-2 * r) = q⁻¹ := by
        rw [hq, ← Real.exp_neg, abs_of_neg hr']; congr 1; ring
      rw [h, this]; field_simp
    rw [e, show q * N - N = -((1 - q) * N) by ring, abs_neg, abs_of_pos (by positivity)]
    field_simp
    ring
  · have e : N = q * P := by
      have : Real.exp (-2 * r) = q := by
        rw [hq, abs_of_pos hr']; congr 1; ring
      rw [h, this]
    rw [e, show P - q * P = (1 - q) * P by ring, abs_of_pos (by positivity)]
    field_simp
    ring

lemma tsum_exp_geom {a : ℝ} (ha : 0 < a) :
    ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((j + 1) * a)))
      = ENNReal.ofReal (Real.exp (-a) / (1 - Real.exp (-a))) := by
  have hq1 : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hq0 := Real.exp_pos (-a)
  have hs := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left (Real.exp (-a))
  have e : ∀ j : ℕ, Real.exp (-a) * Real.exp (-a) ^ j = Real.exp (-((j + 1) * a)) := by
    intro j
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  simp_rw [e] at hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs.summable, hs.tsum_eq,
    div_eq_mul_inv]

/-- `φ(r) = r coth r`. -/
lemma phiE_eq {r : ℝ} (hr : r ≠ 0) : phiE r = ENNReal.ofReal |r|
    * (1 + 2 * ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((j + 1) * (2 * |r|))))) := by
  have har := abs_pos.2 hr
  have hq1 : Real.exp (-(2 * |r|)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hq0 := Real.exp_pos (-(2 * |r|))
  have hc : 0 ≤ Real.exp (-(2 * |r|)) / (1 - Real.exp (-(2 * |r|))) :=
    div_nonneg hq0.le (by linarith)
  unfold phiE
  simp_rw [profM_eq hr]
  have e : ∀ u, ENNReal.ofReal ((1 + 2 * (Real.exp (-(2 * |r|)) / (1 - Real.exp (-(2 * |r|)))))
      * |prof (u + r) - prof u|)
      = ENNReal.ofReal (1 + 2 * (Real.exp (-(2 * |r|)) / (1 - Real.exp (-(2 * |r|)))))
        * ENNReal.ofReal |prof (u + r) - prof u| := fun u => ENNReal.ofReal_mul (by positivity)
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prof_sub, mul_comm,
    tsum_exp_geom (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma phiE_abs (r : ℝ) : phiE |r| = phiE r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [phiE_eq hr, phiE_eq (abs_ne_zero.2 hr), abs_abs]

lemma phiE_le (r : ℝ) : phiE r ≤ ENNReal.ofReal |r| + 1 := lintegral_profM_le r

/-! ### The inequality for half spaces -/

variable {d q : ℕ} {σ : Stat}

lemma lintegral_mTh_eq (ν : X d) {s : ℝ} (hs : 0 < s) (x y : X d) :
    ∫⁻ t, mTh (thetaC ν s t) x y = ENNReal.ofReal s * phiE (inner ℝ ν (x - y) / s) := by
  simp_rw [mTh_thetaC]
  set δ := inner ℝ ν (x - y) / s with hδ
  have e : ∀ t, ENNReal.ofReal (profM ((inner ℝ ν x - t) / s) ((inner ℝ ν y - t) / s))
      = (fun u => ENNReal.ofReal (profM (u + δ) u)) ((inner ℝ ν y - t) / s) := by
    intro t
    have : (inner ℝ ν x - t) / s = (inner ℝ ν y - t) / s + δ := by
      rw [hδ, inner_sub_right]; ring
    rw [this]
  have hm : Measurable fun u => ENNReal.ofReal (profM (u + δ) u) :=
    (continuous_profM.comp (by fun_prop : Continuous fun u : ℝ => (u + δ, u))).measurable
      |>.ennreal_ofReal
  simp_rw [e]
  rw [lintegral_rescale hs _ hm]
  rfl

/-- The exchange inequality integrated over all the half spaces orthogonal to `ν`, with the exact
kernel. -/
theorem GC.ExchangeBound.halfspaces_exact {ħ : ℝ} {w : X d → ℝ≥0∞} {a : ℝ≥0∞}
    (hw : Measurable w) (ha : a ≠ ∞) {Γ : GC d q σ} (hex : Γ.ExchangeBound ħ w a) {N K : ℕ}
    (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) (ν : X d) {s : ℝ} (hs : 0 < s) :
    2⁻¹ * ∫⁻ p, w (p.1 - p.2) * (ENNReal.ofReal s * phiE (inner ℝ ν (p.1 - p.2) / s))
        ∂(Γ.npair N + Γ.npair K)
      ≤ a * ∫⁻ x, ∫⁻ y, w (x - y) * (ENNReal.ofReal s * phiE (inner ℝ ν (x - y) / s))
          ∂(Γ.ndens K) ∂(Γ.ndens N)
        + ENNReal.ofReal (ħ ^ 2) * (ENNReal.ofReal (‖ν‖ ^ 2 / (2 * s)) * (N + K)) := by
  have hfN : IsFiniteMeasure (Γ.ndens N) := ⟨by rw [GC.ndens_univ hN]; exact ENNReal.natCast_lt_top _⟩
  have hfK : IsFiniteMeasure (Γ.ndens K) := ⟨by rw [GC.ndens_univ hK]; exact ENNReal.natCast_lt_top _⟩
  have hpN : IsFiniteMeasure (Γ.npair N) := ⟨by
    rw [GC.npair_univ hN]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)⟩
  have hpK : IsFiniteMeasure (Γ.npair K) := ⟨by
    rw [GC.npair_univ hK]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)⟩
  have hmm := measurable_mTh_joint (s := s) ν
  have hwp : Measurable fun p : X d × X d => w (p.1 - p.2) :=
    hw.comp (measurable_fst.sub measurable_snd)
  have key : ∀ t : ℝ, 2⁻¹ * ∫⁻ p, w (p.1 - p.2) * mTh (thetaC ν s t) p.1 p.2
        ∂(Γ.npair N + Γ.npair K)
      ≤ a * ∫⁻ x, ∫⁻ y, w (x - y) * mTh (thetaC ν s t) x y ∂(Γ.ndens K) ∂(Γ.ndens N)
        + ENNReal.ofReal (ħ ^ 2) * ∫⁻ x, ‖fderiv ℝ (thetaC ν s t) x‖ₑ ^ 2
          ∂(Γ.ndens N + Γ.ndens K) := by
    intro t
    obtain ⟨L, hL⟩ := lipschitz_thetaC ν s t
    exact hex N hN K hK _ L hL
  have hI := lintegral_mono (μ := (volume : Measure ℝ)) key
  have hm3 : Measurable fun t => ENNReal.ofReal (ħ ^ 2)
      * ∫⁻ x, ‖fderiv ℝ (thetaC ν s t) x‖ₑ ^ 2 ∂(Γ.ndens N + Γ.ndens K) :=
    ((measurable_fderiv_thetaC ν s).lintegral_prod_right').const_mul _
  rw [lintegral_add_right _ hm3,
    lintegral_param_swap (c := 2⁻¹) (by simp) hwp hmm,
    lintegral_param_swap₂ ha hwp hmm,
    lintegral_param_fderiv ν hs] at hI
  rw [add_apply, GC.ndens_univ hN, GC.ndens_univ hK] at hI
  simp_rw [lintegral_mTh_eq ν hs] at hI
  exact hI

/-! ### The average over the directions -/

/-- The average of `s φ(⟨ν, z⟩ / s)` over the directions `ν`. -/
noncomputable def avgK (s : ℝ) (z : X 3) : ℝ≥0∞ :=
  ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal s * phiE (u * ‖z‖ / s)

lemma measurable_avgK (s : ℝ) : Measurable (avgK s) := by
  unfold avgK
  have : Measurable fun p : X 3 × ℝ => ENNReal.ofReal s * phiE (p.2 * ‖p.1‖ / s) :=
    (measurable_phiE.comp (by fun_prop)).const_mul _
  exact this.lintegral_prod_right'

/-- The exchange inequality averaged over all the directions in `ℝ³`, with the exact kernel
(`eq:after_average`). -/
theorem GC.ExchangeBound.averaged_exact {ħ : ℝ} {w : X 3 → ℝ≥0∞} {a : ℝ≥0∞}
    (hw : Measurable w) (ha : a ≠ ∞) {Γ : GC 3 q σ} (hex : Γ.ExchangeBound ħ w a) {N K : ℕ}
    (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) {s : ℝ} (hs : 0 < s) :
    2⁻¹ * ∫⁻ p, w (p.1 - p.2) * avgK s (p.1 - p.2) ∂(Γ.npair N + Γ.npair K)
      ≤ a * ∫⁻ x, ∫⁻ y, w (x - y) * avgK s (x - y) ∂(Γ.ndens K) ∂(Γ.ndens N)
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
  set τ : Measure (Metric.sphere (0 : X 3) 1) := (sph 3 univ)⁻¹ • sph 3 with hτ
  have hτ1 : τ univ = 1 := by
    rw [hτ, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel sph_univ_ne_zero (measure_ne_top _ _)]
  have hτf : IsFiniteMeasure τ := ⟨by rw [hτ1]; exact ENNReal.one_lt_top⟩
  have hF : Measurable fun v : ℝ => ENNReal.ofReal s * phiE (v / s) :=
    (measurable_phiE.comp (by fun_prop)).const_mul _
  have hI : ∀ z : X 3, ∫⁻ ν, ENNReal.ofReal s * phiE (inner ℝ (ν : X 3) z / s) ∂τ = avgK s z := by
    intro z
    rw [hτ, lintegral_smul_measure, smul_eq_mul]
    have e : ∀ ν : Metric.sphere (0 : X 3) 1, ENNReal.ofReal s * phiE (inner ℝ (ν : X 3) z / s)
        = (fun v : ℝ => ENNReal.ofReal s * phiE (v / s)) |inner ℝ (ν : X 3) z| := by
      intro ν
      show _ = ENNReal.ofReal s * phiE (|inner ℝ (ν : X 3) z| / s)
      rw [← phiE_abs (inner ℝ (ν : X 3) z / s), abs_div, abs_of_pos hs]
    simp_rw [e]
    exact lintegral_sph_three hF z
  have hwp : Measurable fun p : X 3 × X 3 => w (p.1 - p.2) :=
    hw.comp (measurable_fst.sub measurable_snd)
  have hin : Measurable fun q : Metric.sphere (0 : X 3) 1 × (X 3 × X 3) =>
      ENNReal.ofReal s * phiE (inner ℝ (q.1 : X 3) (q.2.1 - q.2.2) / s) :=
    (measurable_phiE.comp (by fun_prop)).const_mul _
  have key := lintegral_mono (μ := τ) fun ν : Metric.sphere (0 : X 3) 1 =>
    GC.ExchangeBound.halfspaces_exact hw ha hex hN hK (ν : X 3) hs
  have hn : ∀ ν : Metric.sphere (0 : X 3) 1, ‖(ν : X 3)‖ = 1 := fun ν => by simp
  simp_rw [hn, one_pow] at key
  rw [lintegral_add_right _ measurable_const, lintegral_const, hτ1, mul_one,
    lintegral_param_swap (c := 2⁻¹) (by simp) hwp hin,
    lintegral_param_swap₂ ha hwp hin] at key
  simp_rw [hI] at key
  exact key

end GCOT
