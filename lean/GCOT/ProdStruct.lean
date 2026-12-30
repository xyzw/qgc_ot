import GCOT.ExcPointwise
import GCOT.Nodes
import GCOT.Pauli

/-!
# The product structure where the excess vanishes

If `Θ_Γ = 0` almost everywhere on the connected open set `B`, then for almost all the values `y` of the other variables,
`ψ_n(x, y) = √ρ(x) g(y)` for almost every `x ∈ B` (`GC.prod_structure`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-! ### Proportionality for functions of one variable -/

/-- The position of the only particle. -/
def posOne (z : Fin 1 → Pt d 1) : X d := (z 0).1

lemma measurePreserving_posOne : MeasurePreserving (posOne (d := d)) (confMeas d 1 (Fin 1)) volume := by
  have h1 := measurePreserving_funUnique (ptMeas d 1) (Fin 1)
  have h2 : MeasurePreserving (Prod.fst : Pt d 1 → X d) (ptMeas d 1) volume := by
    refine ⟨measurable_fst, ?_⟩
    show ((volume : Measure (X d)).prod Measure.count).map Prod.fst = volume
    rw [Measure.map_fst_prod]; simp
  exact h2.comp h1

lemma posOne_act (c : Fin d) (t : ℝ) (z : Fin 1 → Pt d 1) (i : Fin 1) :
    posOne ((partFlow d 1 (Fin 1) i (coord c)).act t z) = (trFlow d (coord c)).act t (posOne z) := by
  show (moveOne i (t • coord c) z 0).1 = (z 0).1 + t • coord c
  rw [moveOne_apply, Subsingleton.elim i 0, ite_eq_left rfl]
  rfl

theorem proportional_X {f v : X d → ℝ} (hf : ∀ c, (trFlow d (coord c)).Reg f) (hv : ∀ c, (trFlow d (coord c)).Reg v)
    {O : Set (X d)} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hv0 : ∀ x ∈ O, ∃ r > 0, ∃ δ > 0, ∀ᵐ y, y ∈ Metric.ball x r → δ < v y)
    (hfv : ∀ c, ∀ᵐ x, x ∈ O → v x * (trFlow d (coord c)).deriv f x = f x * (trFlow d (coord c)).deriv v x) :
    ∃ a, ∀ᵐ x, x ∈ O → f x = a * v x := by
  have he := measurePreserving_posOne (d := d)
  have hF : ∀ i c, (partFlow d 1 (Fin 1) i (coord c)).Reg (f ∘ posOne) ∧ ∀ᵐ z ∂(confMeas d 1 (Fin 1)),
      (partFlow d 1 (Fin 1) i (coord c)).deriv (f ∘ posOne) z = (trFlow d (coord c)).deriv f (posOne z) := fun i c =>
    Flow.Reg.comp_mp he (fun t z => posOne_act c t z i) (hf c)
  have hV : ∀ i c, (partFlow d 1 (Fin 1) i (coord c)).Reg (v ∘ posOne) ∧ ∀ᵐ z ∂(confMeas d 1 (Fin 1)),
      (partFlow d 1 (Fin 1) i (coord c)).deriv (v ∘ posOne) z = (trFlow d (coord c)).deriv v (posOne z) := fun i c =>
    Flow.Reg.comp_mp he (fun t z => posOne_act c t z i) (hv c)
  set O' : Set (Fin 1 → X d) := (fun x => x 0) ⁻¹' O with hO'
  have hO'o : IsOpen O' := hO.preimage (continuous_apply 0)
  have hO'c : IsPreconnected O' := by
    have : O' = (fun x : X d => fun _ : Fin 1 => x) '' O := by
      ext x; constructor
      · intro hx; exact ⟨x 0, hx, by ext1 j; rw [Subsingleton.elim j 0]⟩
      · rintro ⟨y, hy, rfl⟩; exact hy
    rw [this]
    exact hOc.image _ (by fun_prop)
  set σ : Fin 1 → Fin 1 := fun _ => 0
  have hpr := volume_preserving_funUnique (Fin 1) (X d)
  obtain ⟨a, ha⟩ := proportional' (f := f ∘ posOne) (v := v ∘ posOne) (fun i c => (hF i c).1) (fun i c => (hV i c).1)
    (σ := σ) hO'o hO'c (fun x hx => by
      obtain ⟨r, hr, δ, hδ, h1⟩ := hv0 (x 0) hx
      refine ⟨r, hr, δ, hδ, ?_⟩
      have h2 := hpr.quasiMeasurePreserving.ae h1
      filter_upwards [h2] with y hy hyr
      exact hy (lt_of_le_of_lt (dist_le_pi_dist y x 0) hyr)) (fun i c => by
      filter_upwards [(hF i c).2, (hV i c).2, he.quasiMeasurePreserving.ae (hfv c)] with z a1 a2 a3 hz
      show v (posOne z) * _ = f (posOne z) * _
      rw [show pd i c (f ∘ posOne) z = _ from a1, show pd i c (v ∘ posOne) z = _ from a2]
      exact a3 hz.2)
  refine ⟨a, ?_⟩
  have h3 := (hpr.symm (MeasurableEquiv.funUnique (Fin 1) (X d))).quasiMeasurePreserving.ae ha
  filter_upwards [h3] with x hx hxO
  exact hx hxO

/-- The same for complex-valued functions. -/
theorem proportional_XC {f : X d → ℂ} {v : X d → ℝ} (hf : ∀ c, (trFlow d (coord c)).Reg f)
    (hv : ∀ c, (trFlow d (coord c)).Reg v) {O : Set (X d)} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hv0 : ∀ x ∈ O, ∃ r > 0, ∃ δ > 0, ∀ᵐ y, y ∈ Metric.ball x r → δ < v y)
    (hfv : ∀ c, ∀ᵐ x, x ∈ O → (v x : ℂ) * (trFlow d (coord c)).deriv f x = (((trFlow d (coord c)).deriv v x : ℝ) : ℂ) * f x) :
    ∃ a : ℂ, ∀ᵐ x, x ∈ O → f x = v x * a := by
  have key : ∀ L : ℂ →L[ℝ] ℝ, ∃ a : ℝ, ∀ᵐ x, x ∈ O → L (f x) = a * v x := by
    intro L
    have hr : ∀ c, (trFlow d (coord c)).Reg (L ∘ f) := fun c =>
      (hf c).comp L.continuous.measurable (S := univ) (fun _ => mem_univ _) (mem_univ _) (map_zero L)
        (L.lipschitzWith.lipschitzOnWith)
    refine proportional_X hr hv hO hOc hv0 fun c => ?_
    filter_upwards [hfv c, Flow.deriv_comp (S := univ) (hf c) (fun _ => mem_univ _) (hr c)] with x a1 a2 hx
    rw [a2 L L.hasFDerivAt.hasFDerivWithinAt]
    have h1 := congrArg L (a1 hx)
    rw [← Complex.real_smul, ← Complex.real_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    rw [h1, mul_comm]; rfl
  obtain ⟨a, ha⟩ := key Complex.reCLM
  obtain ⟨b, hb⟩ := key Complex.imCLM
  refine ⟨⟨a, b⟩, ?_⟩
  filter_upwards [ha, hb] with x h1 h2 hx
  have h1 := h1 hx
  have h2 := h2 hx
  rw [Complex.reCLM_apply] at h1
  rw [Complex.imCLM_apply] at h2
  refine Complex.ext ?_ ?_
  · simp [h1, mul_comm]
  · simp [h2, mul_comm]

/-! ### The product structure -/

lemma ae_zero_on {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ] {D : P × X d → ℝ≥0∞} (hD : Measurable D)
    {B : Set (X d)} (hB : MeasurableSet B) (h : ∀ᵐ x, x ∈ B → ∫⁻ p, D (p, x) ∂μ = 0) :
    ∀ᵐ z ∂(μ.prod volume), z.2 ∈ B → D z = 0 := by
  have hm : Measurable fun z : P × X d => B.indicator (1 : X d → ℝ≥0∞) z.2 * D z :=
    ((measurable_one.indicator hB).comp measurable_snd).fun_mul hD
  have h3 : ∫⁻ z, B.indicator (1 : X d → ℝ≥0∞) z.2 * D z ∂(μ.prod volume) = 0 := by
    rw [lintegral_prod_symm' _ hm, lintegral_eq_zero_iff hm.lintegral_prod_left']
    filter_upwards [h] with x hx
    show ∫⁻ p, B.indicator (1 : X d → ℝ≥0∞) x * D (p, x) ∂μ = 0
    have hDx : Measurable fun p => D (p, x) := hD.comp measurable_prodMk_right
    rw [lintegral_const_mul _ hDx]
    by_cases hxB : x ∈ B
    · rw [hx hxB, mul_zero]
    · rw [indicator_of_notMem hxB, zero_mul]
  rw [lintegral_eq_zero_iff hm] at h3
  filter_upwards [h3] with z hz hzB
  have hz' : B.indicator (1 : X d → ℝ≥0∞) z.2 * D z = 0 := hz
  rw [indicator_of_mem hzB] at hz'
  simpa using hz'

/-- As a function of the position of the particle `i` in `B`, `Ψ` is proportional to `r`, for almost all the values of
the other variables. -/
def PS {Ω : Type} [MeasurableSpace Ω] {m : ℕ} (μ : Measure Ω) (i : Fin (m + 1)) (r : X d → ℝ) (B : Set (X d))
    (Ψ : Ω × (Fin (m + 1) → Pt d q) → ℂ) : Prop :=
  ∀ᵐ y ∂(restM d q m μ), ∃ g : ℂ, ∀ᵐ x, x ∈ B → Ψ (ins i (y, x)) = r x * g

variable (Γ : GC d q s)

lemma neZero_volume : (volume : Measure (X d)) ≠ 0 := NeZero.ne _

theorem GC.prod_structure (hk : Γ.kinetic ≠ ∞) (hd : Γ.dens univ ≠ ∞) {B : Set (X d)} (hB : IsOpen B)
    (hBc : IsPreconnected B)
    (hr0 : ∀ x ∈ B, ∃ r > 0, ∃ δ > 0, ∀ᵐ y, y ∈ Metric.ball x r → δ < Γ.sqrtD y)
    (hθ : ∀ᵐ x, x ∈ B → Γ.theta x = 0) (m : ℕ) (i : Fin (m + 1)) :
    PS (Γ (m + 1)).μ i Γ.sqrtD B (Γ (m + 1)).ψ := by
  have hpos : ∀ᵐ x, x ∈ B → 0 < Γ.sqrtD x := by
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun x hx => ?_
    have hxO : x ∈ B := by by_contra h2; exact hx fun h3 => absurd h3 h2
    obtain ⟨r, hr, δ, hδ, h1⟩ := hr0 x hxO
    refine ⟨{y | ¬ (y ∈ B → 0 < Γ.sqrtD y)} ∩ Metric.ball x r,
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr), ?_⟩
    refine measure_mono_null ?_ (ae_iff.1 h1)
    rintro y ⟨hy, hy'⟩ h2
    exact hy fun _ => hδ.trans (h2 hy')
  -- the derivative of `V` in `B`
  have h1 : ∀ c, ∀ᵐ p ∂Γ.obM, ∀ᵐ x, x ∈ B → (Γ.sqrtD x : ℂ) * (Γ.obF c).deriv Γ.obV (p, x)
      = (((trFlow d (coord c)).deriv Γ.sqrtD x : ℝ) : ℂ) * Γ.obV (p, x) := by
    intro c
    have m1 := Flow.measurable_deriv (τ := Γ.obF c) Γ.obV
    have m2 := Flow.measurable_deriv (τ := trFlow d (coord c)) Γ.sqrtD
    have m3 : Measurable (Γ.logD c) := m2.div Γ.measurable_sqrtD
    have hm : Measurable fun z : Γ.Ob × X d => ‖(Γ.obF c).deriv Γ.obV z - Γ.logD c z.2 • Γ.obV z‖ₑ ^ 2 :=
      (m1.sub ((m3.comp measurable_snd).smul Γ.measurable_obV)).eNorm.pow_const 2
    have h2 : ∀ᵐ z ∂(Γ.obM.prod volume), z.2 ∈ B →
        ‖(Γ.obF c).deriv Γ.obV z - Γ.logD c z.2 • Γ.obV z‖ₑ ^ 2 = 0 := by
      refine ae_zero_on Γ.obM hm hB.measurableSet ?_
      filter_upwards [hθ] with x hx hxB
      have := hx hxB
      unfold GC.theta at this
      exact Finset.sum_eq_zero_iff.1 this c (Finset.mem_univ _)
    filter_upwards [Measure.ae_ae_of_ae_prod h2] with p hp
    filter_upwards [hp, hpos] with x a1 a2 hx
    have h3 := a1 hx
    have h4 : (Γ.obF c).deriv Γ.obV (p, x) = Γ.logD c x • Γ.obV (p, x) :=
      sub_eq_zero.1 (eNorm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h3))
    rw [h4, Complex.real_smul, ← mul_assoc]
    congr 1
    unfold GC.logD
    have h5 := (a2 hx).ne'
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  -- the slices
  have h2 : ∀ᵐ p ∂Γ.obM, ∃ g : ℂ, ∀ᵐ x, x ∈ B → Γ.obV (p, x) = Γ.sqrtD x * g := by
    filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 fun c => (Γ.reg_ob hk hd c).slice Γ.obM] with p a1 a2
    refine proportional_XC (fun c => (a2 c).1) (Γ.reg_sqrtD hk hd) hB hBc hr0 fun c => ?_
    filter_upwards [a1 c, (a2 c).2] with x b1 b2 hx
    rw [← b2]; exact b1 hx
  -- the component
  have h3 : ∀ᵐ z ∂(Γ.obM.prod (volume : Measure (X d))), ∃ g : ℂ, ∀ᵐ x, x ∈ B → Γ.obV (z.1, x) = Γ.sqrtD x * g :=
    Measure.quasiMeasurePreserving_fst.ae h2
  have h4 := (ae_sigma_prod (fun a : PIdx => restM d q a.1 (Γ (a.1 + 1)).μ) (volume : Measure (X d))).1 h3 ⟨m, i⟩
  filter_upwards [Measure.ae_ae_of_ae_prod h4] with y hy
  have : (ae (volume : Measure (X d))).NeBot := ae_neBot.2 neZero_volume
  obtain ⟨_, hx⟩ := hy.exists
  exact hx

end GCOT
