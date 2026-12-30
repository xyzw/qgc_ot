import GCOT.ExistFermi

/-!
# Convexity and the canonical problems (`thm:existence`, `cor:convex_hull`)
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-- The energy of a component for a general family of costs. -/
noncomputable def Comp.energyE (ħ : ℝ) (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) {n : ℕ} (C : Comp d q s n) : ℝ≥0∞ :=
  ENNReal.ofReal (ħ ^ 2) * C.kinetic + C.ex fun z => c n (pos z)

lemma GC.energyE_eq_tsum (ħ : ℝ) (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) (Γ : GC d q s) : Γ.energyE ħ c = ∑' n, (Γ n).energyE ħ c := by
  unfold GC.energyE Comp.energyE GC.kinetic GC.costE
  rw [tsum_add, ENNReal.tsum_mul_left]

lemma Comp.energyE_smul (ħ : ℝ) (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) (a : ℝ≥0) {n : ℕ} (C : Comp d q s n) :
    (C.smul a).energyE ħ c = a * C.energyE ħ c := by
  unfold Comp.energyE
  rw [Comp.kinetic_smul, Comp.ex_smul]; ring

lemma Comp.energyE_add_le (ħ : ℝ) {c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞} (hc : ∀ n, Measurable (c n)) {n : ℕ} (C C' : Comp d q s n) :
    (C.add C').energyE ħ c ≤ C.energyE ħ c + C'.energyE ħ c := by
  unfold Comp.energyE
  have h1 : Measurable fun z : Fin n → Pt d q => c n (pos z) := (hc n).comp measurable_pos
  rw [Comp.ex_add _ _ h1]
  calc _ ≤ ENNReal.ofReal (ħ ^ 2) * (C.kinetic + C'.kinetic) + ((C.ex fun z => c n (pos z)) + C'.ex fun z => c n (pos z)) := by
        gcongr; exact Comp.kinetic_add_le _ _
    _ = _ := by ring

/-- **The universal functional is convex** (`thm:existence`). -/
theorem universalE_convex (ħ : ℝ) {c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞} (hc : ∀ n, Measurable (c n)) (ρ₁ ρ₂ : Measure (X d)) {a b : ℝ≥0}
    (hab : a + b = 1) : universalE d q s ħ c (a • ρ₁ + b • ρ₂) ≤ a * universalE d q s ħ c ρ₁ + b * universalE d q s ħ c ρ₂ := by
  have key : ∀ Γ₁ Γ₂ : GC d q s, Γ₁.tot = 1 → Γ₁.dens = ρ₁ → Γ₂.tot = 1 → Γ₂.dens = ρ₂ →
      universalE d q s ħ c (a • ρ₁ + b • ρ₂) ≤ a * Γ₁.energyE ħ c + b * Γ₂.energyE ħ c := by
    intro Γ₁ Γ₂ h1 h2 h3 h4
    set Γ : GC d q s := (Γ₁.smul fun _ => a).add (Γ₂.smul fun _ => b) with hΓ
    have t : ∀ (e : ℝ≥0) (Γ : GC d q s), (Γ.smul fun _ => e).tot = e * Γ.tot := fun e Γ => by
      unfold GC.tot GC.smul; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun n => Comp.trace_smul _ _
    have de : ∀ (e : ℝ≥0) (Γ : GC d q s), (Γ.smul fun _ => e).dens = e • Γ.dens := fun e Γ => by
      refine Measure.ext fun A hA => ?_
      unfold GC.dens GC.smul
      rw [Measure.sum_apply _ hA, smul_apply, Measure.sum_apply _ hA]
      simp only [Comp.dens_smul, smul_apply]
      show ∑' n, (e : ℝ≥0∞) * _ = (e : ℝ≥0∞) * _
      rw [ENNReal.tsum_mul_left]
    refine iInf_le_of_le Γ (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
    · rw [hΓ, GC.tot_add, t, t, h1, h3, mul_one, mul_one]; exact_mod_cast hab
    · rw [hΓ, GC.dens_add, de, de, h2, h4]
    · rw [GC.energyE_eq_tsum, GC.energyE_eq_tsum, GC.energyE_eq_tsum, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_le_tsum fun n => (Comp.energyE_add_le ħ hc _ _).trans (le_of_eq ?_)
      show ((Γ₁ n).smul a).energyE ħ c + ((Γ₂ n).smul b).energyE ħ c = _
      rw [Comp.energyE_smul, Comp.energyE_smul]
  have hF : ∀ ρ : Measure (X d), universalE d q s ħ c ρ ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ Γ : GC d q s, Γ.tot = 1 ∧ Γ.dens = ρ ∧
      Γ.energyE ħ c ≤ universalE d q s ħ c ρ + ε := fun ρ hρ ε hε => by
    have h1 := ENNReal.lt_add_right hρ hε.ne'
    nth_rewrite 1 [universalE] at h1
    simp only [iInf_lt_iff] at h1
    obtain ⟨Γ, a1, a2, a3⟩ := h1
    exact ⟨Γ, a1, a2, a3.le⟩
  rcases eq_or_ne a 0 with ha | ha
  · have hb : b = 1 := by rw [ha, zero_add] at hab; exact hab
    subst ha hb; simp
  rcases eq_or_ne b 0 with hb | hb
  · have ha1 : a = 1 := by rw [hb, add_zero] at hab; exact hab
    subst hb ha1; simp
  by_cases f1 : universalE d q s ħ c ρ₁ = ∞
  · rw [f1, ENNReal.mul_top (by exact_mod_cast ha), top_add]; exact le_top
  by_cases f2 : universalE d q s ħ c ρ₂ = ∞
  · rw [f2, ENNReal.mul_top (by exact_mod_cast hb), add_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨Γ₁, a1, a2, a3⟩ := hF ρ₁ f1 ε (by exact_mod_cast hε)
  obtain ⟨Γ₂, b1, b2, b3⟩ := hF ρ₂ f2 ε (by exact_mod_cast hε)
  refine (key Γ₁ Γ₂ a1 a2 b1 b2).trans ?_
  calc _ ≤ a * (universalE d q s ħ c ρ₁ + ε) + b * (universalE d q s ħ c ρ₂ + ε) := by gcongr
    _ = a * universalE d q s ħ c ρ₁ + b * universalE d q s ħ c ρ₂ + ((a + b : ℝ≥0) : ℝ≥0∞) * ε := by push_cast; ring
    _ = _ := by rw [hab, ENNReal.coe_one, one_mul]

/-! ### The canonical problems -/

/-- The canonical functional `F_n^ħ(ρ)`. -/
noncomputable def canonicalE (d q : ℕ) (s : Stat) (ħ : ℝ) (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) (n : ℕ) (ρ : Measure (X d)) : ℝ≥0∞ :=
  ⨅ (C : Comp d q s n) (_ : C.trace = 1) (_ : C.dens = ρ), C.energyE ħ c

/-- **The upper bound in `cor:convex_hull`**: `F(∑ α_n ρ_n) ≤ ∑ α_n F_n(ρ_n)`. -/
theorem universalE_le_tsum (ħ : ℝ) {c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞} {α : ℕ → ℝ≥0} (hα : ∑' n, (α n : ℝ≥0∞) = 1)
    (ρ : ℕ → Measure (X d)) :
    universalE d q s ħ c (Measure.sum fun n => α n • ρ n) ≤ ∑' n, α n * canonicalE d q s ħ c n (ρ n) := by
  by_cases hfin : ∃ n, α n ≠ 0 ∧ canonicalE d q s ħ c n (ρ n) = ∞
  · obtain ⟨n, h1, h2⟩ := hfin
    refine le_trans le_top (le_trans (le_of_eq ?_) (le_tsum (fun n => α n * canonicalE d q s ħ c n (ρ n)) n))
    rw [h2, ENNReal.mul_top (by exact_mod_cast h1)]
  push Not at hfin
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hc : ∀ n, ∃ C : Comp d q s n, C.trace = α n ∧ C.dens = α n • ρ n ∧ C.energyE ħ c ≤ α n * canonicalE d q s ħ c n (ρ n) + α n * ε := by
    intro n
    rcases eq_or_ne (α n) 0 with h0 | h0
    · refine ⟨Comp.zero d q s n, by simp [h0], by simp [h0], ?_⟩
      unfold Comp.energyE
      rw [Comp.kinetic_zero, Comp.ex_zero]; simp
    · have h1 := ENNReal.lt_add_right (hfin n h0) (b := ε) (by exact_mod_cast hε.ne')
      nth_rewrite 1 [canonicalE] at h1
      simp only [iInf_lt_iff] at h1
      obtain ⟨C, a1, a2, a3⟩ := h1
      refine ⟨C.smul (α n), by rw [Comp.trace_smul, a1, mul_one], by rw [Comp.dens_smul, a2], ?_⟩
      rw [Comp.energyE_smul, ← mul_add]
      gcongr
  choose C h1 h2 h3 using hc
  refine iInf_le_of_le C (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
  · unfold GC.tot; rw [← hα]; exact tsum_congr h1
  · unfold GC.dens; congr 1; ext1 n; exact h2 n
  · refine (le_of_eq (GC.energyE_eq_tsum ħ c (C : GC d q s))).trans ((tsum_le_tsum h3).trans (le_of_eq ?_))
    rw [tsum_add, ENNReal.tsum_mul_right, hα, one_mul]

lemma eq_of_tsum_eq {a b : ℕ → ℝ≥0∞} (hab : ∀ n, a n ≤ b n) (h : ∑' n, b n ≤ ∑' n, a n) (hfin : ∑' n, b n ≠ ∞) (n : ℕ) : a n = b n := by
  have ha : ∑' n, a n ≠ ∞ := ne_top_of_le_ne_top hfin (tsum_le_tsum hab)
  have h1 : ∑' n, (b n - a n) = 0 := by
    rw [ENNReal.tsum_sub ha hab]; exact tsub_eq_zero_of_le h
  exact le_antisymm (hab n) (tsub_eq_zero_iff_le.1 (tsum_eq_zero_iff.1 h1 n))

/-- **The canonical decomposition of the minimizers** (`cor:convex_hull`). If `Γ` is a minimizer for `F(ρ) < ∞`, then
`F(ρ) = ∑ α_n F_n(ρ_n)` with `α_n = tr Γ_n` and `ρ_n = ρ_{Γ_n} / α_n`, this is the minimum over all the decompositions
`ρ = ∑ α_n ρ_n`, and `Γ_n / α_n` is a minimizer for `F_n(ρ_n)`. -/
theorem convex_hull {ħ : ℝ} {c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞} {ρ : Measure (X d)} (hF : universalE d q s ħ c ρ ≠ ∞)
    {Γ : GC d q s} (ht : Γ.tot = 1) (hd : Γ.dens = ρ) (hmin : Γ.energyE ħ c = universalE d q s ħ c ρ) :
    let α : ℕ → ℝ≥0 := fun n => (Γ n).trace.toNNReal
    let ρn : ℕ → Measure (X d) := fun n => (α n)⁻¹ • (Γ n).dens
    ((∑' n, (α n : ℝ≥0∞) = 1) ∧ (Measure.sum fun n => α n • ρn n) = ρ ∧ ∀ n, α n ≠ 0 → ρn n univ = n) ∧
    universalE d q s ħ c ρ = ∑' n, α n * canonicalE d q s ħ c n (ρn n) ∧
    (∀ (β : ℕ → ℝ≥0) (σ : ℕ → Measure (X d)), ∑' n, (β n : ℝ≥0∞) = 1 → (Measure.sum fun n => β n • σ n) = ρ →
      ∑' n, α n * canonicalE d q s ħ c n (ρn n) ≤ ∑' n, β n * canonicalE d q s ħ c n (σ n)) ∧
    ∀ n, α n ≠ 0 → ((Γ n).smul (α n)⁻¹).trace = 1 ∧ ((Γ n).smul (α n)⁻¹).dens = ρn n ∧
      ((Γ n).smul (α n)⁻¹).energyE ħ c = canonicalE d q s ħ c n (ρn n) := by
  intro α ρn
  have hα : ∀ n, (α n : ℝ≥0∞) = (Γ n).trace := fun n => ENNReal.coe_toNNReal (Γ n).trace_ne_top
  have h1 : ∑' n, (α n : ℝ≥0∞) = 1 := by rw [← ht]; exact tsum_congr hα
  have hds : ∀ n, α n • ρn n = (Γ n).dens := fun n => by
    by_cases h0 : α n = 0
    · have h2 : (Γ n).dens = 0 := by
        rw [← Measure.measure_univ_eq_zero, Comp.dens_univ, ← hα, h0]; simp
      rw [h0, h2, zero_smul]
    · show α n • (α n)⁻¹ • (Γ n).dens = _
      rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
  have h2 : (Measure.sum fun n => α n • ρn n) = ρ := by rw [← hd]; unfold GC.dens; congr 1; ext1 n; exact hds n
  have htr : ∀ n, α n ≠ 0 → ((Γ n).smul (α n)⁻¹).trace = 1 := fun n h0 => by
    rw [Comp.trace_smul, ← hα, ← ENNReal.coe_mul, inv_mul_cancel₀ h0, ENNReal.coe_one]
  have hdn : ∀ n, ((Γ n).smul (α n)⁻¹).dens = ρn n := fun n => Comp.dens_smul _ _
  have hle : ∀ n, α n * canonicalE d q s ħ c n (ρn n) ≤ (Γ n).energyE ħ c := fun n => by
    by_cases h0 : α n = 0
    · rw [h0, ENNReal.coe_zero, zero_mul]; exact zero_le
    · calc _ ≤ α n * ((Γ n).smul (α n)⁻¹).energyE ħ c := by
            gcongr
            exact iInf_le_of_le _ (iInf_le_of_le (htr n h0) (iInf_le_of_le (hdn n) le_rfl))
        _ = _ := by rw [Comp.energyE_smul, ← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ h0, ENNReal.coe_one, one_mul]
  have hup : universalE d q s ħ c ρ ≤ ∑' n, α n * canonicalE d q s ħ c n (ρn n) := by
    have := universalE_le_tsum (d := d) (q := q) (s := s) ħ (c := c) h1 ρn
    rwa [h2] at this
  have hsum : ∑' n, (Γ n).energyE ħ c = universalE d q s ħ c ρ := by rw [← hmin, GC.energyE_eq_tsum]
  have heq := eq_of_tsum_eq hle (hsum.le.trans hup) (by rw [hsum]; exact hF)
  have hFeq : universalE d q s ħ c ρ = ∑' n, α n * canonicalE d q s ħ c n (ρn n) := by rw [← hsum]; exact (tsum_congr heq).symm
  refine ⟨⟨h1, h2, fun n h0 => ?_⟩, hFeq, fun β σ hβ hσ => ?_, fun n h0 => ⟨htr n h0, hdn n, ?_⟩⟩
  · rw [← hdn, Comp.dens_univ, htr n h0, mul_one]
  · rw [← hFeq, ← hσ]; exact universalE_le_tsum ħ hβ σ
  · rw [Comp.energyE_smul, ← heq n, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ h0, ENNReal.coe_one, one_mul]

/-- For the pairwise costs, the minimizers of `thm:existence` are minimizers in the sense of `GC.IsMinimizer`. -/
theorem isMinimizer_of_universalF {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)} (hρ : ρ univ ≠ ∞) (hF : GC.universalF d q s ħ w ρ ≠ ∞)
    {Γ : GC d q s} (ht : Γ.tot = 1) (hd : Γ.dens = ρ) (hE : Γ.energyE ħ (pairC w) = universalE d q s ħ (pairC w) ρ) : Γ.IsMinimizer ħ w where
  tot_eq := ht
  dens_fin := by rw [hd]; exact hρ
  energy_fin := by rw [← GC.energyE_pairC, hE]; exact hF
  min Γ' h1 h2 := by
    rw [← GC.energyE_pairC, hE]
    exact iInf_le_of_le Γ' (iInf_le_of_le h1 (iInf_le_of_le (h2.trans hd) le_rfl))

/-- A pairwise cost which is bounded from below by a positive constant close to the origin is super-stable. This covers the Coulomb and
Riesz costs. -/
theorem superStable_pairC {w : X d → ℝ≥0∞} (hwe : ∀ x, w (-x) = w x) {r : ℝ} (hr : 0 < r) {δ : ℝ≥0∞} (hδ0 : δ ≠ 0)
    (hδ : ∀ x, ‖x‖ < r → δ ≤ w x) : SuperStable (pairC w) := by
  classical
  intro R
  -- the scale of the cells
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (d : ℝ) * (1 / 2 : ℝ) ^ j < r := by
    have h1 : Tendsto (fun j : ℕ => (d : ℝ) * (1 / 2 : ℝ) ^ j) atTop (𝓝 (d * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at h1
    exact ((tendsto_order.1 h1).2 r hr).exists
  have hcell : ∀ x y : X d, cellOf (eB d) j x = cellOf (eB d) j y → ‖x - y‖ < r := by
    intro x y hxy
    have h1 := (sub_mem_cells (eB d) j (x := y) (h := x - y) (by rw [add_sub_cancel]; exact hxy)).1
    refine lt_of_le_of_lt ?_ hj
    calc ‖x - y‖ ≤ ∑ c, ‖(x - y) c‖ := by
          have := (eB d).sum_repr (x - y)
          conv_lhs => rw [← this]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
          rw [eB_repr, eB_apply, norm_smul]; simp
      _ ≤ ∑ _c : Fin d, (1 / 2 : ℝ) ^ j := Finset.sum_le_sum fun c _ => by have := h1 c; rwa [eB_repr] at this
      _ = _ := by simp
  obtain ⟨S, hS⟩ := exists_cellU (d := d) j R
  set δ' := min δ 1 with hδ'
  have hδ'0 : δ' ≠ 0 := (lt_min (pos_iff_ne_zero.2 hδ0) one_pos).ne'
  have hδ't : δ' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hSt : 2 * ((S.card : ℝ≥0∞) + 1) ≠ ∞ := by finiteness
  have hS0 : 2 * ((S.card : ℝ≥0∞) + 1) ≠ 0 := by positivity
  refine ⟨δ' / (2 * (S.card + 1)), ENNReal.div_ne_zero.2 ⟨hδ'0, hSt⟩, ENNReal.div_ne_top hδ't hS0, δ', hδ't, 0, fun n _ x => ?_⟩
  let e : (Fin d → ℤ) → Fin n → ℝ≥0∞ := fun P i => if cellOf (eB d) j (x i) = P then 1 else 0
  have he : ∀ i, ∑ P ∈ S, e P i ≤ 1 := fun i => by
    show ∑ P ∈ S, (if cellOf (eB d) j (x i) = P then (1 : ℝ≥0∞) else 0) ≤ 1
    rw [Finset.sum_ite_eq]; split_ifs <;> simp
  have hN : ∑ i, (Metric.ball (0 : X d) R).indicator (1 : X d → ℝ≥0∞) (x i) ≤ ∑ P ∈ S, ∑ i, e P i := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hx : x i ∈ Metric.ball (0 : X d) R
    · obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.1 (hS hx)
      rw [indicator_of_mem hx]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun P => e P i) (fun _ _ => zero_le) hP)
      show _ = if cellOf (eB d) j (x i) = P then (1 : ℝ≥0∞) else 0
      rw [ite_eq_left (show cellOf (eB d) j (x i) = P from hxP)]; rfl
    · rw [indicator_of_notMem hx]; exact zero_le
  have hsq : (∑ P ∈ S, ∑ i, e P i) ^ 2 ≤ S.card * ∑ P ∈ S, (∑ i, e P i) ^ 2 := by
    have h := ENNReal.rpow_sum_le_const_mul_sum_rpow S (fun P => ∑ i, e P i) (p := 2) (by norm_num)
    simp only [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h
    exact h
  have hpair : δ' * ∑ P ∈ S, (∑ i, e P i) ^ 2 ≤ δ' * n + 2 * pairC w n x := by
    have h2 : 2 * pairC w n x = ∑ i, ∑ k ∈ Finset.univ.erase i, w (x i - x k) := by
      have := Comp.two_mul_sum_Ioi hwe (withSpin (fun _ => (0 : Fin 1)) x)
      exact this
    have h3 : ∀ P, (∑ i, e P i) ^ 2 = ∑ i, e P i * e P i + ∑ i, ∑ k ∈ Finset.univ.erase i, e P i * e P k := fun P => by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hee : ∀ P i, e P i * e P i = e P i := fun P i => by
      show (if _ then (1 : ℝ≥0∞) else 0) * (if _ then 1 else 0) = if _ then 1 else 0
      split_ifs <;> simp
    simp only [h3, hee]
    rw [Finset.sum_add_distrib, mul_add]
    refine add_le_add ?_ ?_
    · gcongr
      rw [Finset.sum_comm]
      exact (Finset.sum_le_sum fun i _ => he i).trans (by simp)
    · rw [h2, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hik : cellOf (eB d) j (x i) = cellOf (eB d) j (x k)
      · have h4 : δ' ≤ w (x i - x k) := (min_le_left _ _).trans (hδ _ (hcell _ _ hik))
        refine le_trans ?_ (mul_le_of_le_one_right zero_le (he i) |>.trans h4)
        gcongr with P hP
        exact mul_le_of_le_one_right zero_le (by show (if _ then (1 : ℝ≥0∞) else 0) ≤ 1; split_ifs <;> simp)
      · rw [Finset.sum_eq_zero, mul_zero]
        · exact zero_le
        · intro P _
          show (if _ then (1 : ℝ≥0∞) else 0) * (if _ then 1 else 0) = 0
          split_ifs with a b
          · exact absurd (a.trans b.symm) hik
          all_goals simp
  rw [ENNReal.div_eq_inv_mul]
  have hfin : δ' * (∑ i, (Metric.ball (0 : X d) R).indicator (1 : X d → ℝ≥0∞) (x i)) ^ 2 ≤ 2 * (S.card + 1) * (pairC w n x + δ' * n) := by
    calc _ ≤ δ' * (∑ P ∈ S, ∑ i, e P i) ^ 2 := by gcongr
      _ ≤ δ' * (S.card * ∑ P ∈ S, (∑ i, e P i) ^ 2) := by gcongr
      _ = S.card * (δ' * ∑ P ∈ S, (∑ i, e P i) ^ 2) := by ring
      _ ≤ S.card * (δ' * n + 2 * pairC w n x) := by gcongr
      _ ≤ (S.card + 1) * (2 * (δ' * n) + 2 * pairC w n x) := by
          refine mul_le_mul' le_self_add (add_le_add_left ?_ _)
          rw [two_mul]; exact le_self_add
      _ = _ := by ring
  calc _ = (2 * ((S.card : ℝ≥0∞) + 1))⁻¹ * (δ' * (∑ i, (Metric.ball (0 : X d) R).indicator (1 : X d → ℝ≥0∞) (x i)) ^ 2) := by rw [mul_assoc]
    _ ≤ (2 * ((S.card : ℝ≥0∞) + 1))⁻¹ * (2 * (S.card + 1) * (pairC w n x + δ' * n)) := by gcongr
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hS0 hSt, one_mul]

end GCOT
