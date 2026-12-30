import GCOT.ExcUpper

/-!
# Minimizers in an external potential: the variational inequality

`GC.IsPotMin ħ w v Γ` says that `Γ` minimizes `E_ħ(Γ) + ∫ v ρ_Γ` among all the states, without any constraint on the
density. Removing particles at the rate `t a(xᵢ)²` gives, at first order in `t`,
`ħ² ∑ₙ ∑ᵢ ‖∇ᵢ(a ψₙ)‖² + ∬ a(x)² w(x-y) ρ⁽²⁾ + ∫ a² v ρ ≤ ħ² ∫ |∇a|² ρ` (`GC.IsPotMin.remove`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-- The positive part of the potential. -/
noncomputable def posV (v : X d → ℝ) (x : X d) : ℝ≥0∞ := ENNReal.ofReal (v x)
/-- The negative part of the potential. -/
noncomputable def negV (v : X d → ℝ) (x : X d) : ℝ≥0∞ := ENNReal.ofReal (-v x)

lemma measurable_posV {v : X d → ℝ} (hv : Measurable v) : Measurable (posV v) := hv.ennreal_ofReal
lemma measurable_negV {v : X d → ℝ} (hv : Measurable v) : Measurable (negV v) := hv.neg.ennreal_ofReal

/-- `Γ` minimizes `E_ħ(Γ) + ∫ v ρ_Γ` among all the grand-canonical states of finite kinetic energy such that
`∫ |v| ρ_Γ < ∞`, without any constraint on the density. The inequality between the energies is written without
differences. -/
structure GC.IsPotMin (ħ : ℝ) (w : X d → ℝ≥0∞) (v : X d → ℝ) (Γ : GC d q s) : Prop where
  tot_eq : Γ.tot = 1
  dens_fin : Γ.dens univ ≠ ∞
  kin_fin : Γ.kinetic ≠ ∞
  pot_fin : ∫⁻ x, ‖v x‖ₑ ∂Γ.dens ≠ ∞
  min : ∀ Γ' : GC d q s, Γ'.tot = 1 → Γ'.dens univ ≠ ∞ → Γ'.kinetic ≠ ∞ → ∫⁻ x, ‖v x‖ₑ ∂Γ'.dens ≠ ∞ →
    Γ.energy ħ w + ∫⁻ x, posV v x ∂Γ.dens + ∫⁻ x, negV v x ∂Γ'.dens
      ≤ Γ'.energy ħ w + ∫⁻ x, posV v x ∂Γ'.dens + ∫⁻ x, negV v x ∂Γ.dens

/-- The vacuum. -/
noncomputable def vacC (d q : ℕ) (s : Stat) : Comp d q s 0 where
  Ω := Unit
  mΩ := inferInstance
  μ := Measure.dirac ()
  sf := inferInstance
  ψ := fun _ => 1
  meas := measurable_const
  fin := by
    have h : confMeas d q (Fin 0) univ = 1 := Measure.pi_empty_univ _
    unfold mass
    rw [lintegral_const, ← univ_prod_univ, Measure.prod_prod, h]
    simp
  symm := fun π p z => by rw [Subsingleton.elim π 1]; cases s <;> simp [Stat.sgn]

lemma vacC_trace : (vacC d q s).trace = 1 := by
  have h : confMeas d q (Fin 0) univ = 1 := Measure.pi_empty_univ _
  unfold Comp.trace mass
  show ∫⁻ z, ‖(1 : ℂ)‖ₑ ^ 2 ∂((Measure.dirac ()).prod (confMeas d q (Fin 0))) = 1
  rw [lintegral_const, ← univ_prod_univ, Measure.prod_prod, h]
  simp

section pot

variable {ħ : ℝ} {w : X d → ℝ≥0∞} {v : X d → ℝ} {Γ : GC d q s}

lemma GC.IsPotMin.posV_fin (h : Γ.IsPotMin ħ w v) : ∫⁻ x, posV v x ∂Γ.dens ≠ ∞ :=
  ne_top_of_le_ne_top h.pot_fin (lintegral_mono fun x => by
    unfold posV; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))

lemma GC.IsPotMin.negV_fin (h : Γ.IsPotMin ħ w v) : ∫⁻ x, negV v x ∂Γ.dens ≠ ∞ :=
  ne_top_of_le_ne_top h.pot_fin (lintegral_mono fun x => by
    unfold negV; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _))

/-- The energy of the minimizer is finite, by comparison with the vacuum. -/
lemma GC.IsPotMin.energy_fin (h : Γ.IsPotMin ħ w v) : Γ.energy ħ w ≠ ∞ := by
  have hd : (GC.single 0 (vacC d q s)).dens = 0 := by rw [GC.dens_single]; unfold Comp.dens; simp
  have he : (vacC d q s).energy ħ w = 0 := by
    unfold Comp.energy Comp.kinetic Comp.cost kin Comp.ex expect; simp
  have hk : (GC.single 0 (vacC d q s)).kinetic = 0 := by
    unfold GC.kinetic
    refine tsum_eq_zero_iff.2 fun n => ?_
    by_cases hn : n = 0
    · subst hn; rw [GC.single_same]; unfold Comp.kinetic kin; simp
    · rw [GC.single_ne hn]; simp
  have key := h.min (GC.single 0 (vacC d q s)) (by rw [GC.tot_single, vacC_trace]) (by rw [hd]; simp) (by rw [hk]; simp)
    (by rw [hd]; simp)
  rw [hd, GC.energy_single, he] at key
  simp only [lintegral_zero_measure, add_zero, zero_add] at key
  exact ne_top_of_le_ne_top (h.negV_fin) (le_self_add.trans key)

/-- Replacing one component by a finite family of components of the same total mass. -/
theorem GC.IsPotMin.replace_one (hħ : ħ ≠ 0) (hw : Measurable w) (h : Γ.IsPotMin ħ w v) (n : ℕ)
    {A : Type*} [Fintype A] (m : A → ℕ) (C : (a : A) → Comp d q s (m a)) (htr : ∑ a, (C a).trace = (Γ n).trace)
    (hpot : ∀ a, ∫⁻ x, ‖v x‖ₑ ∂(C a).dens ≠ ∞) :
    (Γ n).energy ħ w + ∫⁻ x, posV v x ∂(Γ n).dens + ∑ a, ∫⁻ x, negV v x ∂(C a).dens
      ≤ ∑ a, (C a).energy ħ w + ∑ a, ∫⁻ x, posV v x ∂(C a).dens + ∫⁻ x, negV v x ∂(Γ n).dens := by
  classical
  rcases eq_or_ne (∑ a, (C a).energy ħ w) ∞ with htop | htop
  · rw [htop, top_add, top_add]; exact le_top
  obtain ⟨R, h1, h2, h3⟩ := GC.exists_finite_sum ħ hw Finset.univ m C
  set c : ℕ → ℝ≥0 := fun k => if k = n then 0 else 1 with hc
  set e : ℕ → ℝ≥0 := fun k => if k = n then 1 else 0 with he
  have hce : ∀ k, (c k : ℝ≥0∞) + e k = 1 := fun k => by
    simp only [hc, he]; split_ifs <;> simp
  have hsum : ∀ g : ℕ → ℝ≥0∞, ∑' k, g k = ∑' k, (c k : ℝ≥0∞) * g k + g n := by
    intro g
    have e1 : g n = ∑' k, (e k : ℝ≥0∞) * g k := by
      rw [tsum_eq_single n fun k hk => by simp [he, hk]]; simp [he]
    rw [e1, ← tsum_add]
    refine tsum_congr fun k => ?_
    rw [← add_mul, hce, one_mul]
  set D := Γ.smul c with hD
  have a1 : Γ.tot = D.tot + (Γ n).trace := by
    unfold GC.tot
    rw [hsum fun k => (Γ k).trace]
    congr 1
    exact tsum_congr fun k => (Comp.trace_smul _ _).symm
  have a2 : ∀ φ : X d → ℝ≥0∞, ∫⁻ x, φ x ∂Γ.dens = ∫⁻ x, φ x ∂D.dens + ∫⁻ x, φ x ∂(Γ n).dens := by
    intro φ
    rw [GC.lintegral_dens, GC.lintegral_dens, hsum fun k => ∫⁻ x, φ x ∂(Γ k).dens]
    congr 1
    refine tsum_congr fun k => ?_
    have : (D k).dens = c k • (Γ k).dens := Comp.dens_smul _ _
    rw [this, lintegral_smul_measure]; rfl
  have a3 : Γ.energy ħ w = D.energy ħ w + (Γ n).energy ħ w := by
    rw [GC.energy_eq_tsum, GC.energy_eq_tsum, hsum fun k => (Γ k).energy ħ w]
    congr 1
    exact tsum_congr fun k => (Comp.energy_smul ħ w _ _).symm
  have b2 : ∀ φ : X d → ℝ≥0∞, ∫⁻ x, φ x ∂(D.add R).dens = ∫⁻ x, φ x ∂D.dens + ∑ a, ∫⁻ x, φ x ∂(C a).dens := by
    intro φ
    rw [GC.dens_add, lintegral_add_measure, h2, lintegral_finsetSum_measure]
  have hEf := h.energy_fin
  have hDe : D.energy ħ w ≠ ∞ := ne_top_of_le_ne_top hEf (by rw [a3]; exact le_self_add)
  have hDR : (D.add R).energy ħ w ≤ D.energy ħ w + ∑ a, (C a).energy ħ w :=
    (GC.energy_add_le ħ hw _ _).trans (add_le_add le_rfl h3)
  have hE0 : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hkin : (D.add R).kinetic ≠ ∞ := by
    intro hkt
    refine (hDR.trans_lt (ENNReal.add_lt_top.2 ⟨hDe.lt_top, htop.lt_top⟩)).ne ?_
    unfold GC.energy; rw [hkt, ENNReal.mul_top hE0, top_add]
  have hP : ∀ φ : X d → ℝ≥0∞, ∫⁻ x, φ x ∂Γ.dens ≠ ∞ → (∀ a, ∫⁻ x, φ x ∂(C a).dens ≠ ∞) →
      ∫⁻ x, φ x ∂(D.add R).dens ≠ ∞ := by
    intro φ hf hC
    rw [b2]
    refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top hf (by rw [a2]; exact le_self_add), ENNReal.sum_ne_top.2 fun a _ => hC a⟩
  have hdf : (D.add R).dens univ ≠ ∞ := by
    have := hP 1 (by simpa using h.dens_fin) fun a => by
      show ∫⁻ _, 1 ∂(C a).dens ≠ ∞
      rw [MeasureTheory.lintegral_one, Comp.dens_univ]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (C a).trace_ne_top
    simpa using this
  have key := h.min (D.add R) (by rw [GC.tot_add, h1, htr, ← a1, h.tot_eq]) hdf hkin (hP _ h.pot_fin hpot)
  rw [a3, a2 (posV v), a2 (negV v), b2, b2] at key
  have key2 := key.trans (add_le_add (add_le_add hDR le_rfl) le_rfl)
  have hfin : D.energy ħ w + ∫⁻ x, posV v x ∂D.dens + ∫⁻ x, negV v x ∂D.dens ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hDe, ?_⟩, ?_⟩
    · exact ne_top_of_le_ne_top (h.posV_fin) (by rw [a2]; exact le_self_add)
    · exact ne_top_of_le_ne_top (h.negV_fin) (by rw [a2]; exact le_self_add)
  refine (ENNReal.add_le_add_iff_left hfin).1 ?_
  refine (le_of_eq ?_).trans (key2.trans (le_of_eq ?_)) <;> ring

/-- **Removing particles**, in one sector. -/
theorem GC.IsPotMin.remove_one (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hv : Measurable v)
    (h : Γ.IsPotMin ħ w v) {a : X d → ℝ} (ha : BL a) (n : ℕ) :
    ENNReal.ofReal (ħ ^ 2) * ∑ i, kinOne (Γ n).μ i (fun z => (a (z.2 i).1 : ℂ) * (Γ n).ψ z)
        + ∑ i, (Γ n).ex (fun z => ENNReal.ofReal (a (z i).1 ^ 2) * selfP w i (pos z))
        + ∫⁻ x, ENNReal.ofReal (a x ^ 2) * posV v x ∂(Γ n).dens
      ≤ ENNReal.ofReal (ħ ^ 2) * ∫⁻ x, gradSq a x ∂(Γ n).dens
        + ∫⁻ x, ENNReal.ofReal (a x ^ 2) * negV v x ∂(Γ n).dens := by
  obtain ⟨⟨L, hL⟩, M, hM⟩ := ha
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set E := ENNReal.ofReal (ħ ^ 2) with hE
  set Q := ∑ i, kinOne (Γ n).μ i (fun z => (a (z.2 i).1 : ℂ) * (Γ n).ψ z) with hQ
  set W := ∑ i, (Γ n).ex (fun z => ENNReal.ofReal (a (z i).1 ^ 2) * selfP w i (pos z)) with hW
  set p := ∫⁻ x, ENNReal.ofReal (a x ^ 2) * posV v x ∂(Γ n).dens with hp
  set m := ∫⁻ x, ENNReal.ofReal (a x ^ 2) * negV v x ∂(Γ n).dens with hm
  set G := ∫⁻ x, gradSq a x ∂(Γ n).dens with hG
  set K := ((n * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * n * M * L) ^ 2) * (Γ n).trace with hK
  have hKfin : E * K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) (Γ n).trace_ne_top)
  have hnM : 0 ≤ (n : ℝ) * M ^ 2 := by positivity
  set t₀ : ℝ := (2 * (n * M ^ 2 + 1))⁻¹ with ht₀
  have ht₀p : 0 < t₀ := by positivity
  refine le_of_small hKfin ht₀p fun t ht htt => ?_
  have htM : t * (n * M ^ 2) ≤ 1 / 2 := by
    have h1 : t * (n * M ^ 2) ≤ t₀ * (n * M ^ 2 + 1) := by nlinarith
    have h2 : t₀ * (n * M ^ 2 + 1) = 1 / 2 := by rw [ht₀]; field_simp
    linarith
  obtain ⟨D, h1, h2, h3, h4⟩ := (Γ n).removal hL hM hM0 ht.le htM hw hwe
  set T := ENNReal.ofReal t with hT
  have hT0 : T ≠ 0 := by rw [hT, Ne, ENNReal.ofReal_eq_zero, not_le]; exact ht
  have hTt : T ≠ ∞ := ENNReal.ofReal_ne_top
  have hdn : ∀ φ : X d → ℝ≥0∞, ∫⁻ x, φ x ∂Γ.dens ≠ ∞ → ∫⁻ x, φ x ∂(Γ n).dens ≠ ∞ := fun φ hf => by
    rw [GC.lintegral_dens] at hf
    exact ne_top_of_le_ne_top hf (le_tsum (fun k => ∫⁻ x, φ x ∂(Γ k).dens) n)
  have hDφ : ∀ φ : X d → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂Γ.dens ≠ ∞ → ∀ o, ∫⁻ x, φ x ∂(D o).dens ≠ ∞ := by
    intro φ hφ hf o
    refine ne_top_of_le_ne_top (hdn φ hf) ?_
    rw [← h2 φ hφ]
    exact (Finset.single_le_sum (f := fun o => ∫⁻ x, φ x ∂(D o).dens) (fun _ _ => zero_le) (Finset.mem_univ o)).trans
      le_self_add
  have key := h.replace_one hħ hw n (fun o => (remS n o).card) D h1 (hDφ _ hv.eNorm h.pot_fin)
  have p1 := h2 _ (measurable_posV hv)
  have p2 := h2 _ (measurable_negV hv)
  have hc : ∑ o, (D o).cost w + T * W = (Γ n).cost w := by
    refine (ENNReal.mul_right_inj (a := 2) (by simp) (by simp)).1 ?_
    rw [mul_add]; exact h3
  have e1 : ∑ o, (D o).energy ħ w = E * ∑ o, (D o).kinetic + ∑ o, (D o).cost w := by
    unfold Comp.energy; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have e2 : (Γ n).energy ħ w = E * (Γ n).kinetic + (Γ n).cost w := rfl
  rw [e1] at key
  set k' := ∑ o, (D o).kinetic
  set c' := ∑ o, (D o).cost w
  set P' := ∑ o, ∫⁻ x, posV v x ∂(D o).dens
  set N' := ∑ o, ∫⁻ x, negV v x ∂(D o).dens
  set P := ∫⁻ x, posV v x ∂(Γ n).dens
  set N := ∫⁻ x, negV v x ∂(Γ n).dens
  have hen : (Γ n).energy ħ w ≠ ∞ := by
    have := h.energy_fin
    rw [GC.energy_eq_tsum] at this
    exact ne_top_of_le_ne_top this (le_tsum (fun n => (Γ n).energy ħ w) n)
  have hPf : P ≠ ∞ := hdn _ h.posV_fin
  have hNf : N ≠ ∞ := hdn _ h.negV_fin
  have hN'f : N' ≠ ∞ := ne_top_of_le_ne_top hNf (by rw [← p2]; exact le_self_add)
  have hfin : (Γ n).energy ħ w + P + N' ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hen, hPf⟩, hN'f⟩
  have key2 : (Γ n).energy ħ w + P + N' + T * (E * Q + W + p) ≤ (Γ n).energy ħ w + P + N' + T * (E * G + m + T * (E * K)) := by
    calc (Γ n).energy ħ w + P + N' + T * (E * Q + W + p) ≤ (E * k' + c' + P' + N) + T * (E * Q + W + p) :=
          add_le_add key le_rfl
      _ = E * (k' + T * Q) + (c' + T * W) + (P' + T * p) + N := by ring
      _ ≤ E * ((Γ n).kinetic + T * G + T * (T * K)) + (Γ n).cost w + P + (N' + T * m) := by
          rw [hc, p1, p2]
          gcongr
      _ = _ := by rw [e2]; ring
  have key3 := (ENNReal.add_le_add_iff_left hfin).1 key2
  exact (ENNReal.mul_le_mul_iff_right hT0 hTt).1 key3

/-- **Removing particles** in all the sectors. -/
theorem GC.IsPotMin.remove (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hv : Measurable v)
    (h : Γ.IsPotMin ħ w v) {a : X d → ℝ} (ha : BL a) :
    ENNReal.ofReal (ħ ^ 2) * ((∫⁻ x, ENNReal.ofReal (a x ^ 2) * Γ.theta x) + weiz fun x => a x * Γ.sqrtD x)
        + ∫⁻ p, ENNReal.ofReal (a p.1 ^ 2) * w (p.1 - p.2) ∂Γ.pairS
        + ∫⁻ x, ENNReal.ofReal (a x ^ 2) * posV v x ∂Γ.dens
      ≤ ENNReal.ofReal (ħ ^ 2) * ∫⁻ x, gradSq a x ∂Γ.dens
        + ∫⁻ x, ENNReal.ofReal (a x ^ 2) * negV v x ∂Γ.dens := by
  have key := tsum_le_tsum fun n => h.remove_one hħ hw hwe hv ha n
  simp only [tsum_add, ENNReal.tsum_mul_left] at key
  rw [Γ.sum_kinOne_loc h.kin_fin h.dens_fin ha.1.choose_spec ha.2.choose_spec] at key
  simp only [GC.lintegral_dens]
  refine (le_of_eq ?_).trans key
  congr 2
  unfold GC.pairS
  rw [lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  have hm : Measurable fun x => ENNReal.ofReal (a x ^ 2) := (ha.continuous.measurable.pow_const 2).ennreal_ofReal
  have hm2 : Measurable fun p : X d × X d => ENNReal.ofReal (a p.1 ^ 2) * w (p.1 - p.2) :=
    (hm.comp measurable_fst).fun_mul (hw.comp (measurable_fst.sub measurable_snd))
  refine (Comp.lintegral_pair (Γ n) hm2).trans ?_
  have hme : ∀ i, Measurable fun z : Fin n → Pt d q => ENNReal.ofReal (a (z i).1 ^ 2) * selfP w i (pos z) := fun i =>
    (hm.comp (measurable_fst.comp (measurable_pi_apply i))).mul ((measurable_selfP hw i).comp measurable_pos)
  refine Eq.trans ?_ (expect_sum (Γ n).μ (Γ n).meas hme)
  show expect _ _ _ = expect _ _ _
  congr 1; ext1 z
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold selfP
  rw [Finset.mul_sum]
  rfl

end pot

end GCOT
