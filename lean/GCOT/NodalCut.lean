import GCOT.Nodes

/-!
# Cutting a continuous wave function along its nodal domains

If a translation crosses between a union of nodal domains and its complement,
the wave function vanishes somewhere along the segment. Approximate that
point on finer dyadic grids, estimate the variation by Cauchy–Schwarz and use
Fatou's lemma. This supplies the finite kinetic energy hypothesis of
`nodes_split` in part (ii) of `thm:fer_nodes`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT
noncomputable section

/-- A union of connected components of the nonzero set of `Ψ`. -/
structure IsNodalUnion {Z : Type*} [TopologicalSpace Z] (Ψ : Z → ℂ) (E : Set Z) : Prop where
  nonzero : ∀ z ∈ E, Ψ z ≠ 0
  component : ∀ z ∈ E, connectedComponentIn {x | Ψ x ≠ 0} z ⊆ E

lemma IsNodalUnion.isOpen {Z : Type*} [TopologicalSpace Z] [LocallyConnectedSpace Z]
    {Ψ : Z → ℂ} {E : Set Z} (hE : IsNodalUnion Ψ E) (hΨ : Continuous Ψ) : IsOpen E := by
  have hU : IsOpen {x | Ψ x ≠ 0} := isOpen_ne_fun hΨ continuous_const
  refine isOpen_iff_mem_nhds.mpr fun z hz => mem_of_superset ?_ (hE.component z hz)
  exact connectedComponentIn_mem_nhds (hU.mem_nhds (hE.nonzero z hz))

namespace NodalCut

/-- One of the two subsegments already accounts for the full increment
of the cut wave. -/
lemma segment {Z : Type*} [TopologicalSpace Z] {Ψ : Z → ℂ} {E : Set Z}
    (hE : IsNodalUnion Ψ E) {p : ℝ → Z} (hp : Continuous p) {a : ℝ} (ha : 0 ≤ a) :
    ∃ t ∈ Icc 0 a,
      ‖E.indicator Ψ (p a) - E.indicator Ψ (p 0)‖ ≤ dist (Ψ (p 0)) (Ψ (p t)) ∨
      ‖E.indicator Ψ (p a) - E.indicator Ψ (p 0)‖ ≤ dist (Ψ (p t)) (Ψ (p a)) := by
  have h0 : (0:ℝ) ∈ Icc 0 a := left_mem_Icc.mpr ha
  have h1 : a ∈ Icc 0 a := right_mem_Icc.mpr ha
  have hz (b c : ℝ) (hb : b ∈ Icc 0 a) (hc : c ∈ Icc 0 a) (hin : p b ∈ E) (hout : p c ∉ E) :
      ∃ t ∈ Icc 0 a, Ψ (p t) = 0 := by
    by_contra! hn
    have hpath : IsPreconnected (p '' Icc 0 a) := isPreconnected_Icc.image p hp.continuousOn
    have hsub : p '' Icc 0 a ⊆ {x | Ψ x ≠ 0} := by
      rintro _ ⟨t,ht,rfl⟩
      exact hn t ht
    exact hout (hE.component _ hin
      (hpath.subset_connectedComponentIn (mem_image_of_mem p hb) hsub (mem_image_of_mem p hc)))
  by_cases hleft : p 0 ∈ E
  · rw [indicator_of_mem hleft]
    by_cases hright : p a ∈ E
    · exact ⟨a,h1,Or.inl (by rw [indicator_of_mem hright, dist_comm, dist_eq_norm])⟩
    obtain ⟨t,ht,he⟩ := hz 0 a h0 h1 hleft hright
    exact ⟨t,ht,Or.inl (by rw [indicator_of_notMem hright, he, dist_comm, dist_eq_norm])⟩
  rw [indicator_of_notMem hleft]
  by_cases hright : p a ∈ E
  · obtain ⟨t,ht,he⟩ := hz a 0 h1 h0 hright hleft
    exact ⟨t,ht,Or.inr (by rw [indicator_of_mem hright, he, dist_comm, dist_eq_norm])⟩
  exact ⟨0,h0,Or.inl (by simp [hright])⟩

lemma grid_end (k j : ℕ) : ((2^j:ℕ):ℝ) * step (k+j) = step k := by
  push_cast
  rw [step,step,pow_add,mul_left_comm,← mul_pow]
  norm_num

/-- Every point of the segment can be approximated by such grid points. -/
lemma grid_limit {k : ℕ} {t : ℝ} (ht : t ∈ Icc 0 (step k)) :
    ∃ m : ℕ → ℕ, (∀ j, m j ≤ 2^j) ∧
      Tendsto (fun j => (m j:ℝ) * step (k+j)) atTop (𝓝 t) := by
  refine ⟨fun j => ⌊t / step (k+j)⌋₊,fun j => Nat.floor_le_of_le ?_,?_⟩
  · rw [div_le_iff₀ (step_pos _), grid_end]
    exact ht.2
  · have hs : Tendsto (fun j => step (k+j)) atTop (𝓝 0) :=
      tendsto_step.comp ((tendsto_add_atTop_nat k).congr fun j => add_comm _ _)
    have hl := (tendsto_const_nhds (x := t)).sub hs
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
    · intro j
      have h := (div_lt_iff₀ (step_pos (k+j))).mp (Nat.lt_floor_add_one (t / step (k+j)))
      simp only
      linarith
    · exact fun j => (le_div_iff₀ (step_pos _)).mp (Nat.floor_le (div_nonneg ht.1 (step_pos _).le))

lemma grid_bound (u : ℕ → ℂ) {m n : ℕ} (hm : m ≤ n) :
    ENNReal.ofReal (dist (u 0) (u m) ^ 2) ≤
      n * ∑ i ∈ Finset.range n, ‖u (i+1) - u i‖ₑ ^ 2 ∧
    ENNReal.ofReal (dist (u m) (u n) ^ 2) ≤
      n * ∑ i ∈ Finset.range n, ‖u (i+1) - u i‖ₑ ^ 2 := by
  let g := fun i => dist (u i) (u (i+1))
  have aux {x : ℝ} (hx : 0 ≤ x) (hle : x ≤ ∑ i ∈ Finset.range n, g i) :
      ENNReal.ofReal (x^2) ≤ n * ∑ i ∈ Finset.range n, ‖u (i+1) - u i‖ₑ ^ 2 := by
    have h := (pow_le_pow_left₀ hx hle 2).trans sq_sum_le_card_mul_sum_sq
    rw [Finset.card_range] at h
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold g
    rw [dist_comm,dist_eq_norm,Flow.enorm_sq_eq_ofReal]
  constructor
  · exact aux dist_nonneg ((dist_le_range_sum_dist u m).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _ => dist_nonneg)))
  · refine aux dist_nonneg ((dist_le_Ico_sum_dist u hm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => dist_nonneg)))
    exact fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2

lemma pointwise {Z : Type*} [TopologicalSpace Z] {Ψ : Z → ℂ} {E : Set Z}
    (hE : IsNodalUnion Ψ E) (hΨ : Continuous Ψ) {p : ℝ → Z} (hp : Continuous p) (k : ℕ) :
    ‖E.indicator Ψ (p (step k)) - E.indicator Ψ (p 0)‖ₑ ^ 2 ≤
      liminf (fun j : ℕ => (2:ℝ≥0∞)^j * ∑ i ∈ Finset.range (2^j),
        ‖Ψ (p ((↑(i+1:ℕ):ℝ) * step (k+j))) - Ψ (p ((i:ℝ) * step (k+j)))‖ₑ ^ 2) atTop := by
  obtain ⟨t,ht,hcut⟩ := segment hE hp (step_pos k).le
  obtain ⟨m,hm,hlim⟩ := grid_limit ht
  have hg := (hΨ.comp hp).continuousAt.tendsto.comp hlim
  let u (j i : ℕ) := Ψ (p ((i:ℝ) * step (k+j)))
  have H (j : ℕ) := grid_bound (u j) (hm j)
  simp only [u, Nat.cast_zero, zero_mul, grid_end] at H
  simp only [Nat.cast_pow, Nat.cast_ofNat] at H
  rw [Flow.enorm_sq_eq_ofReal]
  rcases hcut with hcut | hcut
  · refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hcut 2)).trans ?_
    have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := Ψ (p 0))).dist hg |>.pow 2)
    exact h.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun j => (H j).1))
  · refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hcut 2)).trans ?_
    have h := ENNReal.tendsto_ofReal ((hg.dist (tendsto_const_nhds (x := Ψ (p (step k))))).pow 2)
    exact h.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun j => (H j).2))

end NodalCut

/-- Restricting a continuous wave function to a union of nodal domains
cannot increase the energy of a flow with continuous trajectories. -/
theorem Flow.energy_nodal_le {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
    {ν : Measure Z} (τ : Flow Z ν) (hc : ∀ z, Continuous fun t => τ.act t z)
    {Ψ : Z → ℂ} (hm : Measurable Ψ) (hΨ : Continuous Ψ) {E : Set Z} (hE : IsNodalUnion Ψ E) :
    τ.energy (E.indicator Ψ) ≤ τ.energy Ψ := by
  refine iSup_le fun k => ?_
  let g (j : ℕ) (z : Z) := ‖Ψ (τ.act (step (k+j)) z) - Ψ z‖ₑ ^ 2
  let w (j i : ℕ) (z : Z) := g j (τ.act ((i:ℝ) * step (k+j)) z)
  let W (j : ℕ) (z : Z) := (2:ℝ≥0∞)^j * ∑ i ∈ Finset.range (2^j), w j i z
  have hg (j : ℕ) : Measurable (g j) :=
    ((hm.comp (τ.mp _).measurable).sub hm).eNorm.pow_const 2
  have hw (j i : ℕ) : Measurable (w j i) := (hg j).comp (τ.mp _).measurable
  have hW (j : ℕ) : Measurable (W j) :=
    (Finset.measurable_fun_sum _ fun i _ => hw j i).const_mul _
  have h1 : τ.incr (E.indicator Ψ) (step k) ≤
      liminf (fun j => ∫⁻ z, W j z ∂ν) atTop := by
    refine le_trans (lintegral_mono fun z => ?_) (lintegral_liminf_le hW)
    have h := NodalCut.pointwise hE hΨ (hc z) k
    rw [τ.act_zero] at h
    refine h.trans_eq ?_
    congr 1
    ext1 j
    unfold W
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold w g
    rw [← τ.act_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
  have h2 (j : ℕ) : (4:ℝ≥0∞)^k * (∫⁻ z, W j z ∂ν) ≤ τ.energy Ψ := by
    refine le_trans (le_of_eq ?_) (τ.quot_le_energy Ψ (k+j))
    unfold W
    rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum _ (fun i _ => hw j i)]
    have he (i : ℕ) : (∫⁻ z, w j i z ∂ν) = τ.incr Ψ (step (k+j)) :=
      (τ.mp _).lintegral_comp (hg j)
    simp_rw [he]
    unfold Flow.quot
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,
      ← mul_assoc ((2:ℝ≥0∞)^j), ← mul_pow, show (2:ℝ≥0∞)*2 = 4 by norm_num,mul_assoc]
  have hp : (4:ℝ≥0∞)^k ≠ 0 := by positivity
  have hfin : (4:ℝ≥0∞)^k ≠ ∞ := by finiteness
  rw [quot, mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hp) (Or.inl hfin)]
  refine h1.trans (liminf_le_of_le (by isBoundedDefault) ?_)
  intro b h
  obtain ⟨j,hj⟩ := h.exists
  exact hj.trans ((ENNReal.le_div_iff_mul_le (Or.inl hp) (Or.inl hfin)).mpr
    ((mul_comm _ _).le.trans (h2 j)))

variable {d q n : ℕ} {s : Stat}
variable {Ψ : (Fin n → Pt d q) → ℂ} (hm : Measurable Ψ) (hs : s.Sym Ψ)
  (hf : ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) ≠ ∞)
  (hΨ : Continuous Ψ) {E : Set (Fin n → Pt d q)} (hE : IsNodalUnion Ψ E)
  (hEs : ∀ (π : Equiv.Perm (Fin n)) z, z ∘ π ∈ E ↔ z ∈ E)

/-- The kinetic estimate for a permutation-invariant union of nodal domains. -/
theorem Comp.kinetic_nodal_le :
    (Comp.cut hm hs hf (hE.isOpen hΨ).measurableSet hEs).kinetic ≤
      (Comp.pure Ψ hm hs hf).kinetic := by
  rw [Comp.kinetic_cut, Comp.kinetic_pure]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ =>
    Flow.energy_nodal_le _ ?_ hm hΨ hE
  intro z
  refine continuous_pi fun j => ?_
  change Continuous fun t : ℝ => moveOne i (t • coord c) z j
  by_cases hji : j = i
  · subst j
    simp only [moveOne_same,Pt.shift]
    fun_prop
  · simp only [moveOne_of_ne hji]
    exact continuous_const

/-- `thm:fer_nodes` (ii) for continuous waves. Both pieces have finite
kinetic energy. Replacing the occupied wave by its two pieces preserves
minimality and density. Each nonzero normalized piece is itself optimal. -/
theorem nodes_split_continuous {ħ : ℝ} (hħ : ħ ≠ 0)
    {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ : GC d q s} (h : Γ.IsMinimizer ħ w)
    {ε : ℝ≥0} (hε : ε ≠ 0) (hA : (Γ n).HasPart ε (Comp.pure Ψ hm hs hf)) :
    let hEm := (hE.isOpen hΨ).measurableSet
    let a := Comp.cut hm hs hf hEm hEs
    let b := Comp.cut hm hs hf hEm.compl fun π z => not_congr (hEs π z)
    a.kinetic ≠ ∞ ∧ b.kinetic ≠ ∞ ∧
    (∀ A : Comp d q s n, (Γ n).Same (A.add ((Comp.pure Ψ hm hs hf).smul ε)) →
      (Γ.upd n (A.add ((a.add b).smul ε))).IsMinimizer ħ w ∧
        (Γ.upd n (A.add ((a.add b).smul ε))).dens = Γ.dens) ∧
    (a.trace ≠ 0 → (GC.single n (a.smul a.trace.toNNReal⁻¹)).IsMinimizer ħ w) ∧
    (b.trace ≠ 0 → (GC.single n (b.smul b.trace.toNNReal⁻¹)).IsMinimizer ħ w) := by
  intro hEm a b
  have hk : (Comp.pure Ψ hm hs hf).kinetic ≠ ∞ := by
    obtain ⟨A, hpart⟩ := hA
    obtain ⟨hmin, -⟩ := h.upd hw hpart
    have hv := hmin.comp_energy_ne_top n
    rw [GC.upd_same, Comp.energy_add ħ hw, Comp.energy_smul] at hv
    refine Comp.kinetic_ne_top_of_energy hħ (w := w) fun h1 => (ENNReal.add_ne_top.1 hv).2 ?_
    rw [h1, ENNReal.mul_top (by simpa using hε)]
  have ha : a.kinetic ≠ ∞ := ne_top_of_le_ne_top hk (Comp.kinetic_nodal_le hm hs hf hΨ hE hEs)
  have he : (Comp.pure Ψ hm hs hf).kinetic = (a.add b).kinetic :=
    (Comp.same_cut hm hs hf hEm hEs hk ha).2
  rw [he,Comp.kinetic_add] at hk
  exact ⟨ha, (ENNReal.add_ne_top.mp hk).2, nodes_split hm hs hf hEm hEs hħ hw h hε hA ha⟩

end
end GCOT
