import GCOT.TransferCore
import GCOT.Exchange
import GCOT.BL

/-!
# One-particle transfer

The theorems `thm:transfer` and `thm:transfer_fermions` of the paper. The amplitude of the transfer of
the particle `i` is a function `uᵢ` of the positions of all the particles. The family is equivariant
under the permutations of the particles of each system, which is the same as giving one function `α`
which is symmetric in the unmarked particles.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

/-! ### The laws of the positions -/

section law

variable {d q : ℕ} {s : Stat} {N K : ℕ}

/-- The law of the positions in a component. -/
noncomputable def Comp.plaw {n : ℕ} (C : Comp d q s n) : Measure (Fin n → X d) := C.law.map pos

instance {n : ℕ} (C : Comp d q s n) : IsFiniteMeasure C.plaw := by
  unfold Comp.plaw; infer_instance

lemma Comp.plaw_univ {n : ℕ} (C : Comp d q s n) : C.plaw Set.univ = C.trace := by
  unfold Comp.plaw
  rw [Measure.map_apply measurable_pos MeasurableSet.univ, Set.preimage_univ, ← C.trace_eq_law]

/-- The positions of the particles of two systems. -/
def joinP (p : (Fin N → X d) × (Fin K → X d)) : Fin N ⊕ Fin K → X d := Sum.elim p.1 p.2

lemma measurable_joinP : Measurable (joinP (d := d) (N := N) (K := K)) := by
  refine Measurable.of_eval fun i => ?_
  cases i with
  | inl i =>
    show Measurable fun p : (Fin N → X d) × (Fin K → X d) => p.1 i
    fun_prop
  | inr i =>
    show Measurable fun p : (Fin N → X d) × (Fin K → X d) => p.2 i
    fun_prop

@[simp] lemma joinP_inl (p : (Fin N → X d) × (Fin K → X d)) (i : Fin N) :
    joinP p (Sum.inl i) = p.1 i := rfl
@[simp] lemma joinP_inr (p : (Fin N → X d) × (Fin K → X d)) (i : Fin K) :
    joinP p (Sum.inr i) = p.2 i := rfl

/-- The law of the positions of two independent components. -/
noncomputable def GC.jlaw (Γ : GC d q s) (N K : ℕ) : Measure (Fin N ⊕ Fin K → X d) :=
  ((Γ N).plaw.prod (Γ K).plaw).map joinP

instance (Γ : GC d q s) : IsFiniteMeasure (Γ.jlaw N K) := by unfold GC.jlaw; infer_instance

lemma GC.lintegral_jlaw (Γ : GC d q s) {H : (Fin N ⊕ Fin K → X d) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x ∂(Γ.jlaw N K) = ∫⁻ x, ∫⁻ y, H (joinP (x, y)) ∂(Γ K).plaw ∂(Γ N).plaw := by
  have hm : Measurable fun p => H (joinP (d := d) (N := N) (K := K) p) := hH.comp measurable_joinP
  unfold GC.jlaw
  rw [lintegral_map hH measurable_joinP]
  exact lintegral_prod _ hm.aemeasurable

lemma GC.expect_pos (Γ : GC d q s) {H : (Fin N ⊕ Fin K → X d) → ℝ≥0∞} (hH : Measurable H) :
    expect ((Γ N).μ.prod (Γ K).μ) (tens (Γ N).ψ (Γ K).ψ) (fun z => H (pos z))
      = ∫⁻ x, H x ∂(Γ.jlaw N K) := by
  have hHj := hH.comp (measurable_joinP (d := d) (N := N) (K := K))
  have hHp : Measurable fun z : Fin N ⊕ Fin K → Pt d q => H (pos z) := hH.comp measurable_pos
  rw [Γ.lintegral_jlaw hH]
  refine (expect_tens (Γ N) (Γ K) hHp).trans ?_
  unfold Comp.plaw
  have h1 : Measurable fun x => ∫⁻ y, H (joinP (x, y)) ∂((Γ K).law.map pos) :=
    hHj.lintegral_prod_right'
  rw [lintegral_map h1 measurable_pos]
  refine lintegral_congr fun x => ?_
  have h2 : Measurable fun y => H (joinP (pos x, y)) := hHj.comp measurable_prodMk_left
  rw [lintegral_map h2 measurable_pos]
  refine lintegral_congr fun y => ?_
  congr 1
  ext1 i; cases i <;> rfl

lemma GC.jlaw_ac (Γ : GC d q s) : Γ.jlaw N K ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have hm : Measurable (A.indicator (1 : (Fin N ⊕ Fin K → X d) → ℝ≥0∞)) :=
    measurable_one.indicator hA
  rw [← lintegral_indicator_one hA, ← Γ.expect_pos hm]
  have hae : ∀ᵐ x : Fin N ⊕ Fin K → X d, x ∉ A := measure_eq_zero_iff_ae_notMem.1 h0
  unfold expect
  rw [← lintegral_zero (μ := ((Γ N).μ.prod (Γ K).μ).prod (confMeas d q (Fin N ⊕ Fin K)))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos (q := q) ((Γ N).μ.prod (Γ K).μ) hae] with z hz
  rw [Set.indicator_of_notMem hz, zero_mul]

end law

/-! ### The transfer inequality -/

section transfer

variable {d q : ℕ} {s : Stat} {N K : ℕ}

/-- `∑_{j ≠ i} w(xᵢ - xⱼ)`: interaction of the particle `i` with its companions. -/
noncomputable def selfP (w : X d → ℝ≥0∞) (i : Fin N) (x : Fin N → X d) : ℝ≥0∞ :=
  ∑ j ∈ Finset.univ.erase i, w (x i - x j)

/-- `∑ₖ w(x - yₖ)`: interaction of a particle at `x` with a system. -/
noncomputable def mutP (w : X d → ℝ≥0∞) (x : X d) (y : Fin K → X d) : ℝ≥0∞ := ∑ k, w (x - y k)

lemma measurable_selfP {w : X d → ℝ≥0∞} (hw : Measurable w) (i : Fin N) :
    Measurable (selfP w i) := by unfold selfP; fun_prop

lemma measurable_mutP {w : X d → ℝ≥0∞} (hw : Measurable w) :
    Measurable fun p : X d × (Fin K → X d) => mutP w p.1 p.2 := by unfold mutP; fun_prop

/-- A family of transfer amplitudes: `uᵢ` is symmetric in the particles which are not `i`. -/
def Equivar (u : Fin N → (Fin N ⊕ Fin K → X d) → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin K)) i x,
    u i (x ∘ Equiv.Perm.sumCongr π σ) = u (π i) x

/-- The **one-particle transfer inequality** for a state. The amplitudes `uᵢ` vanish when a particle
of the second system is at a distance less than `ℓ(xᵢ)` from `xᵢ`, and `b uᵢ²/ℓ(xᵢ)²` is an
additional kinetic energy. For bosons `b = 0` (and the function `ℓ` plays no role). -/
def GC.TransferBound (ħ : ℝ) (w : X d → ℝ≥0∞) (ℓ : X d → ℝ) (b : ℝ≥0∞) (Γ : GC d q s) : Prop :=
  ∀ (N K : ℕ) (u : Fin N → (Fin N ⊕ Fin K → X d) → ℝ), (∀ i, BL (u i)) → Equivar u →
    (∀ i x k, dist (x (Sum.inl i)) (x (Sum.inr k)) < ℓ (x (Sum.inl i)) → u i x = 0) →
    ∑ i, ∫⁻ x, ENNReal.ofReal (u i x ^ 2) * selfP w i (x ∘ Sum.inl) ∂(Γ.jlaw N K)
      ≤ ∑ i, ∫⁻ x, ENNReal.ofReal (u i x ^ 2) * mutP w (x (Sum.inl i)) (x ∘ Sum.inr) ∂(Γ.jlaw N K)
        + ENNReal.ofReal (ħ ^ 2) * ∑ i, ∫⁻ x, gradSqP (u i) x
            + b * ENNReal.ofReal (u i x ^ 2 / ℓ (x (Sum.inl i)) ^ 2) ∂(Γ.jlaw N K)

/-- The transfer inequality, when the wave functions after the transfer are given. -/
theorem GC.IsMinimizer.transfer_core' {ħ : ℝ} {w : X d → ℝ≥0∞}
    (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {Γ : GC d q s} (h : Γ.IsMinimizer ħ w) (N K : ℕ)
    {u : Fin N → (Fin N ⊕ Fin K → X d) → ℝ} {L : ℝ≥0} {M : ℝ} (hL : ∀ i, LipschitzWith L (u i))
    (hM : ∀ i x, |u i x| ≤ M)
    {f : ((Γ N).Ω × (Γ K).Ω) × (Fin N ⊕ Fin K → Pt d q) → ℂ} (hff : f = tens (Γ N).ψ (Γ K).ψ)
    (hadm1 : ∀ t, s.Adm (leftS N K) fun z => (smallG u t none (pos z.2) : ℂ) * f z)
    (hadm2 : ∀ t, s.Adm (leftS N K)ᶜ fun z => (smallG u t none (pos z.2) : ℂ) * f z)
    {F : Fin N → ((Γ N).Ω × (Γ K).Ω) × (Fin N ⊕ Fin K → Pt d q) → ℂ} (hFm : ∀ i, Measurable (F i))
    (hF1 : ∀ i, s.Adm (transS N K (some i)) (F i)) (hF2 : ∀ i, s.Adm (transS N K (some i))ᶜ (F i))
    (hF3 : ∀ i (O : (Fin N ⊕ Fin K → Pt d q) → ℝ≥0∞), Measurable O →
      (∀ p ∈ (transS N K (some i))ᶜ, ∀ z, O (z ∘ Equiv.swap (Sum.inl i) p) = O z) →
      expect ((Γ N).μ.prod (Γ K).μ) (F i) O
        = expect ((Γ N).μ.prod (Γ K).μ) (fun z => (u i (pos z.2) : ℂ) * f z) O)
    (hF4 : ∀ i, kin ((Γ N).μ.prod (Γ K).μ) (F i)
      ≤ kin ((Γ N).μ.prod (Γ K).μ) (fun z => (u i (pos z.2) : ℂ) * f z)) :
    ∑ i, ∫⁻ x, ENNReal.ofReal (u i x ^ 2) * selfP w i (x ∘ Sum.inl) ∂(Γ.jlaw N K)
      ≤ ∑ i, ∫⁻ x, ENNReal.ofReal (u i x ^ 2) * mutP w (x (Sum.inl i)) (x ∘ Sum.inr) ∂(Γ.jlaw N K)
        + ENNReal.ofReal (ħ ^ 2) * ∑ i, ∫⁻ x, gradSqP (u i) x ∂(Γ.jlaw N K) := by
  have key := h.transfer_core hw hwe N K hL hM hff hadm1 hadm2 hFm hF1 hF2 hF3 hF4
  have hum : ∀ i, Measurable fun x => ENNReal.ofReal (u i x ^ 2) := fun i =>
    ((hL i).continuous.measurable.pow_const 2).ennreal_ofReal
  have m1 : ∀ i, Measurable fun x : Fin N ⊕ Fin K → X d =>
      ENNReal.ofReal (u i x ^ 2) * selfP w i (x ∘ Sum.inl) := fun i =>
    (hum i).mul ((measurable_selfP hw i).comp (by fun_prop))
  have m2 : ∀ i, Measurable fun x : Fin N ⊕ Fin K → X d =>
      ENNReal.ofReal (u i x ^ 2) * mutP w (x (Sum.inl i)) (x ∘ Sum.inr) := fun i =>
    (hum i).mul ((measurable_mutP (K := K) hw).comp (f := fun x : Fin N ⊕ Fin K → X d =>
      (x (Sum.inl i), x ∘ Sum.inr)) (by fun_prop))
  have e1 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = Finset.univ)
    fun i _ => Γ.expect_pos (m1 i)
  have e2 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = Finset.univ)
    fun i _ => Γ.expect_pos (m2 i)
  have e3 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = Finset.univ)
    fun i _ => Γ.expect_pos (measurable_gradSqP (hL i).continuous)
  rw [← e1, ← e2, ← e3, ← hff]
  exact key

/-- **One-particle transfer for bosons** (`thm:transfer`). -/
theorem transferBound_boson {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .boson} (h : Γ.IsMinimizer ħ w) (ℓ : X d → ℝ) :
    Γ.TransferBound ħ w ℓ 0 := by
  intro N K u hu _ _
  obtain ⟨L, M, hL, hM⟩ := BL.uniform hu
  simp only [zero_mul, add_zero]
  exact h.transfer_core' hw hwe N K hL hM rfl (fun _ => trivial) (fun _ => trivial)
    (F := fun i z => (u i (pos z.2) : ℂ) * tens (Γ N).ψ (Γ K).ψ z)
    (fun i => (Complex.measurable_ofReal.comp ((hL i).continuous.measurable.comp
      (measurable_pos.comp measurable_snd))).mul (measurable_tens (Γ N).meas (Γ K).meas))
    (fun _ => trivial) (fun _ => trivial) (fun _ _ _ _ => rfl) (fun _ => le_rfl)

/-! ### Fermions: the unmarked particles are excluded from a region -/

lemma tens_sumCongr (C : Comp d q .fermion N) (C' : Comp d q .fermion K)
    (π : Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin K)) (p : C.Ω × C'.Ω)
    (z : Fin N ⊕ Fin K → Pt d q) :
    tens C.ψ C'.ψ (p, z ∘ Equiv.Perm.sumCongr π σ)
      = ((Equiv.Perm.sign (Equiv.Perm.sumCongr π σ) : ℤ) : ℂ) * tens C.ψ C'.ψ (p, z) := by
  have e1 : (z ∘ (Equiv.Perm.sumCongr π σ : Equiv.Perm (Fin N ⊕ Fin K))) ∘ Sum.inl
      = (z ∘ Sum.inl) ∘ π := by ext1 k; simp
  have e2 : (z ∘ (Equiv.Perm.sumCongr π σ : Equiv.Perm (Fin N ⊕ Fin K))) ∘ Sum.inr
      = (z ∘ Sum.inr) ∘ σ := by ext1 k; simp
  unfold tens
  rw [e1, e2, C.symm, C'.symm, Equiv.Perm.sign_sumCongr]
  simp only [Stat.sgn]
  push_cast
  ring

/-- The product of two fermionic wave functions and of a function which is symmetric in the
particles of `S`, where `S` is contained in one of the two systems. -/
lemma adm_mul_tens (C : Comp d q .fermion N) (C' : Comp d q .fermion K) {S : Finset (Fin N ⊕ Fin K)}
    (hS : S ⊆ leftS N K ∨ S ⊆ (leftS N K)ᶜ) {G : (Fin N ⊕ Fin K → X d) → ℝ}
    (hG : ∀ π σ, (∀ i, i ∉ S → Equiv.Perm.sumCongr π σ i = i) → ∀ x,
      G (x ∘ Equiv.Perm.sumCongr π σ) = G x) :
    Stat.fermion.Adm S (fun z : (C.Ω × C'.Ω) × (Fin N ⊕ Fin K → Pt d q) =>
      (G (pos z.2) : ℂ) * tens C.ψ C'.ψ z) := by
  intro ρ hρ p z
  have h1 : Set.MapsTo ρ (Set.range (Sum.inl : Fin N → Fin N ⊕ Fin K)) (Set.range Sum.inl) := by
    rintro _ ⟨a, rfl⟩
    rcases hS with hS | hS
    · rcases hb : ρ (Sum.inl a) with b | b
      · exact ⟨b, rfl⟩
      · exfalso
        have h2 : ρ (Sum.inr b) = Sum.inr b := hρ _ fun h => by simpa using hS h
        rw [← h2] at hb
        simpa using ρ.injective hb
    · exact ⟨a, (hρ _ fun h => by simpa using hS h).symm⟩
  obtain ⟨⟨σ₁, σ₂⟩, hσ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl h1
  have h2 : ρ = Equiv.Perm.sumCongr σ₁ σ₂ := hσ.symm
  subst h2
  show (G (pos (z ∘ Equiv.Perm.sumCongr σ₁ σ₂)) : ℂ) * tens C.ψ C'.ψ (p, z ∘ _)
    = _ * ((G (pos z) : ℂ) * tens C.ψ C'.ψ (p, z))
  have h3 : G (pos (z ∘ Equiv.Perm.sumCongr σ₁ σ₂)) = G (pos z) := hG σ₁ σ₂ hρ (pos z)
  rw [h3, tens_sumCongr]; ring

/-- Transfer for fermions, when the marked particle is located in a region `U` which contains no
particle of the second system. There is no additional kinetic energy. -/
theorem transfer_fermion_excl {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) (N K : ℕ)
    {u : Fin N → (Fin N ⊕ Fin K → X d) → ℝ} (hu : ∀ i, BL (u i)) (he : Equivar u) {U : X d → Prop}
    (hU : ∀ i x, u i x ≠ 0 → U (x (Sum.inl i)) ∧ ∀ k, ¬ U (x (Sum.inr k))) :
    ∑ i, ∫⁻ x, ENNReal.ofReal (u i x ^ 2) * selfP w i (x ∘ Sum.inl) ∂(Γ.jlaw N K)
      ≤ ∑ i, ∫⁻ x, ENNReal.ofReal (u i x ^ 2) * mutP w (x (Sum.inl i)) (x ∘ Sum.inr) ∂(Γ.jlaw N K)
        + ENNReal.ofReal (ħ ^ 2) * ∑ i, ∫⁻ x, gradSqP (u i) x ∂(Γ.jlaw N K) := by
  obtain ⟨L, M, hL, hM⟩ := BL.uniform hu
  set f := tens (Γ N).ψ (Γ K).ψ with hf
  have hfm : Measurable f := measurable_tens (Γ N).meas (Γ K).meas
  have hsym : ∀ t π σ x, smallG u t none (x ∘ Equiv.Perm.sumCongr π σ) = smallG u t none x := by
    intro t π σ x
    simp only [smallG]
    congr 2
    congr 1
    simp_rw [he π σ]
    exact Equiv.sum_comp π fun i => u i x ^ 2
  have hgm : ∀ i, Measurable fun z : ((Γ N).Ω × (Γ K).Ω) × (Fin N ⊕ Fin K → Pt d q) =>
      (u i (pos z.2) : ℂ) * f z := fun i =>
    (Complex.measurable_ofReal.comp ((hL i).continuous.measurable.comp
      (measurable_pos.comp measurable_snd))).mul hfm
  have hmem : ∀ i : Fin N, (Sum.inl i : Fin N ⊕ Fin K) ∈ (transS N K (some i))ᶜ := by
    intro i; simp
  have hexcl : ∀ i, Excl (transS N K (some i))ᶜ (Sum.inl i) (fun p : Pt d q => U p.1)
      (fun z : ((Γ N).Ω × (Γ K).Ω) × (Fin N ⊕ Fin K → Pt d q) => (u i (pos z.2) : ℂ) * f z) := by
    intro i z hz
    have h1 : u i (pos z.2) ≠ 0 := by
      have := left_ne_zero_of_mul hz
      exact_mod_cast this
    obtain ⟨h2, h3⟩ := hU i _ h1
    refine ⟨h2, ?_⟩
    rintro (j | j) hj hji
    · exact absurd (by simpa using hj) hji
    · exact h3 j
  have hadm1 : ∀ i, Stat.fermion.Adm (transS N K (some i)) (fun z : ((Γ N).Ω × (Γ K).Ω)
      × (Fin N ⊕ Fin K → Pt d q) => (u i (pos z.2) : ℂ) * f z) := by
    intro i
    refine adm_mul_tens _ _ (Or.inl (Finset.erase_subset _ _)) fun π σ hπ x => ?_
    rw [he]
    have := hπ (Sum.inl i) (by simp)
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at this
    rw [this]
  have hadm2 : ∀ i, Stat.fermion.Adm ((transS N K (some i))ᶜ.erase (Sum.inl i))
      (fun z : ((Γ N).Ω × (Γ K).Ω) × (Fin N ⊕ Fin K → Pt d q) => (u i (pos z.2) : ℂ) * f z) := by
    intro i
    refine adm_mul_tens _ _ (Or.inr ?_) fun π σ hπ x => ?_
    · rintro (j | j) hj
      · simp at hj
      · simp
    · rw [he]
      have := hπ (Sum.inl i) (by simp)
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at this
      rw [this]
  exact h.transfer_core' hw hwe N K hL hM hf
    (fun t => adm_mul_tens _ _ (Or.inl subset_rfl) fun π σ _ x => hsym t π σ x)
    (fun t => adm_mul_tens _ _ (Or.inr subset_rfl) fun π σ _ x => hsym t π σ x)
    (F := fun i => asym (transS N K (some i))ᶜ (Sum.inl i)
      (fun z => (u i (pos z.2) : ℂ) * f z))
    (fun i => measurable_asym (hgm i))
    (fun i => adm_asym_of_disjoint disjoint_compl_right (hmem i) (hadm1 i))
    (fun i => adm_asym (hmem i) (hadm2 i))
    (fun i O hO hOs => expect_asym _ (hexcl i) (hmem i) (hgm i) hO hOs)
    (fun i => kin_asym_le _ (hexcl i) (hmem i) (hgm i))

end transfer
end GCOT
