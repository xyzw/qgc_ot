import GCOT.ZeroOne

/-!
# Nodes of the optimizers

`Comp.HasPart C ε D` says that `C ≥ ε D`, i.e. `C = A + ε D` for some component `A`, up to the choice of the
purification. For two minimizers (bosonic or fermionic) containing real wave functions `Ψ, Ψ'` with `Ψ Ψ' ≥ 0`:

* `nodes`: `Ψ ∂Ψ' = Ψ' ∂Ψ` almost everywhere;
* `nodes_proportional`: `Ψ'` is proportional to `Ψ` on the connected open sets where `Ψ` is continuous
  and does not vanish;
* `nodes_split`: a wave function can be cut along a symmetric set `E` such that `1_E Ψ` has a finite
  kinetic energy, and the two pieces are optimal.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q : ℕ} {s : Stat} {n : ℕ}

/-! ### Equivalent components -/

/-- Two purifications which describe the same state, as far as the probabilities and the kinetic energy are
concerned. -/
def Comp.Same (C C' : Comp d q s n) : Prop := C.law = C'.law ∧ C.kinetic = C'.kinetic

lemma Comp.Same.energy {C C' : Comp d q s n} (h : C.Same C') (ħ : ℝ) {w : X d → ℝ≥0∞}
    (hw : Measurable w) : C.energy ħ w = C'.energy ħ w := by
  unfold Comp.energy
  rw [h.2, Comp.cost_congr hw h.1]

lemma GC.IsMinimizer.congr {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ Γ' : GC d q s}
    (h : Γ.IsMinimizer ħ w) (hS : ∀ n, (Γ n).Same (Γ' n)) : Γ'.IsMinimizer ħ w ∧ Γ'.dens = Γ.dens := by
  have h1 : Γ'.tot = Γ.tot := tsum_congr fun n => (Comp.trace_congr (hS n).1).symm
  have h2 : Γ'.dens = Γ.dens := by
    unfold GC.dens; congr 1; ext1 n; exact (Comp.dens_congr (hS n).1).symm
  have h3 : Γ'.energy ħ w = Γ.energy ħ w := by
    rw [GC.energy_eq_tsum, GC.energy_eq_tsum]
    exact tsum_congr fun n => ((hS n).energy ħ hw).symm
  exact ⟨⟨h1.trans h.tot_eq, by rw [h2]; exact h.dens_fin, by rw [h3]; exact h.energy_fin,
    fun R hR hR' => by rw [h3]; exact h.min R hR (hR'.trans h2)⟩, h2⟩

lemma GC.IsMinimizer.upd {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ : GC d q s}
    (h : Γ.IsMinimizer ħ w) {C : Comp d q s n} (hC : (Γ n).Same C) :
    (Γ.upd n C).IsMinimizer ħ w ∧ (Γ.upd n C).dens = Γ.dens := by
  refine h.congr hw fun m => ?_
  by_cases hm : m = n
  · subst hm; rw [GC.upd_same]; exact hC
  · rw [GC.upd_ne _ _ hm]; exact ⟨rfl, rfl⟩

/-- `C ≥ ε D`. -/
def Comp.HasPart (C : Comp d q s n) (ε : ℝ≥0) (D : Comp d q s n) : Prop :=
  ∃ A : Comp d q s n, C.Same (A.add (D.smul ε))

/-! ### Real wave functions -/

lemma enorm_ofReal_sq (a : ℝ) : ‖(a : ℂ)‖ₑ ^ 2 = ‖a‖ₑ ^ 2 := by
  rw [Flow.enorm_sq_eq_ofReal, Flow.enorm_sq_eq_ofReal, Complex.norm_real]

lemma Flow.energy_ofReal {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} (τ : Flow Z ν) (f : Z → ℝ) :
    τ.energy (fun z => (f z : ℂ)) = τ.energy f := by
  unfold Flow.energy Flow.quot Flow.incr
  congr 1; ext1 k; congr 1
  refine lintegral_congr fun z => ?_
  rw [← Complex.ofReal_sub]
  exact enorm_ofReal_sq _

lemma Stat.sgn_cases (s : Stat) (π : Equiv.Perm (Fin n)) : s.sgn π = 1 ∨ s.sgn π = -1 := by
  cases s
  · exact Or.inl rfl
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · left; simp [Stat.sgn, h]
    · right; simp [Stat.sgn, h]

/-- A normalizable real wave function with the symmetry of the statistics. -/
structure RealWave (s : Stat) (Ψ : (Fin n → Pt d q) → ℝ) : Prop where
  meas : Measurable Ψ
  sym : s.Sym fun z => (Ψ z : ℂ)
  fin : ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) ≠ ∞

lemma RealWave.fin' {Ψ : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) :
    ∫⁻ z, ‖(Ψ z : ℂ)‖ₑ ^ 2 ∂(confMeas d q (Fin n)) ≠ ∞ := by
  simpa only [enorm_ofReal_sq] using h.fin

/-- The component `|Ψ⟩⟨Ψ|`. -/
noncomputable def RealWave.comp {Ψ : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) : Comp d q s n :=
  Comp.pure (fun z => (Ψ z : ℂ)) (Complex.measurable_ofReal.comp h.meas) h.sym h.fin'

lemma RealWave.law {Ψ : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) :
    h.comp.law = (confMeas d q (Fin n)).withDensity fun z => ENNReal.ofReal (Ψ z ^ 2) := by
  unfold RealWave.comp
  rw [Comp.law_pure]
  congr 1; ext1 z
  rw [enorm_ofReal_sq, Flow.enorm_real_sq]

lemma RealWave.kinetic {Ψ : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) :
    h.comp.kinetic = ∑ i, ∑ c, (partFlow d q (Fin n) i (coord c)).energy Ψ := by
  unfold RealWave.comp
  rw [Comp.kinetic_pure]
  simp only [Flow.energy_ofReal]

lemma RealWave.sym_real {Ψ : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) (π : Equiv.Perm (Fin n))
    (z : Fin n → Pt d q) :
    (s.sgn π = 1 → Ψ (z ∘ π) = Ψ z) ∧ (s.sgn π = -1 → Ψ (z ∘ π) = -Ψ z) := by
  have h1 : (Ψ (z ∘ π) : ℂ) = s.sgn π * (Ψ z : ℂ) := h.sym π z
  constructor
  · intro h3
    rw [h3, one_mul] at h1
    exact_mod_cast h1
  · intro h3
    rw [h3, neg_one_mul] at h1
    exact_mod_cast h1

lemma polF_neg (w : ℂ) : polF (-w) = -polF w := by
  unfold polF
  rw [Complex.neg_re, Complex.neg_im, norm_neg, ← neg_add, Left.sign_neg]
  simp

/-- `sgn(Ψ+Ψ') √(Ψ²+Ψ'²)` has the same symmetry. -/
lemma RealWave.pol {Ψ Ψ' : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) (h' : RealWave s Ψ')
    (hp : ∀ z, 0 ≤ Ψ z * Ψ' z) : RealWave s (Flow.pol Ψ Ψ') where
  meas := measurable_polF.comp (Flow.measurable_cpl h.meas h'.meas)
  sym := fun π z => by
    show (polF (Flow.cpl Ψ Ψ' (z ∘ π)) : ℂ) = s.sgn π * (polF (Flow.cpl Ψ Ψ' z) : ℂ)
    rcases s.sgn_cases π with h3 | h3
    · have e : Flow.cpl Ψ Ψ' (z ∘ π) = Flow.cpl Ψ Ψ' z := by
        unfold Flow.cpl; rw [(h.sym_real π z).1 h3, (h'.sym_real π z).1 h3]
      rw [e, h3, one_mul]
    · have e : Flow.cpl Ψ Ψ' (z ∘ π) = -Flow.cpl Ψ Ψ' z := by
        unfold Flow.cpl; rw [(h.sym_real π z).2 h3, (h'.sym_real π z).2 h3]; exact Complex.ext rfl rfl
      rw [e, polF_neg, h3]; simp
  fin := by
    have e : ∫⁻ z, ‖Flow.pol Ψ Ψ' z‖ₑ ^ 2 ∂(confMeas d q (Fin n))
        = ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) + ∫⁻ z, ‖Ψ' z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) := by
      rw [← lintegral_add_left (h.meas.eNorm.pow_const 2)]
      refine lintegral_congr fun z => ?_
      rw [Flow.enorm_real_sq, Flow.enorm_real_sq, Flow.enorm_real_sq, Flow.pol_sq hp,
        ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [e]; exact ENNReal.add_ne_top.2 ⟨h.fin, h'.fin⟩

lemma RealWave.pol_law {Ψ Ψ' : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) (h' : RealWave s Ψ')
    (hp : ∀ z, 0 ≤ Ψ z * Ψ' z) : (h.pol h' hp).comp.law = h.comp.law + h'.comp.law := by
  rw [RealWave.law, RealWave.law, RealWave.law, ← withDensity_add_left (by have := h.meas; fun_prop)]
  congr 1; ext1 z
  rw [Pi.add_apply, Flow.pol_sq hp, ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The total defect. -/
noncomputable def totDefect (Ψ Ψ' : (Fin n → Pt d q) → ℝ) : ℝ≥0∞ :=
  ∑ i, ∑ c, ∫⁻ z, ENNReal.ofReal ((partFlow d q (Fin n) i (coord c)).defect Ψ Ψ' z) ∂(confMeas d q (Fin n))

lemma RealWave.reg {Ψ : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) (hk : h.comp.kinetic ≠ ∞) :
    ConfReg Ψ := by
  intro i c
  refine ⟨h.meas, h.fin, fun h1 => hk ?_⟩
  rw [h.kinetic, ENNReal.sum_eq_top]
  exact ⟨i, Finset.mem_univ _, ENNReal.sum_eq_top.2 ⟨c, Finset.mem_univ _, h1⟩⟩

lemma RealWave.pol_kinetic {Ψ Ψ' : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) (h' : RealWave s Ψ')
    (hp : ∀ z, 0 ≤ Ψ z * Ψ' z) (hk : ConfReg Ψ) (hk' : ConfReg Ψ') :
    (h.pol h' hp).comp.kinetic + totDefect Ψ Ψ' = h.comp.kinetic + h'.comp.kinetic := by
  rw [RealWave.kinetic, RealWave.kinetic, RealWave.kinetic]
  unfold totDefect
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ =>
    (hk i c).energy_pol (hk' i c) hp

lemma Comp.kinetic_ne_top_of_energy {C : Comp d q s n} {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞}
    (h : C.energy ħ w ≠ ∞) : C.kinetic ≠ ∞ := by
  intro h1
  apply h
  unfold Comp.energy
  rw [h1, ENNReal.mul_top, top_add]
  simpa using hħ

/-- **Nodes of the optimizers**, case of functions with `Ψ Ψ' ≥ 0` everywhere. -/
lemma nodes_aux {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ Γ' : GC d q s}
    (h : Γ.IsMinimizer ħ w) (h' : Γ'.IsMinimizer ħ w) (hρ : Γ'.dens = Γ.dens)
    {Ψ Ψ' : (Fin n → Pt d q) → ℝ} (hΨ : RealWave s Ψ) (hΨ' : RealWave s Ψ') {ε : ℝ≥0} (hε : ε ≠ 0)
    (hA : (Γ n).HasPart ε hΨ.comp) (hA' : (Γ' n).HasPart ε hΨ'.comp) (hp : ∀ z, 0 ≤ Ψ z * Ψ' z) :
    ConfReg Ψ ∧ ConfReg Ψ' ∧ ∀ i c, ∀ᵐ z ∂(confMeas d q (Fin n)),
      Ψ z * pd i c Ψ' z = Ψ' z * pd i c Ψ z := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨A', hA'⟩ := hA'
  obtain ⟨m1, r1⟩ := h.upd hw hA
  obtain ⟨m2, r2⟩ := h'.upd hw hA'
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by simpa using hε
  have e1 : (hΨ.comp.smul ε).energy ħ w ≠ ∞ := by
    have := m1.comp_energy_ne_top n
    rw [GC.upd_same, Comp.energy_add ħ hw] at this
    exact (ENNReal.add_ne_top.1 this).2
  have e2 : (hΨ'.comp.smul ε).energy ħ w ≠ ∞ := by
    have := m2.comp_energy_ne_top n
    rw [GC.upd_same, Comp.energy_add ħ hw] at this
    exact (ENNReal.add_ne_top.1 this).2
  rw [Comp.energy_smul] at e1 e2
  have e1' : hΨ.comp.energy ħ w ≠ ∞ := fun h1 => e1 (by rw [h1, ENNReal.mul_top hε0])
  have e2' : hΨ'.comp.energy ħ w ≠ ∞ := fun h1 => e2 (by rw [h1, ENNReal.mul_top hε0])
  have k1 := Comp.kinetic_ne_top_of_energy hħ e1'
  have k2 := Comp.kinetic_ne_top_of_energy hħ e2'
  have g1 := hΨ.reg k1
  have g2 := hΨ'.reg k2
  refine ⟨g1, g2, ?_⟩
  have hlaw := hΨ.pol_law hΨ' hp
  have hkin := hΨ.pol_kinetic hΨ' hp g1 g2
  set Φ := (hΨ.pol hΨ' hp).comp with hΦ
  have hlaw' : Φ.law = (hΨ.comp.add hΨ'.comp).law := by rw [hlaw, Comp.law_add]
  have key := m1.two_parts hw m2 (by rw [r1, r2, hρ]) (GC.upd_same Γ n _) (GC.upd_same Γ' n _)
    (R := GC.single n (Φ.smul ε))
    (by rw [GC.tot_single, Comp.trace_smul, Comp.trace_smul, Comp.trace_smul, Comp.trace_congr hlaw',
      Comp.trace_add, mul_add])
    (by rw [GC.dens_single, Comp.dens_smul, Comp.dens_smul, Comp.dens_smul, Comp.dens_congr hlaw',
      Comp.dens_add, smul_add])
  rw [GC.energy_single, Comp.energy_smul, Comp.energy_smul, Comp.energy_smul, ← mul_add,
    ENNReal.mul_le_mul_iff_right hε0 (by simp)] at key
  -- the defect vanishes
  have hc : Φ.cost w = hΨ.comp.cost w + hΨ'.comp.cost w := by
    rw [Comp.cost_congr hw hlaw', Comp.cost_add hw]
  have hħ2 : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by simpa using hħ
  have hT : totDefect Ψ Ψ' = 0 := by
    have h1 : Φ.energy ħ w + ENNReal.ofReal (ħ ^ 2) * totDefect Ψ Ψ'
        = hΨ.comp.energy ħ w + hΨ'.comp.energy ħ w := by
      unfold Comp.energy
      rw [hc]
      calc _ = ENNReal.ofReal (ħ ^ 2) * (Φ.kinetic + totDefect Ψ Ψ')
            + (hΨ.comp.cost w + hΨ'.comp.cost w) := by ring
        _ = _ := by rw [hkin]; ring
    have hfin : Φ.energy ħ w ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨e1', e2'⟩)
      (by rw [← h1]; exact le_self_add)
    have h2 : Φ.energy ħ w + ENNReal.ofReal (ħ ^ 2) * totDefect Ψ Ψ' ≤ Φ.energy ħ w + 0 := by
      rw [h1, add_zero]; exact key
    have h3 := (ENNReal.add_le_add_iff_left hfin).1 h2
    exact (mul_eq_zero.1 (le_antisymm h3 zero_le)).resolve_left hħ2
  intro i c
  have h3 : ∫⁻ z, ENNReal.ofReal ((partFlow d q (Fin n) i (coord c)).defect Ψ Ψ' z)
      ∂(confMeas d q (Fin n)) = 0 :=
    (Finset.sum_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 hT) i (Finset.mem_univ _))) c (Finset.mem_univ _)
  rw [lintegral_eq_zero_iff (Flow.measurable_defect hΨ.meas hΨ'.meas).ennreal_ofReal] at h3
  filter_upwards [h3] with z hz
  have h4 : (partFlow d q (Fin n) i (coord c)).defect Ψ Ψ' z ≤ 0 := ENNReal.ofReal_eq_zero.1 hz
  unfold Flow.defect at h4
  rcases (add_nonneg (sq_nonneg (Ψ z)) (sq_nonneg (Ψ' z))).eq_or_lt with h5 | h5
  · have h6 : Ψ z = 0 := by nlinarith [sq_nonneg (Ψ z), sq_nonneg (Ψ' z)]
    have h7 : Ψ' z = 0 := by nlinarith [sq_nonneg (Ψ z), sq_nonneg (Ψ' z)]
    rw [h6, h7]; simp
  · rw [div_le_iff₀ h5, zero_mul] at h4
    have h6 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 (sq_nonneg _))
    exact sub_eq_zero.1 h6

/-! ### Parts of minimizers -/

lemma Comp.Same.refl (C : Comp d q s n) : C.Same C := ⟨rfl, rfl⟩

lemma Comp.Same.symm {C C' : Comp d q s n} (h : C.Same C') : C'.Same C := ⟨h.1.symm, h.2.symm⟩

lemma Comp.Same.trans {C C' C'' : Comp d q s n} (h : C.Same C') (h' : C'.Same C'') : C.Same C'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

lemma Comp.Same.add {A A' B B' : Comp d q s n} (h : A.Same A') (h' : B.Same B') :
    (A.add B).Same (A'.add B') :=
  ⟨by rw [Comp.law_add, Comp.law_add, h.1, h'.1], by rw [Comp.kinetic_add, Comp.kinetic_add, h.2, h'.2]⟩

lemma Comp.Same.smul {A A' : Comp d q s n} (h : A.Same A') (c : ℝ≥0) : (A.smul c).Same (A'.smul c) :=
  ⟨by rw [Comp.law_smul, Comp.law_smul, h.1], by rw [Comp.kinetic_smul, Comp.kinetic_smul, h.2]⟩

lemma Comp.HasPart.congr {C D D' : Comp d q s n} {ε : ℝ≥0} (h : C.HasPart ε D) (hD : D.Same D') :
    C.HasPart ε D' := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, hA.trans ((Comp.Same.refl A).add (hD.smul ε))⟩

lemma Comp.HasPart.of_add_left {C D D' : Comp d q s n} {ε : ℝ≥0} (h : C.HasPart ε (D.add D')) :
    C.HasPart ε D := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A.add (D'.smul ε), hA.trans ⟨?_, ?_⟩⟩
  · simp only [Comp.law_add, Comp.law_smul, smul_add]; abel
  · simp only [Comp.kinetic_add, Comp.kinetic_smul]; ring

lemma Comp.HasPart.of_add_right {C D D' : Comp d q s n} {ε : ℝ≥0} (h : C.HasPart ε (D.add D')) :
    C.HasPart ε D' := by
  refine Comp.HasPart.of_add_left (D := D') (D' := D) (h.congr ⟨?_, ?_⟩)
  · rw [Comp.law_add, Comp.law_add, add_comm]
  · rw [Comp.kinetic_add, Comp.kinetic_add, add_comm]

/-- **Every part of a minimizer is optimal** for its own density. -/
theorem GC.IsMinimizer.of_part {ħ : ℝ} {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ : GC d q s}
    (h : Γ.IsMinimizer ħ w) {ε : ℝ≥0} (hε : ε ≠ 0) {D : Comp d q s n} (hD : (Γ n).HasPart ε D)
    (hT : D.trace ≠ 0) : (GC.single n (D.smul D.trace.toNNReal⁻¹)).IsMinimizer ħ w := by
  obtain ⟨A, hA⟩ := hD
  obtain ⟨m1, -⟩ := h.upd hw hA
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by simpa using hε
  set t := D.trace.toNNReal with ht
  have ht' : (t : ℝ≥0∞) = D.trace := ENNReal.coe_toNNReal D.trace_ne_top
  have ht0 : t ≠ 0 := by intro h0; rw [h0] at ht'; exact hT ht'.symm
  have ht1 : (t : ℝ≥0∞) ≠ 0 := by simpa using ht0
  have hinv : ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * t = 1 := by
    rw [← ENNReal.coe_mul, inv_mul_cancel₀ ht0]; rfl
  have e1 : D.energy ħ w ≠ ∞ := by
    have := m1.comp_energy_ne_top n
    rw [GC.upd_same, Comp.energy_add ħ hw, Comp.energy_smul] at this
    exact fun h1 => (ENNReal.add_ne_top.1 this).2 (by rw [h1, ENNReal.mul_top hε0])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [GC.tot_single, Comp.trace_smul, ← ht', hinv]
  · rw [GC.dens_single, Comp.dens_univ, Comp.trace_smul, ← ht', hinv]; simp
  · rw [GC.energy_single, Comp.energy_smul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top e1
  · intro R hR hR'
    rw [GC.dens_single, Comp.dens_smul] at hR'
    rw [GC.energy_single, Comp.energy_smul]
    have key := m1.part hw (GC.upd_same Γ n _) (R := GC.smul (fun _ => ε * t) R)
      (by rw [GC.tot_smul_const, hR, mul_one, Comp.trace_smul, ← ht', ENNReal.coe_mul])
      (by rw [GC.dens_smul_const, hR', Comp.dens_smul, smul_smul, mul_assoc, mul_inv_cancel₀ ht0, mul_one])
    rw [GC.energy_smul_const, Comp.energy_smul, ENNReal.coe_mul, mul_assoc,
      ENNReal.mul_le_mul_iff_right hε0 (by simp)] at key
    calc ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * D.energy ħ w ≤ ((t⁻¹ : ℝ≥0) : ℝ≥0∞) * (t * R.energy ħ w) := by gcongr
      _ = _ := by rw [← mul_assoc, hinv, one_mul]

/-! ### The theorem on the nodes, part (i) -/

lemma RealWave.same_of_ae {Ψ Ψ' : (Fin n → Pt d q) → ℝ} (h : RealWave s Ψ) (h' : RealWave s Ψ')
    (hae : Ψ =ᵐ[confMeas d q (Fin n)] Ψ') : h.comp.Same h'.comp := by
  constructor
  · rw [h.law, h'.law]
    refine withDensity_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]
  · rw [h.kinetic, h'.kinetic]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => Flow.energy_congr_ae _ hae

/-- **Nodes of the optimizers** (i). If `Γ ≥ ε |Ψ⟩⟨Ψ|` and `Γ' ≥ ε |Ψ'⟩⟨Ψ'|` for two minimizers with the same density and
`Ψ Ψ' ≥ 0`, then `Ψ ∂Ψ' = Ψ' ∂Ψ` almost everywhere. -/
theorem nodes {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ Γ' : GC d q s}
    (h : Γ.IsMinimizer ħ w) (h' : Γ'.IsMinimizer ħ w) (hρ : Γ'.dens = Γ.dens)
    {Ψ Ψ' : (Fin n → Pt d q) → ℝ} (hΨ : RealWave s Ψ) (hΨ' : RealWave s Ψ') {ε : ℝ≥0} (hε : ε ≠ 0)
    (hA : (Γ n).HasPart ε hΨ.comp) (hA' : (Γ' n).HasPart ε hΨ'.comp)
    (hp : ∀ᵐ z ∂(confMeas d q (Fin n)), 0 ≤ Ψ z * Ψ' z) :
    ConfReg Ψ ∧ ConfReg Ψ' ∧ ∀ i c, ∀ᵐ z ∂(confMeas d q (Fin n)),
      Ψ z * pd i c Ψ' z = Ψ' z * pd i c Ψ z := by
  classical
  set Φ : (Fin n → Pt d q) → ℝ := fun z => if Ψ z * Ψ' z < 0 then 0 else Ψ' z with hΦ
  have hae : Ψ' =ᵐ[confMeas d q (Fin n)] Φ := by
    filter_upwards [hp] with z hz
    rw [hΦ]; dsimp only; rw [ite_eq_right (not_lt.2 hz)]
  have hΦm : Measurable Φ :=
    Measurable.ite (measurableSet_lt (hΨ.meas.mul hΨ'.meas) measurable_const) measurable_const hΨ'.meas
  have hΦw : RealWave s Φ := by
    refine ⟨hΦm, fun π z => ?_, ?_⟩
    · show (Φ (z ∘ π) : ℂ) = s.sgn π * (Φ z : ℂ)
      have e : Ψ (z ∘ π) * Ψ' (z ∘ π) = Ψ z * Ψ' z := by
        rcases s.sgn_cases π with h3 | h3
        · rw [(hΨ.sym_real π z).1 h3, (hΨ'.sym_real π z).1 h3]
        · rw [(hΨ.sym_real π z).2 h3, (hΨ'.sym_real π z).2 h3]; ring
      rw [hΦ]
      dsimp only
      rw [e]
      split_ifs
      · simp
      · exact hΨ'.sym π z
    · have e : ∫⁻ z, ‖Φ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) = ∫⁻ z, ‖Ψ' z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) :=
        lintegral_congr_ae (by filter_upwards [hae] with z hz using by rw [hz])
      rw [e]; exact hΨ'.fin
  have hp' : ∀ z, 0 ≤ Ψ z * Φ z := by
    intro z
    rw [hΦ]; dsimp only
    split_ifs with h1
    · simp
    · exact not_lt.1 h1
  obtain ⟨g1, g2, g3⟩ := nodes_aux hħ hw h h' hρ hΨ hΦw hε hA (hA'.congr (hΨ'.same_of_ae hΦw hae)) hp'
  have g4 : ConfReg Ψ' := fun i c => (g2 i c).congr hΨ'.meas hae.symm
  refine ⟨g1, g4, fun i c => ?_⟩
  filter_upwards [g3 i c, hae, (g4 i c).deriv_congr hΦm hae] with z a1 a2 a3
  have a4 : pd i c Ψ' z = pd i c Φ z := a3
  rw [a2, a4]; exact a1

/-- **Nodes of the optimizers** (i), second part. For given spins, `Ψ'` is proportional to `Ψ` on every connected open
set where `Ψ` is continuous and does not vanish. -/
theorem nodes_proportional {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ Γ' : GC d q s}
    (h : Γ.IsMinimizer ħ w) (h' : Γ'.IsMinimizer ħ w) (hρ : Γ'.dens = Γ.dens)
    {Ψ Ψ' : (Fin n → Pt d q) → ℝ} (hΨ : RealWave s Ψ) (hΨ' : RealWave s Ψ') {ε : ℝ≥0} (hε : ε ≠ 0)
    (hA : (Γ n).HasPart ε hΨ.comp) (hA' : (Γ' n).HasPart ε hΨ'.comp)
    (hp : ∀ᵐ z ∂(confMeas d q (Fin n)), 0 ≤ Ψ z * Ψ' z)
    (σ : Fin n → Fin q) {O : Set (Fin n → X d)} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hcont : ContinuousOn (fun x => Ψ (withSpin σ x)) O) (hne : ∀ x ∈ O, Ψ (withSpin σ x) ≠ 0) :
    ∃ a, ∀ᵐ x : Fin n → X d, x ∈ O → Ψ' (withSpin σ x) = a * Ψ (withSpin σ x) := by
  obtain ⟨g1, g2, g3⟩ := nodes hħ hw h h' hρ hΨ hΨ' hε hA hA' hp
  set v : (Fin n → Pt d q) → ℝ := fun z => ‖Ψ z‖ with hv
  have hvr : ConfReg v := fun i c => (g1 i c).norm
  have hvs : ∀ i c, ∀ᵐ z ∂(confMeas d q (Fin n)), v z * pd i c Ψ' z = Ψ' z * pd i c v z := by
    intro i c
    have hF : v = (fun a : ℝ => ‖a‖) ∘ Ψ := rfl
    filter_upwards [g3 i c, Flow.deriv_comp (S := univ) (g1 i c) (fun _ => mem_univ _)
      (F := fun a : ℝ => ‖a‖) (hvr i c), (g1 i c).deriv_eq_zero, (hvr i c).deriv_eq_zero] with z a1 a2 a3 a4
    rcases lt_trichotomy (Ψ z) 0 with h1 | h1 | h1
    · have h2 : HasFDerivWithinAt (fun a : ℝ => ‖a‖) (-ContinuousLinearMap.id ℝ ℝ) univ (Ψ z) := by
        refine ((hasFDerivAt_id (𝕜 := ℝ) (Ψ z)).neg.congr_of_eventuallyEq ?_).hasFDerivWithinAt
        filter_upwards [gt_mem_nhds h1] with x hx
        rw [Real.norm_eq_abs, abs_of_neg hx]; rfl
      have h3 : pd i c v z = -pd i c Ψ z := a2 _ h2
      have h4 : v z = -Ψ z := by rw [hv]; dsimp only; rw [Real.norm_eq_abs, abs_of_neg h1]
      rw [h3, h4]; linarith
    · have h4 : v z = 0 := by rw [hv]; dsimp only; rw [h1, norm_zero]
      have h3 : pd i c v z = 0 := a4 h4
      rw [h3, h4]; ring
    · have h2 : HasFDerivWithinAt (fun a : ℝ => ‖a‖) (ContinuousLinearMap.id ℝ ℝ) univ (Ψ z) := by
        refine ((hasFDerivAt_id (𝕜 := ℝ) (Ψ z)).congr_of_eventuallyEq ?_).hasFDerivWithinAt
        filter_upwards [lt_mem_nhds h1] with x hx
        rw [Real.norm_eq_abs, abs_of_pos hx]; rfl
      have h3 : pd i c v z = pd i c Ψ z := a2 _ h2
      have h4 : v z = Ψ z := by rw [hv]; dsimp only; rw [Real.norm_eq_abs, abs_of_pos h1]
      rw [h3, h4]; exact a1
  obtain ⟨a, ha⟩ := proportional' (f := Ψ') (v := v) g2 hvr (σ := σ) hO hOc (by
    intro x hx
    have h1 : 0 < ‖Ψ (withSpin σ x)‖ := norm_pos_iff.2 (hne x hx)
    have h2 : ContinuousAt (fun x => ‖Ψ (withSpin σ x)‖) x :=
      (hcont.continuousAt (hO.mem_nhds hx)).norm
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.eventually (lt_mem_nhds (half_lt_self h1)))
    exact ⟨r, hr, _, half_pos h1, Eventually.of_forall h3⟩) (fun i c => by
      filter_upwards [hvs i c] with z hz _ using hz)
  -- the sign of `Ψ` is constant
  have hsign : (∀ x ∈ O, 0 < Ψ (withSpin σ x)) ∨ ∀ x ∈ O, Ψ (withSpin σ x) < 0 := by
    by_contra h1
    push Not at h1
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := h1
    obtain ⟨t, ht, ht'⟩ := hOc.intermediate_value hx hy hcont ⟨hx', hy'⟩
    exact hne t ht ht'
  rcases hsign with h1 | h1
  · refine ⟨a, ?_⟩
    filter_upwards [ha] with x hx hxO
    rw [hx hxO, hv]; dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (h1 x hxO)]
  · refine ⟨-a, ?_⟩
    filter_upwards [ha] with x hx hxO
    rw [hx hxO, hv]; dsimp only
    rw [Real.norm_eq_abs, abs_of_neg (h1 x hxO)]; ring

/-! ### Part (ii): cutting along a symmetric set -/

lemma Flow.Reg.neg {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν} {f : Z → ℂ}
    (h : τ.Reg f) : τ.Reg fun z => -f z :=
  h.comp (F := fun a : ℂ => -a) measurable_neg (S := univ) (fun _ => mem_univ _) (mem_univ _) neg_zero
    (K := 1) (LipschitzWith.lipschitzOnWith (LipschitzWith.id.neg))

/-- The energy of the two pieces of a function. -/
lemma Flow.Reg.energy_indicator {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν}
    {f : Z → ℂ} (h : τ.Reg f) {E : Set Z} (hE : τ.Reg (E.indicator f)) :
    τ.Reg (Eᶜ.indicator f) ∧ τ.energy f = τ.energy (E.indicator f) + τ.energy (Eᶜ.indicator f) := by
  have e : Eᶜ.indicator f = fun z => f z + -E.indicator f z := by
    ext1 z
    by_cases hz : z ∈ E
    · rw [indicator_of_notMem (by simpa using hz), indicator_of_mem hz]; ring
    · rw [indicator_of_mem (by simpa using hz), indicator_of_notMem hz]; ring
  have hc : τ.Reg (Eᶜ.indicator f) := by rw [e]; exact h.add hE.neg
  refine ⟨hc, ?_⟩
  rw [← h.lintegral_deriv, ← hE.lintegral_deriv, ← hc.lintegral_deriv,
    ← lintegral_add_left ((measurable_deriv _).eNorm.pow_const 2)]
  have e2 : f = fun z => E.indicator f z + Eᶜ.indicator f z := by
    ext1 z; exact (congrFun (indicator_self_add_compl E f) z).symm
  have h1 : ∀ᵐ z ∂ν, τ.deriv f z = τ.deriv (E.indicator f) z + τ.deriv (Eᶜ.indicator f) z := by
    have := hE.deriv_add hc
    rwa [← e2] at this
  refine lintegral_congr_ae ?_
  filter_upwards [h1, hE.deriv_eq_zero, hc.deriv_eq_zero] with z a1 a2 a3
  rw [a1]
  by_cases hz : z ∈ E
  · rw [a3 (indicator_of_notMem (by simpa using hz) _)]; simp
  · rw [a2 (indicator_of_notMem hz _)]; simp

lemma Stat.Sym.indicator {Ψ : (Fin n → Pt d q) → ℂ} (hs : s.Sym Ψ) {E : Set (Fin n → Pt d q)}
    (hEs : ∀ (π : Equiv.Perm (Fin n)) z, z ∘ π ∈ E ↔ z ∈ E) : s.Sym (E.indicator Ψ) := by
  intro π z
  by_cases hz : z ∈ E
  · rw [indicator_of_mem hz, indicator_of_mem ((hEs π z).2 hz)]; exact hs π z
  · rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz ((hEs π z).1 h)), mul_zero]

lemma lintegral_indicator_sq_ne_top {Ψ : (Fin n → Pt d q) → ℂ}
    (hf : ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) ≠ ∞) (E : Set (Fin n → Pt d q)) :
    ∫⁻ z, ‖E.indicator Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) ≠ ∞ :=
  ne_top_of_le_ne_top hf (lintegral_mono fun z => by
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]; simp)

section cut

variable {Ψ : (Fin n → Pt d q) → ℂ} (hm : Measurable Ψ) (hs : s.Sym Ψ)
  (hf : ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) ≠ ∞)
  {E : Set (Fin n → Pt d q)} (hE : MeasurableSet E)
  (hEs : ∀ (π : Equiv.Perm (Fin n)) z, z ∘ π ∈ E ↔ z ∈ E)

/-- The component `|1_E Ψ⟩⟨1_E Ψ|`. -/
noncomputable def Comp.cut : Comp d q s n :=
  Comp.pure (E.indicator Ψ) (hm.indicator hE) (hs.indicator hEs) (lintegral_indicator_sq_ne_top hf E)

lemma Comp.law_cut : (Comp.cut hm hs hf hE hEs).law
    = (confMeas d q (Fin n)).withDensity fun z => ‖E.indicator Ψ z‖ₑ ^ 2 := Comp.law_pure _ _ _

lemma Comp.kinetic_cut : (Comp.cut hm hs hf hE hEs).kinetic
    = ∑ i, ∑ c, (partFlow d q (Fin n) i (coord c)).energy (E.indicator Ψ) := Comp.kinetic_pure _ _ _

/-- The two pieces have the same probabilities and kinetic energy as the original function. -/
lemma Comp.same_cut (hk : (Comp.pure Ψ hm hs hf).kinetic ≠ ∞)
    (hk' : (Comp.cut hm hs hf hE hEs).kinetic ≠ ∞) :
    (Comp.pure Ψ hm hs hf).Same ((Comp.cut hm hs hf hE hEs).add
      (Comp.cut hm hs hf hE.compl fun π z => not_congr (hEs π z))) := by
  have reg : ∀ {Φ : (Fin n → Pt d q) → ℂ} (h1 : Measurable Φ) (h2 : s.Sym Φ)
      (h3 : ∫⁻ z, ‖Φ z‖ₑ ^ 2 ∂(confMeas d q (Fin n)) ≠ ∞), (Comp.pure Φ h1 h2 h3).kinetic ≠ ∞ →
      ConfReg Φ := by
    intro Φ h1 h2 h3 hk i c
    refine ⟨h1, h3, fun h4 => hk ?_⟩
    rw [Comp.kinetic_pure, ENNReal.sum_eq_top]
    exact ⟨i, Finset.mem_univ _, ENNReal.sum_eq_top.2 ⟨c, Finset.mem_univ _, h4⟩⟩
  have r1 := reg hm hs hf hk
  have r2 := reg _ _ _ hk'
  constructor
  · rw [Comp.law_add]
    rw [Comp.law_pure, Comp.law_cut, Comp.law_cut,
      ← withDensity_add_left ((hm.indicator hE).eNorm.pow_const 2)]
    congr 1; ext1 z
    rw [Pi.add_apply]
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz, indicator_of_notMem (by simpa using hz)]; simp
    · rw [indicator_of_notMem hz, indicator_of_mem (by simpa using hz)]; simp
  · rw [Comp.kinetic_add]
    rw [Comp.kinetic_pure, Comp.kinetic_cut, Comp.kinetic_cut, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => ((r1 i c).energy_indicator (r2 i c)).2

/-- **Nodes of the optimizers** (ii). In a minimizer, `ε |Ψ⟩⟨Ψ|` can be replaced by
`ε |1_E Ψ⟩⟨1_E Ψ| + ε |1_{Eᶜ} Ψ⟩⟨1_{Eᶜ} Ψ|`, and both pieces are optimal. -/
theorem nodes_split {ħ : ℝ} (hħ : ħ ≠ 0) {w : X d → ℝ≥0∞} (hw : Measurable w) {Γ : GC d q s}
    (h : Γ.IsMinimizer ħ w) {ε : ℝ≥0} (hε : ε ≠ 0) (hA : (Γ n).HasPart ε (Comp.pure Ψ hm hs hf))
    (hk : (Comp.cut hm hs hf hE hEs).kinetic ≠ ∞) :
    let a := Comp.cut hm hs hf hE hEs
    let b := Comp.cut hm hs hf hE.compl fun π z => not_congr (hEs π z)
    (∀ A : Comp d q s n, (Γ n).Same (A.add ((Comp.pure Ψ hm hs hf).smul ε)) →
      (Γ.upd n (A.add ((a.add b).smul ε))).IsMinimizer ħ w ∧
        (Γ.upd n (A.add ((a.add b).smul ε))).dens = Γ.dens) ∧
    (a.trace ≠ 0 → (GC.single n (a.smul a.trace.toNNReal⁻¹)).IsMinimizer ħ w) ∧
    (b.trace ≠ 0 → (GC.single n (b.smul b.trace.toNNReal⁻¹)).IsMinimizer ħ w) := by
  intro a b
  have hk1 : (Comp.pure Ψ hm hs hf).kinetic ≠ ∞ := by
    obtain ⟨A, hA⟩ := hA
    obtain ⟨m1, -⟩ := h.upd hw hA
    have := m1.comp_energy_ne_top n
    rw [GC.upd_same, Comp.energy_add ħ hw, Comp.energy_smul] at this
    refine Comp.kinetic_ne_top_of_energy hħ (w := w) fun h1 => (ENNReal.add_ne_top.1 this).2 ?_
    rw [h1, ENNReal.mul_top (by simpa using hε)]
  have hS : (Comp.pure Ψ hm hs hf).Same (a.add b) := Comp.same_cut hm hs hf hE hEs hk1 hk
  refine ⟨fun A hA' => h.upd hw (hA'.trans ((Comp.Same.refl A).add (hS.smul ε))), ?_, ?_⟩
  · exact h.of_part hw hε (hA.congr hS).of_add_left
  · exact h.of_part hw hε (hA.congr hS).of_add_right

end cut

end GCOT
