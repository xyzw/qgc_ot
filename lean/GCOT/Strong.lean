import GCOT.ExistFermi
import GCOT.Convex

/-!
# The strongly quantum limit

For `ħ → ∞` the energy is `ħ² 𝒯₀(ρ) + m₀(ρ) + o(1)`, with `𝒯₀(ρ)` the smallest kinetic energy of the states with density `ρ` and
`m₀(ρ)` the smallest cost of the states which have this kinetic energy. Optimizers converge, along subsequences, to the optimizers of
this limit problem. This is `thm:fer_limit` (i) for fermions. The argument is the same for bosons.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

variable {d q : ℕ} {s : Stat}

/-- The smallest kinetic energy `𝒯₀(ρ)`. -/
noncomputable def T0 (d q : ℕ) (s : Stat) (ρ : Measure (X d)) : ℝ≥0∞ :=
  ⨅ (Γ : GC d q s) (_ : Γ.tot = 1) (_ : Γ.dens = ρ), Γ.kinetic

/-- The smallest cost of the states with the smallest kinetic energy. -/
noncomputable def m0 (d q : ℕ) (s : Stat) (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) (ρ : Measure (X d)) : ℝ≥0∞ :=
  ⨅ (Γ : GC d q s) (_ : Γ.tot = 1) (_ : Γ.dens = ρ) (_ : Γ.kinetic = T0 d q s ρ), Γ.costE c

variable {ρ : Measure (X d)} {c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞}

lemma T0_le {Γ : GC d q s} (ht : Γ.tot = 1) (hd : Γ.dens = ρ) : T0 d q s ρ ≤ Γ.kinetic :=
  iInf_le_of_le Γ (iInf_le_of_le ht (iInf_le _ hd))

lemma m0_le {Γ : GC d q s} (ht : Γ.tot = 1) (hd : Γ.dens = ρ) (hk : Γ.kinetic = T0 d q s ρ) : m0 d q s c ρ ≤ Γ.costE c :=
  iInf_le_of_le Γ (iInf_le_of_le ht (iInf_le_of_le hd (iInf_le _ hk)))

lemma universalE_le {Γ : GC d q s} (ht : Γ.tot = 1) (hd : Γ.dens = ρ) (ħ : ℝ) : universalE d q s ħ c ρ ≤ Γ.energyE ħ c :=
  iInf_le_of_le Γ (iInf_le_of_le ht (iInf_le _ hd))

/-- The lower bound by the kinetic energy. -/
lemma kinetic_le_universalE (ħ : ℝ) : ENNReal.ofReal (ħ ^ 2) * T0 d q s ρ ≤ universalE d q s ħ c ρ := by
  refine le_iInf fun Γ => le_iInf fun ht => le_iInf fun hd => ?_
  exact (mul_le_mul_right (T0_le ht hd) _).trans le_self_add

/-- The upper bound. -/
lemma universalE_sub_le (ħ : ℝ) : universalE d q s ħ c ρ - ENNReal.ofReal (ħ ^ 2) * T0 d q s ρ ≤ m0 d q s c ρ := by
  refine le_iInf fun Γ => le_iInf fun ht => le_iInf fun hd => le_iInf fun hk => ?_
  rw [tsub_le_iff_left]
  refine (universalE_le ht hd ħ).trans ?_
  unfold GC.energyE
  rw [hk]

lemma universalE_le_m0 (ħ : ℝ) : universalE d q s ħ c ρ ≤ ENNReal.ofReal (ħ ^ 2) * T0 d q s ρ + m0 d q s c ρ :=
  tsub_le_iff_left.1 (universalE_sub_le ħ)

/-- The excess of an almost optimal state. -/
lemma excess_le (hT : T0 d q s ρ ≠ ∞) {Γ : GC d q s} (ht : Γ.tot = 1) (hd : Γ.dens = ρ) {ħ : ℝ} (hħ : ħ ≠ 0) {a : ℝ≥0∞}
    (hΓ : Γ.energyE ħ c ≤ ENNReal.ofReal (ħ ^ 2) * T0 d q s ρ + a) :
    Γ.costE c ≤ a ∧ Γ.kinetic ≤ T0 d q s ρ + a / ENNReal.ofReal (ħ ^ 2) := by
  have hħ2 : ENNReal.ofReal (ħ ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hħ
  have hf : ENNReal.ofReal (ħ ^ 2) * T0 d q s ρ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT
  constructor
  · refine (ENNReal.add_le_add_iff_left hf).1 (le_trans ?_ hΓ)
    unfold GC.energyE
    exact add_le_add_left (mul_le_mul_right (T0_le ht hd) _) _
  · have h1 : ENNReal.ofReal (ħ ^ 2) * Γ.kinetic ≤ ENNReal.ofReal (ħ ^ 2) * (T0 d q s ρ + a / ENNReal.ofReal (ħ ^ 2)) := by
      rw [mul_add, ENNReal.mul_div_cancel hħ2 ENNReal.ofReal_ne_top]
      exact le_self_add.trans hΓ
    exact (ENNReal.mul_le_mul_iff_right hħ2 ENNReal.ofReal_ne_top).1 h1

/-- The tightness of the states with bounded kinetic energies and costs. It holds for all fermionic states, and for bosons when the cost is
super-stable. -/
def Tight (d q : ℕ) (s : Stat) (c : (n : ℕ) → (Fin n → X d) → ℝ≥0∞) (ρ : Measure (X d)) : Prop :=
  ∀ T E : ℝ≥0∞, T ≠ ∞ → E ≠ ∞ → ∀ Γ : ℕ → GC d q s, (∀ k, (Γ k).tot = 1) → (∀ k, (Γ k).dens = ρ) → (∀ k, (Γ k).kinetic ≤ T) →
    (∀ k, (Γ k).costE c ≤ E) → GC.Tail ρ Γ

lemma tight_fermion (hρ : ρ univ ≠ ∞) : Tight d q .fermion c ρ := fun _ _ hT _ _ _ hd hk _ => GC.tail_fermion hρ hT hd hk

lemma tight_superStable (hρ : ρ univ ≠ ∞) (hcm : ∀ n, Measurable (c n)) (hc : SuperStable c) : Tight d q s c ρ :=
  fun _ _ _ hE _ _ hd _ hcE => GC.tail_superStable hρ hE hd hcm hc hcE

lemma tendsto_ofReal_sq {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) : Tendsto (fun k => ENNReal.ofReal (h k ^ 2)) atTop (𝓝 ∞) :=
  ENNReal.tendsto_ofReal_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp hh)

/-- **The limit of almost optimal states.** -/
theorem strong_core (hρ : ρ univ ≠ ∞) (hcm : ∀ n, Measurable (c n)) (hti : Tight d q s c ρ) (hT : T0 d q s ρ ≠ ∞)
    (hm : m0 d q s c ρ ≠ ∞) {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) {Γ : ℕ → GC d q s} (ht : ∀ k, (Γ k).tot = 1)
    (hd : ∀ k, (Γ k).dens = ρ) {ε : ℕ → ℝ≥0∞} (hε1 : ∀ k, ε k ≤ 1) (hε : Tendsto ε atTop (𝓝 0))
    (hΓ : ∀ k, (Γ k).energyE (h k) c ≤ universalE d q s (h k) c ρ + ε k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ' : GC d q s, (∀ n, Comp.Lim (fun k => Γ (φ k) n) (Γ' n)) ∧ Γ'.tot = 1 ∧ Γ'.dens = ρ ∧
      Γ'.kinetic = T0 d q s ρ ∧ Γ'.costE c = m0 d q s c ρ ∧
      Tendsto (fun k => (Γ (φ k)).costE c) atTop (𝓝 (m0 d q s c ρ)) ∧ Tendsto (fun k => (Γ (φ k)).kinetic) atTop (𝓝 (T0 d q s ρ)) := by
  set m := m0 d q s c ρ with hmdef
  set T := T0 d q s ρ with hTdef
  have hm1 : m + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hm, ENNReal.one_ne_top⟩
  -- we may assume that `ħ ≥ 1`
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hh.eventually_ge_atTop 1)
  set Γ₁ := fun k => Γ (k + k₀) with hΓ₁
  have hh1 : ∀ k, 1 ≤ h (k + k₀) := fun k => hk₀ _ (Nat.le_add_left _ _)
  have hcost : ∀ k, (Γ₁ k).costE c ≤ m + ε (k + k₀) ∧ (Γ₁ k).kinetic ≤ T + (m + ε (k + k₀)) / ENNReal.ofReal (h (k + k₀) ^ 2) := fun k => by
    refine excess_le hT (ht _) (hd _) (zero_lt_one.trans_le (hh1 k)).ne' ?_
    refine (hΓ (k + k₀)).trans ?_
    rw [← add_assoc]
    exact add_le_add_left (universalE_le_m0 _) _
  have hshift : Tendsto (fun k : ℕ => k + k₀) atTop atTop := tendsto_add_atTop_nat k₀
  have hc1 : ∀ k, (Γ₁ k).costE c ≤ m + 1 := fun k => (hcost k).1.trans (by gcongr; exact hε1 _)
  have hk1 : ∀ k, (Γ₁ k).kinetic ≤ T + (m + 1) := fun k => by
    refine (hcost k).2.trans ?_
    gcongr
    refine ENNReal.div_le_of_le_mul ?_
    refine (add_le_add_right (hε1 _) _).trans (le_mul_of_one_le_right' ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (hh1 k))
  have hT1 : T + (m + 1) ≠ ∞ := ENNReal.add_ne_top.2 ⟨hT, hm1⟩
  obtain ⟨φ, hφ, Γ', hL, h1, h2, h3, h4⟩ := GC.exists_limit hρ hT1 (Γ := Γ₁) (fun k => ht _) (fun k => hd _) hk1
    (hti _ _ hT1 hm1 _ (fun k => ht _) (fun k => hd _) hk1 hc1)
  have hlimc : Tendsto (fun k => m + ε (φ k + k₀)) atTop (𝓝 m) := by
    have := (hε.comp (hshift.comp hφ.tendsto_atTop)).const_add m
    simpa using this
  have hlimk : Tendsto (fun k => T + (m + ε (φ k + k₀)) / ENNReal.ofReal (h (φ k + k₀) ^ 2)) atTop (𝓝 T) := by
    have a1 : Tendsto (fun k => (ENNReal.ofReal (h (φ k + k₀) ^ 2))⁻¹) atTop (𝓝 0) := by
      rw [← ENNReal.inv_top]
      exact (tendsto_ofReal_sq (hh.comp (hshift.comp hφ.tendsto_atTop))).inv
    have a2 := ENNReal.Tendsto.mul hlimc (Or.inr ENNReal.zero_ne_top) a1 (Or.inr hm)
    have a3 := a2.const_add T
    simpa [div_eq_mul_inv] using a3
  have e1 : Γ'.kinetic = T := le_antisymm (h3.trans ((liminf_le_liminf (Eventually.of_forall fun k => (hcost (φ k)).2)).trans hlimk.liminf_eq.le))
    (T0_le h1 h2)
  have e2 : Γ'.costE c ≤ liminf (fun k => (Γ₁ (φ k)).costE c) atTop := h4 c hcm
  have e3 : m ≤ Γ'.costE c := m0_le h1 h2 e1
  have e4 : limsup (fun k => (Γ₁ (φ k)).costE c) atTop ≤ m :=
    (limsup_le_limsup (Eventually.of_forall fun k => (hcost (φ k)).1)).trans hlimc.limsup_eq.le
  have e5 : limsup (fun k => (Γ₁ (φ k)).kinetic) atTop ≤ T :=
    (limsup_le_limsup (Eventually.of_forall fun k => (hcost (φ k)).2)).trans hlimk.limsup_eq.le
  have e6 : T ≤ liminf (fun k => (Γ₁ (φ k)).kinetic) atTop := e1 ▸ h3
  have hφ' : StrictMono fun k => φ k + k₀ := fun a b hab => Nat.add_lt_add_right (hφ hab) _
  refine ⟨fun k => φ k + k₀, hφ', Γ', hL, h1, h2, e1, ?_, ?_, ?_⟩
  · exact le_antisymm (e2.trans ((liminf_le_limsup).trans e4)) e3
  · exact tendsto_of_le_liminf_of_limsup_le (e3.trans e2) e4
  · exact tendsto_of_le_liminf_of_limsup_le e6 e5

lemma exists_almost {ħ : ℝ} (hF : universalE d q s ħ c ρ ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Γ : GC d q s, Γ.tot = 1 ∧ Γ.dens = ρ ∧ Γ.energyE ħ c ≤ universalE d q s ħ c ρ + ε := by
  have h1 := ENNReal.lt_add_right hF hε
  nth_rewrite 1 [universalE] at h1
  simp only [iInf_lt_iff] at h1
  obtain ⟨Γ, a1, a2, a3⟩ := h1
  exact ⟨Γ, a1, a2, a3.le⟩

lemma universalE_ne_top (hT : T0 d q s ρ ≠ ∞) (hm : m0 d q s c ρ ≠ ∞) (ħ : ℝ) : universalE d q s ħ c ρ ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT, hm⟩) (universalE_le_m0 ħ)

/-- **The limit of the energy.** -/
theorem strong_energy (hρ : ρ univ ≠ ∞) (hcm : ∀ n, Measurable (c n)) (hti : Tight d q s c ρ) (hT : T0 d q s ρ ≠ ∞)
    (hm : m0 d q s c ρ ≠ ∞) :
    Tendsto (fun ħ : ℝ => universalE d q s ħ c ρ - ENNReal.ofReal (ħ ^ 2) * T0 d q s ρ) atTop (𝓝 (m0 d q s c ρ)) := by
  refine tendsto_of_subseq_tendsto fun h hh => ?_
  set ε : ℕ → ℝ≥0∞ := fun k => ((k : ℝ≥0∞) + 1)⁻¹ with hεdef
  have hε0 : ∀ k, ε k ≠ 0 := fun k => ENNReal.inv_ne_zero.2 (by finiteness)
  have hε1 : ∀ k, ε k ≤ 1 := fun k => ENNReal.inv_le_one.2 le_add_self
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun k => ?_
    simp [hεdef]
  choose Γ g1 g2 g3 using fun k => exists_almost (universalE_ne_top (c := c) hT hm (h k)) (hε0 k)
  obtain ⟨φ, hφ, Γ', -, -, -, -, -, h5, -⟩ := strong_core hρ hcm hti hT hm hh g1 g2 hε1 hε g3
  refine ⟨φ, ?_⟩
  have hlow : Tendsto (fun k => (Γ (φ k)).costE c - ε (φ k)) atTop (𝓝 (m0 d q s c ρ)) := by
    have := ENNReal.Tendsto.sub h5 (hε.comp hφ.tendsto_atTop) (Or.inl hm)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k => ?_) fun k => universalE_sub_le _
  show (Γ (φ k)).costE c - ε (φ k) ≤ _
  have hf : ENNReal.ofReal (h (φ k) ^ 2) * T0 d q s ρ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT
  rw [tsub_le_iff_right]
  have k1 : ENNReal.ofReal (h (φ k) ^ 2) * T0 d q s ρ + (Γ (φ k)).costE c ≤ universalE d q s (h (φ k)) c ρ + ε (φ k) :=
    (add_le_add_left (mul_le_mul_right (T0_le (g1 _) (g2 _)) _) _).trans (g3 (φ k))
  have k2 := kinetic_le_universalE (d := d) (q := q) (s := s) (c := c) (ρ := ρ) (h (φ k))
  rw [← ENNReal.add_le_add_iff_left hf, ← add_assoc, add_tsub_cancel_of_le k2]
  exact k1

/-- **The limit of the optimizers.** -/
theorem strong_limit (hρ : ρ univ ≠ ∞) (hcm : ∀ n, Measurable (c n)) (hti : Tight d q s c ρ) (hT : T0 d q s ρ ≠ ∞)
    (hm : m0 d q s c ρ ≠ ∞) {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) {Γ : ℕ → GC d q s} (ht : ∀ k, (Γ k).tot = 1)
    (hd : ∀ k, (Γ k).dens = ρ) (hΓ : ∀ k, (Γ k).energyE (h k) c = universalE d q s (h k) c ρ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ' : GC d q s, (∀ n, Comp.Lim (fun k => Γ (φ k) n) (Γ' n)) ∧ Γ'.tot = 1 ∧ Γ'.dens = ρ ∧
      Γ'.kinetic = T0 d q s ρ ∧ Γ'.costE c = m0 d q s c ρ := by
  obtain ⟨φ, hφ, Γ', a1, a2, a3, a4, a5, -, -⟩ := strong_core hρ hcm hti hT hm hh ht hd (ε := fun _ => 0) (fun _ => zero_le)
    tendsto_const_nhds fun k => by rw [add_zero]; exact (hΓ k).le
  exact ⟨φ, hφ, Γ', a1, a2, a3, a4, a5⟩

/-- The smallest kinetic energy is attained. -/
theorem exists_T0_fermion (hρ : ρ univ ≠ ∞) (hT : T0 d q .fermion ρ ≠ ∞) :
    ∃ Γ : GC d q .fermion, Γ.tot = 1 ∧ Γ.dens = ρ ∧ Γ.kinetic = T0 d q .fermion ρ := by
  have e : ∀ Γ : GC d q .fermion, Γ.energyE 1 (fun _ _ => 0) = Γ.kinetic := fun Γ => by
    unfold GC.energyE GC.costE Comp.ex expect; simp
  have e' : universalE d q .fermion 1 (fun _ _ => 0) ρ = T0 d q .fermion ρ := by unfold universalE T0; simp only [e]
  obtain ⟨Γ, a1, a2, a3⟩ := exists_minimizer_fermion hρ one_ne_zero (c := fun _ _ => 0) (fun _ => measurable_const) (by rwa [e'])
  exact ⟨Γ, a1, a2, by rw [← e, a3, e']⟩

/-- **The strongly quantum limit for fermions** (`thm:fer_limit` (i)), for general costs. The finiteness of `𝒯₀(ρ)` and of the limit is an
assumption here. It is proved for pairwise costs in `GCOT.FerFinal` with the quasi-free states, see `fer_limit_i`. -/
theorem fer_limit (hρ : ρ univ ≠ ∞) (hcm : ∀ n, Measurable (c n)) (hT : T0 d q .fermion ρ ≠ ∞) (hm : m0 d q .fermion c ρ ≠ ∞) :
    Tendsto (fun ħ : ℝ => universalE d q .fermion ħ c ρ - ENNReal.ofReal (ħ ^ 2) * T0 d q .fermion ρ) atTop (𝓝 (m0 d q .fermion c ρ)) ∧
    (∃ Γ : GC d q .fermion, Γ.tot = 1 ∧ Γ.dens = ρ ∧ Γ.kinetic = T0 d q .fermion ρ ∧ Γ.costE c = m0 d q .fermion c ρ) ∧
    ∀ (h : ℕ → ℝ), Tendsto h atTop atTop → ∀ Γ : ℕ → GC d q .fermion, (∀ k, (Γ k).tot = 1) → (∀ k, (Γ k).dens = ρ) →
      (∀ k, (Γ k).energyE (h k) c = universalE d q .fermion (h k) c ρ) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ' : GC d q .fermion, (∀ n, Comp.Lim (fun k => Γ (φ k) n) (Γ' n)) ∧ Γ'.tot = 1 ∧ Γ'.dens = ρ ∧
        Γ'.kinetic = T0 d q .fermion ρ ∧ Γ'.costE c = m0 d q .fermion c ρ := by
  have hlim : ∀ (h : ℕ → ℝ), Tendsto h atTop atTop → ∀ Γ : ℕ → GC d q .fermion, (∀ k, (Γ k).tot = 1) → (∀ k, (Γ k).dens = ρ) →
      (∀ k, (Γ k).energyE (h k) c = universalE d q .fermion (h k) c ρ) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ' : GC d q .fermion, (∀ n, Comp.Lim (fun k => Γ (φ k) n) (Γ' n)) ∧ Γ'.tot = 1 ∧ Γ'.dens = ρ ∧
        Γ'.kinetic = T0 d q .fermion ρ ∧ Γ'.costE c = m0 d q .fermion c ρ :=
    fun h hh Γ ht hd hΓ => strong_limit hρ hcm (tight_fermion hρ) hT hm hh ht hd hΓ
  refine ⟨strong_energy hρ hcm (tight_fermion hρ) hT hm, ?_, hlim⟩
  choose Γ g1 g2 g3 using fun k : ℕ => exists_minimizer_fermion (q := q) (ħ := (k : ℝ) + 1) hρ (by positivity) hcm (universalE_ne_top hT hm _)
  obtain ⟨φ, -, Γ', -, a⟩ := hlim (fun k => (k : ℝ) + 1) (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) Γ g1 g2 g3
  exact ⟨Γ', a⟩

end GCOT
