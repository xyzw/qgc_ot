import GCOT.Balance

/-!
# The correlation identity

`GC.IsMinimizer.correlation_identity`: if two particles can be in `B`, then
`D(h₁², h₃²) + D(h₂², h₄²) = D(h₁², h₄²) + D(h₂², h₃²)`, with `D(φ, φ') = ∬ φ(x) φ'(y) w(x - y) ρ(x) ρ(y)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GCOT

variable {d q m : ℕ} {s : Stat}

/-- The pair of `i` and `k` in increasing order. -/
def ordP (i k : Fin (m + 1)) : Fin (m + 1) × Fin (m + 1) := if i < k then (i, k) else (k, i)

/-- The other terms of the interaction. -/
noncomputable def restW (w : X d → ℝ≥0∞) (i k : Fin (m + 1)) (l : Fin (m + 1) × Fin (m + 1)) (z : Fin (m + 1) → Pt d q) : ℝ≥0∞ :=
  if l = ordP i k then 0 else if l.1 < l.2 then w ((z l.1).1 - (z l.2).1) else 0

lemma costF_split {w : X d → ℝ≥0∞} (hwe : ∀ x, w (-x) = w x) {i k : Fin (m + 1)} (hik : i ≠ k) (z : Fin (m + 1) → Pt d q) :
    costF w z = w ((z i).1 - (z k).1) + ∑ l, restW w i k l z := by
  classical
  have h1 : costF w z = ∑ l : Fin (m + 1) × Fin (m + 1), if l.1 < l.2 then w ((z l.1).1 - (z l.2).1) else 0 := by
    unfold costF
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    congr 1; ext l; simp
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (ordP i k)), ← Finset.add_sum_erase _ (fun l => restW w i k l z) (Finset.mem_univ (ordP i k))]
  have h2 : restW w i k (ordP i k) z = 0 := by unfold restW; simp
  rw [h2, zero_add]
  congr 1
  · unfold ordP
    by_cases h3 : i < k
    · simp only [h3, ite_true]
    · have h5 : k < i := lt_of_le_of_ne (not_lt.1 h3) (Ne.symm hik)
      simp only [h3, h5, ite_true, ite_false]
      rw [← hwe, neg_sub]
  · refine Finset.sum_congr rfl fun l hl => ?_
    unfold restW
    rw [ite_eq_right (Finset.mem_erase.1 hl).1]

lemma measurable_restW {w : X d → ℝ≥0∞} (hw : Measurable w) (i k : Fin (m + 1)) (l : Fin (m + 1) × Fin (m + 1)) :
    Measurable (restW (q := q) w i k l) := by
  have hp : ∀ l, Measurable fun z : Fin (m + 1) → Pt d q => (z l).1 := fun l => measurable_fst.comp (measurable_pi_apply l)
  unfold restW
  split_ifs
  · exact measurable_const
  · exact hw.comp ((hp _).sub (hp _))
  · exact measurable_const

lemma indep_restW {Ω : Type} [MeasurableSpace Ω] (w : X d → ℝ≥0∞) {i k : Fin (m + 1)} (hik : i ≠ k) (l : Fin (m + 1) × Fin (m + 1)) :
    IndepOf k (fun z : Ω × (Fin (m + 1) → Pt d q) => restW w i k l z.2)
      ∨ IndepOf i fun z : Ω × (Fin (m + 1) → Pt d q) => restW w i k l z.2 := by
  have key : ∀ j, l.1 ≠ j → l.2 ≠ j → IndepOf j fun z : Ω × (Fin (m + 1) → Pt d q) => restW w i k l z.2 := by
    intro j h1 h2 y x x'
    have e1 := indepOf_eval (Ω := Ω) (d := d) (q := q) h1 y x x'
    have e2 := indepOf_eval (Ω := Ω) (d := d) (q := q) h2 y x x'
    simp only at e1 e2
    show restW w i k l (ins j (y, x)).2 = restW w i k l (ins j (y, x')).2
    unfold restW
    rw [e1, e2]
  have triv : (l = ordP i k ∨ ¬ l.1 < l.2) → IndepOf k fun z : Ω × (Fin (m + 1) → Pt d q) => restW w i k l z.2 := by
    intro h y x x'
    show restW w i k l (ins k (y, x)).2 = restW w i k l (ins k (y, x')).2
    unfold restW
    rcases h with h | h
    · rw [ite_eq_left h, ite_eq_left h]
    · simp only [h, ite_false]
  by_cases h0 : l = ordP i k ∨ ¬ l.1 < l.2
  · exact Or.inl (triv h0)
  · push Not at h0
    obtain ⟨h1, h2⟩ := h0
    by_cases h3 : l.1 ≠ k ∧ l.2 ≠ k
    · exact Or.inl (key k h3.1 h3.2)
    · by_cases h4 : l.1 ≠ i ∧ l.2 ≠ i
      · exact Or.inr (key i h4.1 h4.2)
      · exfalso; apply h1
        obtain ⟨a, b⟩ := l
        simp only at h2 h3 h4
        unfold ordP
        by_cases hak : a = k
        · have hbi : b = i := by
            by_contra hb
            exact h4 ⟨by rw [hak]; exact Ne.symm hik, hb⟩
          subst hak hbi
          rw [ite_eq_right (not_lt.2 h2.le)]
        · have hbk : b = k := by by_contra hb; exact h3 ⟨hak, hb⟩
          have hai : a = i := by
            by_contra ha
            exact h4 ⟨ha, by rw [hbk]; exact Ne.symm hik⟩
          subst hbk hai
          rw [ite_eq_left h2]

lemma pairEx_add (C : Comp d q s (m + 1)) {g g' : Bool → X d → ℝ} (hg : ∀ a, Measurable (g a)) (hg' : ∀ a, Measurable (g' a))
    {i k : Fin (m + 1)} {O O' : (Fin (m + 1) → Pt d q) → ℝ≥0∞} (hO : Measurable O) (a b : Bool) :
    pairEx C g g' i k (fun z => O z + O' z) a b = pairEx C g g' i k O a b + pairEx C g g' i k O' a b := by
  have hp : ∀ l, Measurable fun z : Fin (m + 1) → Pt d q => (z l).1 := fun l => measurable_fst.comp (measurable_pi_apply l)
  have hm : Measurable fun z : Fin (m + 1) → Pt d q => ENNReal.ofReal ((g a (z i).1 * g' b (z k).1) ^ 2) * O z :=
    (((((hg a).comp (hp i)).fun_mul ((hg' b).comp (hp k))).pow_const 2).ennreal_ofReal).fun_mul hO
  have h := expect_add C.μ C.meas hm (G := fun z => ENNReal.ofReal ((g a (z i).1 * g' b (z k).1) ^ 2) * O' z)
  have e : (fun z : Fin (m + 1) → Pt d q => ENNReal.ofReal ((g a (z i).1 * g' b (z k).1) ^ 2) * (O z + O' z))
      = fun z => ENNReal.ofReal ((g a (z i).1 * g' b (z k).1) ^ 2) * O z
        + ENNReal.ofReal ((g a (z i).1 * g' b (z k).1) ^ 2) * O' z := by
    ext1 z; exact mul_add _ _ _
  unfold pairEx Comp.ex
  rw [e]; exact h

/-- `D(φ, φ') = ∬ φ(x) φ'(y) w(x - y) r(x)² r(y)² dx dy`. -/
noncomputable def DR (r : X d → ℝ) (w φ φ' : X d → ℝ≥0∞) : ℝ≥0∞ := massR r fun y => φ' y * massR r fun x => φ x * w (x - y)

/-- The average number of ordered pairs of particles in `B`. -/
noncomputable def pairsIn (C : Comp d q s (m + 1)) (B : Set (X d)) : ℝ≥0∞ :=
  ∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, C.ex fun z => B.indicator 1 (z p.1.1).1 * B.indicator 1 (z p.1.2).1

variable {Γ : GC d q s} {ħ : ℝ} {w : X d → ℝ≥0∞} {r : X d → ℝ} {B : Set (X d)} {g g' : Bool → X d → ℝ}

section identity

variable (h : Γ.IsMinimizer ħ w) (hħ : ħ ≠ 0) (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
  (hr : Measurable r) (hB : MeasurableSet B) (hP : ∀ i, PS (Γ (m + 1)).μ i r B (Γ (m + 1)).ψ)
  (hg : TestFam r B g) (hg' : TestFam r B g')
include h hħ hw hwe hr hP hg hg'

lemma GC.IsMinimizer.pair_cancel :
    ∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∑ a,
        pairEx (Γ (m + 1)) g g' p.1.1 p.1.2 (fun z => w ((z p.1.1).1 - (z p.1.2).1)) a a
      = ∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∑ a,
        pairEx (Γ (m + 1)) g g' p.1.1 p.1.2 (fun z => w ((z p.1.1).1 - (z p.1.2).1)) a (!a) := by
  set C := Γ (m + 1) with hC
  have hb := balanced_pair C hr hP hg hg'
  have hv := h.vary_eq hħ hw hb
  have hcf : C.ex (costF w) ≠ ∞ := by
    show C.cost w ≠ ∞
    refine ne_top_of_le_ne_top (h.comp_energy_ne_top (m + 1)) ?_
    unfold Comp.energy; exact le_add_self
  have hfin : famEx C (pairFam (m := m) g g') (costF w) ≠ ∞ := famEx_ne_top C hb.bl hcf
  have hgm : ∀ a, Measurable (g a) := fun a => (hg.bl a).continuous.measurable
  have hgm' : ∀ a, Measurable (g' a) := fun a => (hg'.bl a).continuous.measurable
  have hp : ∀ l, Measurable fun z : Fin (m + 1) → Pt d q => (z l).1 := fun l => measurable_fst.comp (measurable_pi_apply l)
  -- the decomposition of the cost
  have e : ∀ (p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}) a b, pairEx C g g' p.1.1 p.1.2 (costF w) a b
      = pairEx C g g' p.1.1 p.1.2 (fun z => w ((z p.1.1).1 - (z p.1.2).1)) a b
        + ∑ l, pairEx C g g' p.1.1 p.1.2 (restW w p.1.1 p.1.2 l) a b := by
    intro p a b
    rw [← pairEx_finsetSum C hgm hgm' (fun l => measurable_restW hw _ _ l)]
    have hwm : Measurable fun z : Fin (m + 1) → Pt d q => w ((z p.1.1).1 - (z p.1.2).1) := hw.comp ((hp _).sub (hp _))
    rw [← pairEx_add C hgm hgm' hwm]
    congr 1; ext1 z
    exact costF_split hwe p.2 z
  have e1 : famEx C (pairFam (m := m) g g') (costF w)
      = (∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∑ a,
          pairEx C g g' p.1.1 p.1.2 (fun z => w ((z p.1.1).1 - (z p.1.2).1)) a a)
        + ∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∑ l, ∑ a, pairEx C g g' p.1.1 p.1.2 (restW w p.1.1 p.1.2 l) a a := by
    rw [famEx_pair, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1)))), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => e p a a
  have e2 : famEx C (pairFam (m := m) g fun a => g' (!a)) (costF w)
      = (∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∑ a,
          pairEx C g g' p.1.1 p.1.2 (fun z => w ((z p.1.1).1 - (z p.1.2).1)) a (!a))
        + ∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∑ l, ∑ a, pairEx C g g' p.1.1 p.1.2 (restW w p.1.1 p.1.2 l) a (!a) := by
    rw [famEx_pair, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1)))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e0 : pairEx C g (fun a => g' (!a)) p.1.1 p.1.2 (costF w) a a = pairEx C g g' p.1.1 p.1.2 (costF w) a (!a) := rfl
    rw [e0]; exact e p a (!a)
  have e3 : (∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∑ l, ∑ a, pairEx C g g' p.1.1 p.1.2 (restW w p.1.1 p.1.2 l) a a)
      = ∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∑ l, ∑ a, pairEx C g g' p.1.1 p.1.2 (restW w p.1.1 p.1.2 l) a (!a) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ =>
      pairEx_sum C hr p.2 (hP p.1.2) (hP p.1.1) hg hg' (measurable_restW hw _ _ l) (indep_restW w p.2 l)
  rw [e1, e2, ← e3] at hv
  rw [e1] at hfin
  exact (ENNReal.add_left_inj (ENNReal.add_ne_top.1 hfin).2).1 hv

omit h hħ hP hwe in
lemma pairEx_formula (C : Comp d q s (m + 1)) (hP : ∀ i, PS C.μ i r B C.ψ) (hB : MeasurableSet B) {i k : Fin (m + 1)} (hik : i ≠ k) (a b : Bool) :
    massR r (B.indicator 1) * (massR r (B.indicator 1) * pairEx C g g' i k (fun z => w ((z i).1 - (z k).1)) a b)
      = DR r w (fun x => ENNReal.ofReal (g a x ^ 2)) (fun x => ENNReal.ofReal (g' b x ^ 2))
        * C.ex fun z => B.indicator 1 (z i).1 * B.indicator 1 (z k).1 := by
  have hf := PS.pair_formula hr C.meas (Ne.symm hik) (hP i) (hP k) hB hw (φ := fun x => ENNReal.ofReal (g a x ^ 2))
    (φ' := fun x => ENNReal.ofReal (g' b x ^ 2))
    (((hg.bl a).continuous.measurable.pow_const 2).ennreal_ofReal) (fun x hx => by rw [hg.zero a x hx]; simp)
    (((hg'.bl b).continuous.measurable.pow_const 2).ennreal_ofReal) (fun x hx => by rw [hg'.zero b x hx]; simp)
  refine Eq.trans ?_ hf
  congr 2
  unfold pairEx Comp.ex expect
  refine lintegral_congr fun z => ?_
  show ENNReal.ofReal ((g a (z.2 i).1 * g' b (z.2 k).1) ^ 2) * w ((z.2 i).1 - (z.2 k).1) * ‖C.ψ z‖ₑ ^ 2 = _
  rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

include hB in
/-- **The correlation identity**, and the finiteness of the terms. -/
theorem GC.IsMinimizer.correlation_identity (hM : massR r (B.indicator 1) ≠ ∞) (hZ : pairsIn (Γ (m + 1)) B ≠ 0) :
    (∑ a, DR r w (fun x => ENNReal.ofReal (g a x ^ 2)) (fun x => ENNReal.ofReal (g' a x ^ 2))
      = ∑ a, DR r w (fun x => ENNReal.ofReal (g a x ^ 2)) (fun x => ENNReal.ofReal (g' (!a) x ^ 2)))
    ∧ ∀ a b, DR r w (fun x => ENNReal.ofReal (g a x ^ 2)) (fun x => ENNReal.ofReal (g' b x ^ 2)) ≠ ∞ := by
  set C := Γ (m + 1) with hC
  set M := massR r (B.indicator 1) with hMdef
  have hZt : pairsIn C B ≠ ∞ := by
    refine ENNReal.sum_ne_top.2 fun p _ => ?_
    refine ne_top_of_le_ne_top (b := C.trace) C.trace_ne_top ?_
    unfold Comp.ex expect Comp.trace mass
    refine lintegral_mono fun z => ?_
    have h1 : ∀ x, B.indicator (1 : X d → ℝ≥0∞) x ≤ 1 := fun x => indicator_le_self' (fun _ _ => zero_le) x
    show B.indicator (1 : X d → ℝ≥0∞) (z.2 p.1.1).1 * B.indicator (1 : X d → ℝ≥0∞) (z.2 p.1.2).1 * ‖C.ψ z‖ₑ ^ 2 ≤ _
    calc _ ≤ 1 * 1 * ‖C.ψ z‖ₑ ^ 2 := by gcongr <;> exact h1 _
      _ = _ := by ring
  have hcancel := h.pair_cancel hħ hw hwe hr hP hg hg'
  have hf := fun (p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}) a b => pairEx_formula hw hr hg hg' C hP hB p.2 a b
  constructor
  · have e : ∀ σ : Bool → Bool, M * (M * ∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∑ a,
        pairEx C g g' p.1.1 p.1.2 (fun z => w ((z p.1.1).1 - (z p.1.2).1)) a (σ a))
        = pairsIn C B * ∑ a, DR r w (fun x => ENNReal.ofReal (g a x ^ 2)) (fun x => ENNReal.ofReal (g' (σ a) x ^ 2)) := by
      intro σ
      unfold pairsIn
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hf p a (σ a), mul_comm]
    have e1 := e id
    have e2 := e not
    simp only [id] at e1
    rw [hcancel] at e1
    exact (ENNReal.mul_right_inj hZ hZt).1 (e1.symm.trans e2)
  · intro a b ht
    have hcf : C.ex (costF w) ≠ ∞ := by
      show C.cost w ≠ ∞
      refine ne_top_of_le_ne_top (h.comp_energy_ne_top (m + 1)) ?_
      unfold Comp.energy; exact le_add_self
    obtain ⟨p, -, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ
    have h1 := hf p a b
    rw [ht, ENNReal.top_mul hp0] at h1
    refine ENNReal.mul_ne_top hM (ENNReal.mul_ne_top hM ?_) h1
    have hu : BL fun x : Fin (m + 1) → X d => g a (x p.1.1) * g' b (x p.1.2) := ((hg.bl a).eval _).mul ((hg'.bl b).eval _)
    have h2 := famEx_ne_top (A := Unit) C (H := fun _ x => g a (x p.1.1) * g' b (x p.1.2)) (fun _ => hu) hcf
    unfold famEx at h2
    rw [Fintype.sum_unique] at h2
    refine ne_top_of_le_ne_top h2 ?_
    unfold pairEx Comp.ex expect
    refine lintegral_mono fun z => ?_
    show ENNReal.ofReal ((g a (z.2 p.1.1).1 * g' b (z.2 p.1.2).1) ^ 2) * w ((z.2 p.1.1).1 - (z.2 p.1.2).1) * ‖C.ψ z‖ₑ ^ 2
      ≤ ENNReal.ofReal ((g a (z.2 p.1.1).1 * g' b (z.2 p.1.2).1) ^ 2) * costF w z.2 * ‖C.ψ z‖ₑ ^ 2
    gcongr
    rw [costF_split hwe p.2]
    exact le_self_add

end identity

end GCOT
