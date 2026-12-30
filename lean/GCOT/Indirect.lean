import GCOT.ExchangeSum

/-!
# Indirect energy (cor:indirect)

The library uses the full integrals `mutW` and `excX`, twice the manuscript's
direct and exchange terms. We keep this normalization on both sides.
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace GCOT
noncomputable section

variable {d q n k : ℕ} {s : Stat} {w : X d → ℝ≥0∞} {ħ : ℝ}

/-- Twice the exchange term, with the bosonic convention of the paper. -/
def Stat.exchange (s : Stat) (w : X d → ℝ≥0∞) (f g : Pt d q → Pt d q → ℂ) : ℝ :=
  match s with
  | .boson => 0
  | .fermion => excX w f g

lemma Stat.exchange_nonneg (s : Stat) (w : X d → ℝ≥0∞) {f : Pt d q → Pt d q → ℂ}
    (hf : ∀ x y, conj (f x y) = f y x) : 0 ≤ s.exchange w f f := by
  cases s with
  | boson => exact le_rfl
  | fermion =>
    refine integral_nonneg fun p => mul_nonneg ENNReal.toReal_nonneg ?_
    rw [← hf p.1 p.2, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

lemma Stat.exchange_scale (s : Stat) (w : X d → ℝ≥0∞) (a b : ℝ)
    (f g : Pt d q → Pt d q → ℂ) :
    s.exchange w (fun x y => (a : ℂ) * f x y) (fun x y => (b : ℂ) * g x y) =
      a * b * s.exchange w f g := by
  cases s with
  | boson => simp [exchange]
  | fermion =>
    simp only [exchange, excX]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have e : (a : ℂ) * f p.1 p.2 * ((b : ℂ) * g p.2 p.1) =
        ((a * b : ℝ) : ℂ) * (f p.1 p.2 * g p.2 p.1) := by push_cast; ring
    dsimp only
    rw [e, Complex.re_ofReal_mul]
    ring

namespace GC

variable {Γ : GC d q s}

lemma nker_conj (Γ : GC d q s) (n : ℕ) (x y : Pt d q) :
    conj (Γ.nker n x y) = Γ.nker n y x := by
  rw [nker, map_mul, Complex.conj_ofReal, Comp.ker_conj]; rfl

lemma oneBodyKernel_conj (Γ : GC d q s) (x y : Pt d q) :
    conj (Γ.oneBodyKernel x y) = Γ.oneBodyKernel y x := by
  rw [oneBodyKernel, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [weightedKer, map_mul, Complex.conj_ofReal, nker_conj]; rfl

lemma IsMinimizer.uniform_exchange (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (h : Γ.IsMinimizer ħ w) (hn : n ∈ Γ.supp) (hk : k ∈ Γ.supp)
    (hD : mutW w (Γ.ndens n) (Γ.ndens k) ≠ ∞) :
    (2⁻¹ * ∫⁻ p, w (p.1 - p.2) ∂(Γ.npair n + Γ.npair k) ≤
      ENNReal.ofReal ((mutW w (Γ.ndens n) (Γ.ndens k)).toReal -
        s.exchange w (Γ.nker n) (Γ.nker k))) ∧
      |s.exchange w (Γ.nker n) (Γ.nker k)| ≤ (mutW w (Γ.ndens n) (Γ.ndens k)).toReal := by
  cases s with
  | boson =>
    simp only [Stat.exchange, sub_zero, ENNReal.ofReal_toReal hD, abs_zero]
    exact ⟨random_exchange_boson hw he h hn hk, ENNReal.toReal_nonneg⟩
  | fermion =>
    obtain ⟨h1,h2,-⟩ := random_exchange_fermion_exact hw he h hn hk hD
    exact ⟨h1, h2⟩

/-- Part (i). The exchange of a sector with itself is nonnegative for every
nonnegative interaction, even when the interaction is not of positive type. -/
theorem IsMinimizer.indirect_sector (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (h : Γ.IsMinimizer ħ w) (hn : n ∈ Γ.supp) (hD : mutW w (Γ.ndens n) (Γ.ndens n) ≠ ∞) :
    0 ≤ s.exchange w (Γ.nker n) (Γ.nker n) ∧
    (∫⁻ p, w (p.1 - p.2) ∂Γ.npair n) + ENNReal.ofReal (s.exchange w (Γ.nker n) (Γ.nker n))
      ≤ mutW w (Γ.ndens n) (Γ.ndens n) := by
  have hp := s.exchange_nonneg w (Γ.nker_conj n)
  obtain ⟨ha,hb⟩ := h.uniform_exchange hw he hn hn hD
  rw [lintegral_add_measure, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at ha
  refine ⟨hp, (add_le_add ha le_rfl).trans_eq ?_⟩
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr ((le_abs_self _).trans hb)) hp,
    sub_add_cancel, ENNReal.ofReal_toReal hD]

private lemma cost_of_zero_trace (C : Comp d q s n) (h : C.trace = 0)
    (hw : Measurable w) (he : ∀ x, w (-x) = w x) : C.cost w = 0 := by
  have hp : C.pair = 0 := Measure.measure_univ_eq_zero.mp (by rw [C.pair_univ, h, mul_zero])
  have hc := C.two_mul_cost_eq_pair hw he
  simpa [hp] using hc

private lemma mutW_normalize (hn : n ∈ Γ.supp) (hk : k ∈ Γ.supp) :
    (Γ n).trace * (Γ k).trace * mutW w (Γ.ndens n) (Γ.ndens k) =
      mutW w (Γ n).dens (Γ k).dens := by
  unfold ndens mutW
  simp_rw [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hk),
    ← mul_assoc (Γ n).trace⁻¹, ← mul_assoc, mul_mul_mul_comm,
    ENNReal.mul_inv_cancel hn (Γ n).trace_ne_top, ENNReal.mul_inv_cancel hk (Γ k).trace_ne_top,
    one_mul, one_mul]

/-- Contribution of an ordered sector pair to twice the total interaction. -/
def pairCost (Γ : GC d q s) (w : X d → ℝ≥0∞) (i : ℕ × ℕ) : ℝ≥0∞ :=
  (Γ i.1).cost w * (Γ i.2).trace + (Γ i.1).trace * (Γ i.2).cost w

private lemma pairCost_normalize (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (hn : n ∈ Γ.supp) (hk : k ∈ Γ.supp) :
    (Γ n).trace * (Γ k).trace * (2⁻¹ * ∫⁻ p, w (p.1 - p.2) ∂(Γ.npair n + Γ.npair k)) =
      Γ.pairCost w (n,k) := by
  rw [lintegral_add_measure, npair, npair, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul, ← Comp.two_mul_cost_eq_pair hw he, ← Comp.two_mul_cost_eq_pair hw he]
  calc
    _ = (2⁻¹ * 2 : ℝ≥0∞) * ((Γ n).trace * (Γ n).trace⁻¹ * (Γ n).cost w * (Γ k).trace +
          (Γ k).trace * (Γ k).trace⁻¹ * (Γ n).trace * (Γ k).cost w) := by ring
    _ = _ := by
      rw [ENNReal.inv_mul_cancel (by simp) (by simp), ENNReal.mul_inv_cancel hn (Γ n).trace_ne_top,
        ENNReal.mul_inv_cancel hk (Γ k).trace_ne_top, one_mul, one_mul, one_mul]
      rfl


/-- The weighted inequality also holds if a sector is absent. Keeping the absolute
value estimate makes the passage to arbitrary, possibly infinite support explicit. -/
lemma IsMinimizer.indirect_pair (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (h : Γ.IsMinimizer ħ w) (n k : ℕ) (hD : mutW w (Γ n).dens (Γ k).dens ≠ ∞) :
    (Γ.pairCost w (n,k)).toReal + s.exchange w (Γ.weightedKer n) (Γ.weightedKer k)
      ≤ (mutW w (Γ n).dens (Γ k).dens).toReal ∧
    |s.exchange w (Γ.weightedKer n) (Γ.weightedKer k)| ≤ (mutW w (Γ n).dens (Γ k).dens).toReal := by
  unfold weightedKer
  rw [Stat.exchange_scale]
  by_cases hn : (Γ n).trace = 0
  · simp [pairCost, cost_of_zero_trace _ hn hw he, hn, ENNReal.toReal_nonneg]
  by_cases hk : (Γ k).trace = 0
  · simp [pairCost, cost_of_zero_trace _ hk hw he, hk, ENNReal.toReal_nonneg]
  have hn' : n ∈ Γ.supp := hn
  have hk' : k ∈ Γ.supp := hk
  rw [← mutW_normalize hn' hk'] at hD ⊢
  have hfin : mutW w (Γ.ndens n) (Γ.ndens k) ≠ ∞ := by
    intro htop
    exact hD (by rw [htop, ENNReal.mul_top (mul_ne_zero hn hk)])
  obtain ⟨ha,hb⟩ := h.uniform_exchange hw he hn' hk' hfin
  have hle := ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr ((le_abs_self _).trans hb)) ha
  have ht : 0 ≤ (Γ n).trace.toReal * (Γ k).trace.toReal := by positivity
  rw [← pairCost_normalize hw he hn' hk', ENNReal.toReal_mul, ENNReal.toReal_mul,
    @ENNReal.toReal_mul ((Γ n).trace * (Γ k).trace) _, @ENNReal.toReal_mul (Γ n).trace _,
    ← mul_add, abs_mul, abs_of_nonneg ht]
  exact ⟨mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp hle) ht, mul_le_mul_of_nonneg_left hb ht⟩

lemma pairCost_sum (ht : Γ.tot = 1) (w : X d → ℝ≥0∞) :
    ∑' i, Γ.pairCost w i = 2 * Γ.cost w := by
  have ht' : ∑' n, (Γ n).trace = 1 := ht
  unfold pairCost
  rw [tsum_add, tsum_prod', tsum_prod']
  simp_rw [ENNReal.tsum_mul_left, ht', mul_one, ENNReal.tsum_mul_right, ht', one_mul, two_mul]
  rfl

/-- Part (ii), with no assumption on the number of occupied sectors.
The exchange term is the integral of the full one-body kernel. -/
theorem IsMinimizer.indirect_total (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (h : Γ.IsMinimizer ħ w) (hD : mutW w Γ.dens Γ.dens ≠ ∞) :
    0 ≤ s.exchange w Γ.oneBodyKernel Γ.oneBodyKernel ∧
    2 * Γ.cost w + ENNReal.ofReal (s.exchange w Γ.oneBodyKernel Γ.oneBodyKernel)
      ≤ mutW w Γ.dens Γ.dens := by
  let D (i : ℕ × ℕ) := mutW w (Γ i.1).dens (Γ i.2).dens
  let X (i : ℕ × ℕ) := s.exchange w (Γ.weightedKer i.1) (Γ.weightedKer i.2)
  have hDs : (∑' i, D i) ≠ ∞ := by rw [show (∑' i, D i) = _ from mutW_sectors Γ hw]; exact hD
  have hP : (∑' i, Γ.pairCost w i) ≠ ∞ := by
    rw [pairCost_sum h.tot_eq]
    exact ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top h.energy_fin le_add_self)
  have hp : ∀ i, (Γ.pairCost w i).toReal + X i ≤ (D i).toReal ∧ |X i| ≤ (D i).toReal :=
    fun i => h.indirect_pair hw he i.1 i.2 (ne_top_of_tsum_ne_top hDs i)
  have hd := ENNReal.summable_toReal hDs
  have hx : Summable X := Summable.of_norm_bounded hd fun i => by
    rw [Real.norm_eq_abs]; exact (hp i).2
  have hxsum : (∑' i, X i) = s.exchange w Γ.oneBodyKernel Γ.oneBodyKernel := by
    cases s with
    | boson => simp [X, Stat.exchange]
    | fermion => exact (Γ.excX_oneBodyKernel hw hD).symm
  have hc := ENNReal.summable_toReal hP
  have hi := (hc.add hx).tsum_le_tsum (fun i => (hp i).1) hd
  rw [hc.tsum_add hx, hxsum, ← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hP),
    ← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hDs), pairCost_sum h.tot_eq,
    show (∑' i, D i) = _ from mutW_sectors Γ hw] at hi
  have hpos := s.exchange_nonneg w Γ.oneBodyKernel_conj
  rw [pairCost_sum h.tot_eq] at hP
  refine ⟨hpos, ?_⟩
  have hi' := ENNReal.ofReal_le_ofReal hi
  rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg hpos, ENNReal.ofReal_toReal hP,
    ENNReal.ofReal_toReal hD] at hi'

end GC
end
end GCOT

