import GCOT.Coulomb2
import GCOT.CoulombPos
import GCOT.FermiExchange

/-!
# The support results, for the minimizers

The results of the previous files are stated for states which satisfy an exchange inequality
(`GC.ExchangeBound`). Here we combine them with the exchange monotonicity for bosons and fermions.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

/-! ### Fermions, general and bounded costs -/

section fermions

variable {d q : ℕ} {ħ : ℝ} {w : X d → ℝ≥0∞}

/-- **Random exchange** (`cor:uniform`) for fermions. The exchange term is estimated by the
direct term, which gives the additional factor `2`. -/
theorem random_exchange_fermion (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) {N K : ℕ} (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) :
    2⁻¹ * ∫⁻ p, w (p.1 - p.2) ∂(Γ.npair N + Γ.npair K)
      ≤ 2 * ∫⁻ x, ∫⁻ y, w (x - y) ∂(Γ.ndens K) ∂(Γ.ndens N) :=
  (exchangeBound_fermion hw hwe h).random hN hK

/-- **Random exchange** (`cor:uniform`) for fermions and a cost of positive type. -/
theorem random_exchange_fermion_posType (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hp : PosType w) {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) {N K : ℕ} (hN : N ∈ Γ.supp)
    (hK : K ∈ Γ.supp) :
    2⁻¹ * ∫⁻ p, w (p.1 - p.2) ∂(Γ.npair N + Γ.npair K)
      ≤ ∫⁻ x, ∫⁻ y, w (x - y) ∂(Γ.ndens K) ∂(Γ.ndens N) := by
  simpa using (exchangeBound_fermion_posType hw hwe hp h).random hN hK

/-- `cor:vacuum` for fermions, first part. -/
theorem vacuum_fermion (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hwp : ∀ᵐ x, 0 < w x)
    {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) (h0 : 0 ∈ Γ.supp) :
    Γ.supp ⊆ {0, 1} ∧ Γ.dens univ < 1 :=
  (exchangeBound_fermion hw hwe h).vacuum hw hwp h.tot_eq h0

/-- `cor:vacuum` for fermions, second part. -/
theorem vacuum_fermion' (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) (hwp : ∀ᵐ x, 0 < w x)
    {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w) (hρ : 1 ≤ Γ.dens univ) : (Γ 0).trace = 0 :=
  (exchangeBound_fermion hw hwe h).vacuum' hw hwp h.tot_eq hρ

/-- `thm:support_bounded_quantum`, estimate `eq:support_bounded_cost`, for fermions with
`r = 4M/m`. -/
theorem support_bounded_fermion {m M : ℝ} (hm : 0 < m) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hwm : ∀ x, ENNReal.ofReal m ≤ w x)
    (hwM : ∀ x, w x ≤ ENNReal.ofReal M) {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w)
    (hρ : 1 < Γ.dens univ) {n : ℕ} (hn : n ∈ Γ.supp) :
    (⌊(Γ.dens univ).toReal⌋ : ℝ) / (4 * M / m) ≤ n
      ∧ (n : ℝ) ≤ 1 + 4 * M / m * ((⌈(Γ.dens univ).toReal⌉ : ℝ) - 1) := by
  have hex : Γ.ExchangeBound ħ w (ENNReal.ofReal 2) := by
    rw [ENNReal.ofReal_ofNat]; exact exchangeBound_fermion hw hwe h
  have := hex.support_bounded one_le_two hm hw hwm hwM h.tot_eq h.dens_fin hρ hn
  norm_num at this ⊢
  exact this

/-- `thm:support_bounded_quantum`, estimate `eq:support_bounded_cost`, for fermions and a cost of
positive type, with `r = 2M/m`. -/
theorem support_bounded_fermion_posType {m M : ℝ} (hm : 0 < m) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hp : PosType w) (hwm : ∀ x, ENNReal.ofReal m ≤ w x)
    (hwM : ∀ x, w x ≤ ENNReal.ofReal M) {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w)
    (hρ : 1 < Γ.dens univ) {n : ℕ} (hn : n ∈ Γ.supp) :
    (⌊(Γ.dens univ).toReal⌋ : ℝ) / (2 * M / m) ≤ n
      ∧ (n : ℝ) ≤ 1 + 2 * M / m * ((⌈(Γ.dens univ).toReal⌉ : ℝ) - 1) := by
  have hex : Γ.ExchangeBound ħ w (ENNReal.ofReal 1) := by
    rw [ENNReal.ofReal_one]; exact exchangeBound_fermion_posType hw hwe hp h
  simpa using hex.support_bounded le_rfl hm hw hwm hwM h.tot_eq h.dens_fin hρ hn

/-- For bounded repulsive costs and `ρ(ℝ^d) > 1`, the fermionic minimizers have a compact
support. -/
theorem finite_support_bounded_fermion {m M : ℝ} (hm : 0 < m) (hw : Measurable w)
    (hwe : ∀ x, w (-x) = w x) (hwm : ∀ x, ENNReal.ofReal m ≤ w x)
    (hwM : ∀ x, w x ≤ ENNReal.ofReal M) {Γ : GC d q .fermion} (h : Γ.IsMinimizer ħ w)
    (hρ : 1 < Γ.dens univ) : Γ.supp.Finite := by
  have hex : Γ.ExchangeBound ħ w (ENNReal.ofReal 2) := by
    rw [ENNReal.ofReal_ofNat]; exact exchangeBound_fermion hw hwe h
  exact hex.finite_support_bounded one_le_two hm hw hwm hwM h.tot_eq h.dens_fin hρ

end fermions

/-! ### The Coulomb cost, for both statistics -/

section coulomb

variable {d q : ℕ} {σ : Stat} {ħ : ℝ}

/-- Exchange monotonicity for the Coulomb cost: bosons and fermions satisfy the same inequality,
without the exchange term. -/
theorem exchangeBound_coulomb [NeZero d] {Γ : GC d q σ} (h : Γ.IsMinimizer ħ coul) :
    Γ.ExchangeBound ħ coul 1 := by
  cases σ with
  | boson => exact exchangeBound_boson measurable_coul coul_neg h
  | fermion => exact exchangeBound_fermion_posType measurable_coul coul_neg posType_coul h

/-- **`thm:support_Coulomb_quantum` (i)**. -/
theorem coulomb_support_i [NeZero d] (hd : 2 ≤ d) (hħ : 0 < ħ) {Γ : GC d q σ}
    (h : Γ.IsMinimizer ħ coul) {N K : ℕ} (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) :
    ((N : ℝ) - K) ^ 2 ≤ N + K + 2 * √2 * ħ / cd d
      * √((N + K) * (coulD (Γ.ndens N) (Γ.ndens K)).toReal) :=
  (exchangeBound_coulomb h).coulomb_i hħ.le hN hK
    (GC.coulD_ndens_ne_top (h.coulSup_ne_top hħ hd) hN hK)

/-- **`thm:support_Coulomb_quantum` (ii)**. -/
theorem coulomb_support_ii [NeZero d] (hd : 2 ≤ d) (hħ : 0 < ħ) {Γ : GC d q σ}
    (h : Γ.IsMinimizer ħ coul) {N K : ℕ} (hN : N ∈ Γ.supp) (hK : K ∈ Γ.supp) :
    |(N : ℝ) - (K + aK (d := d) ħ (coulSup (Γ.ndens K)) / 2)|
      ≤ 1 / 2 * √(aK (d := d) ħ (coulSup (Γ.ndens K)) ^ 2
        + 8 * aK (d := d) ħ (coulSup (Γ.ndens K)) * K) :=
  (exchangeBound_coulomb h).coulomb_ii hħ.le hK le_rfl
    (GC.coulSup_ndens_ne_top (h.coulSup_ne_top hħ hd) hK) hN

/-- For the Coulomb cost in dimension `d ≥ 2`, the minimizers have a compact support. -/
theorem coulomb_finite_support [NeZero d] (hd : 2 ≤ d) (hħ : 0 < ħ) {Γ : GC d q σ}
    (h : Γ.IsMinimizer ħ coul) : Γ.supp.Finite := by
  refine (finite_Iic ⌈2 * (Γ.dens univ).toReal + (1 + 4 * ħ / cd d
    * √((2 * (Γ.dens univ).toReal + 1) * (coulSup Γ.dens).toReal)) / 2
      + 1 / 2 * √((1 + 4 * ħ / cd d
    * √((2 * (Γ.dens univ).toReal + 1) * (coulSup Γ.dens).toReal)) ^ 2 + 16 * (1 + 4 * ħ / cd d
    * √((2 * (Γ.dens univ).toReal + 1) * (coulSup Γ.dens).toReal))
      * (Γ.dens univ).toReal)⌉₊).subset fun n hn => ?_
  have h1 := (exchangeBound_coulomb h).coulomb_rho hħ.le h.tot_eq h.dens_fin
    (h.coulSup_ne_top hħ hd) rfl hn
  exact_mod_cast h1.trans (Nat.le_ceil _)

/-- **`thm:support_Coulomb_quantum` (iii)**: the variance of the number of particles. -/
theorem coulomb_variance [NeZero d] (hd : 2 ≤ d) (hħ : 0 < ħ) {Γ : GC d q σ}
    (h : Γ.IsMinimizer ħ coul) :
    Summable (fun n : ℕ => (Γ n).trace.toReal * ((n : ℝ) - (Γ.dens univ).toReal) ^ 2) ∧
    ∑' n : ℕ, (Γ n).trace.toReal * ((n : ℝ) - (Γ.dens univ).toReal) ^ 2
      ≤ (Γ.dens univ).toReal + 2 * ħ / cd d
        * √((Γ.dens univ).toReal * (coulD Γ.dens Γ.dens).toReal) :=
  (exchangeBound_coulomb h).coulomb_iii hħ.le h.tot_eq h.dens_fin
    (GC.coulD_dens_ne_top (h.coulSup_ne_top hħ hd) h.dens_fin)

/-- **`eq:support_rho`**: a bound on the support which depends only on the density. -/
theorem coulomb_support_rho [NeZero d] (hd : 2 ≤ d) (hħ : 0 < ħ) {Γ : GC d q σ}
    (h : Γ.IsMinimizer ħ coul) {a : ℝ}
    (ha : a = 1 + 4 * ħ / cd d * √((2 * (Γ.dens univ).toReal + 1) * (coulSup Γ.dens).toReal))
    {n : ℕ} (hn : n ∈ Γ.supp) :
    (n : ℝ) ≤ 2 * (Γ.dens univ).toReal + a / 2
      + 1 / 2 * √(a ^ 2 + 16 * a * (Γ.dens univ).toReal) :=
  (exchangeBound_coulomb h).coulomb_rho hħ.le h.tot_eq h.dens_fin (h.coulSup_ne_top hħ hd) ha hn

end coulomb

end GCOT
