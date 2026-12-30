import GCOT.FinTrial
import GCOT.Resample

/-!
# The states with the smallest kinetic energy, for bosons

If the kinetic energy of a state with density `ρ` is `∫ |∇√ρ|²`, then the particles are independent given the numbers of particles in the
connected components `U_1, ..., U_L`. In particular the cost is `∑ m_ν A(ν)`, with `m` the law of these numbers (`cost_eq`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT

variable {d q L : ℕ} {s : Stat} {f : X d → ℝ} {ρ : Measure (X d)} {U : Fin L → Set (X d)}

/-- The numbers of particles in the components. -/
noncomputable def cntU (U : Fin L → Set (X d)) {n : ℕ} (z : Fin n → Pt d q) : Fin L → ℕ := fun l => numIn (U l) z

lemma measurable_cntU (hm : ∀ l, MeasurableSet (U l)) {n : ℕ} : Measurable (cntU (q := q) U (n := n)) :=
  Measurable.of_eval fun l => measurable_numIn (hm l)

lemma measurable_comp_cntU (hm : ∀ l, MeasurableSet (U l)) {n : ℕ} (G : (Fin L → ℕ) → ℝ≥0∞) :
    Measurable fun z : Fin n → Pt d q => G (cntU U z) := (measurable_of_countable G).comp (measurable_cntU hm)

/-- The law of the numbers of particles in the components. -/
noncomputable def GC.cntLaw (Γ : GC d q s) (U : Fin L → Set (X d)) (ν : Fin L → ℕ) : ℝ≥0∞ :=
  ∑' n, (Γ n).ex fun z => ({ν} : Set (Fin L → ℕ)).indicator 1 (cntU U z)

lemma GC.sum_cntLaw (Γ : GC d q s) (hm : ∀ l, MeasurableSet (U l)) (G : (Fin L → ℕ) → ℝ≥0∞) :
    ∑' ν, Γ.cntLaw U ν * G ν = ∑' n, (Γ n).ex fun z => G (cntU U z) := by
  unfold GC.cntLaw
  simp only [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun n => ?_
  have hm1 : ∀ ν : Fin L → ℕ, Measurable fun z : Fin n → Pt d q => ({ν} : Set (Fin L → ℕ)).indicator (1 : (Fin L → ℕ) → ℝ≥0∞) (cntU U z) :=
    fun ν => measurable_comp_cntU hm _
  have h1 : ∀ ν : Fin L → ℕ, ((Γ n).ex fun z => ({ν} : Set (Fin L → ℕ)).indicator 1 (cntU U z)) * G ν
      = ∫⁻ z, ({ν} : Set (Fin L → ℕ)).indicator (1 : (Fin L → ℕ) → ℝ≥0∞) (cntU U z) * G ν ∂(Γ n).law := fun ν => by
    rw [lintegral_mul_const _ (hm1 ν), (Γ n).lintegral_law (hm1 ν)]
  simp only [h1]
  rw [← lintegral_tsum fun ν => ((hm1 ν).mul_const _).aemeasurable, ← (Γ n).lintegral_law (measurable_comp_cntU hm G)]
  refine lintegral_congr fun z => ?_
  rw [tsum_eq_single (cntU U z) fun ν hν => by rw [indicator_of_notMem (by simpa using hν.symm), zero_mul]]
  simp

/-- The law of the numbers of particles is admissible. -/
lemma GC.cntLaw_adm (Γ : GC d q s) (hm : ∀ l, MeasurableSet (U l)) (ht : Γ.tot = 1) (hd : Γ.dens = ρ) : AdmM (fun l => ρ (U l)) (Γ.cntLaw U) where
  tot := by
    have h1 := Γ.sum_cntLaw hm fun _ => 1
    simp only [mul_one] at h1
    refine h1.trans (Eq.trans ?_ ht)
    unfold GC.tot
    exact tsum_congr fun n => (Γ n).trace_eq_ex.symm
  mean l := by
    rw [Γ.sum_cntLaw hm fun ν => (ν l : ℝ≥0∞), ← hd]
    unfold GC.dens
    rw [Measure.sum_apply _ (hm l)]
    refine tsum_congr fun n => ?_
    rw [(Γ n).dens_apply (hm l)]
    congr 1
    ext1 z
    exact numIn_cast (U l) z

/-- Almost surely, all the particles are in the components. -/
lemma Comp.ae_mem {n : ℕ} (C : Comp d q s n) {W : Set (X d)} (hW : MeasurableSet W) (h0 : C.dens Wᶜ = 0) : ∀ᵐ z ∂C.law, ∀ i, (z i).1 ∈ W := by
  rw [ae_all_iff]
  intro i
  have hm : Measurable fun z : Fin n → Pt d q => (z i).1 := by fun_prop
  unfold Comp.dens at h0
  rw [sum_apply, Finset.sum_eq_zero_iff] at h0
  have h1 := h0 i (Finset.mem_univ i)
  rw [Measure.map_apply hm hW.compl] at h1
  exact ae_iff.2 h1

section assign

lemma cntU_eq {n : ℕ} (hd : Pairwise fun l m => Disjoint (U l) (U m)) {z : Fin n → Pt d q} {τ : Fin n → Fin L} (hτ : ∀ i, (z i).1 ∈ U (τ i)) :
    cntU U z = cntT τ := by
  classical
  ext1 l
  unfold cntU numIn cntT
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra h1
    exact (hd h1).le_bot ⟨hτ i, h⟩
  · rintro rfl; exact hτ i

/-- The average cost of two particles. -/
noncomputable def Atil (A : Fin L → Fin L → ℝ≥0∞) (U : Fin L → Set (X d)) (x y : X d) : ℝ≥0∞ :=
  ∑ l, ∑ k, A l k * ((U l).indicator 1 x * (U k).indicator 1 y)

lemma sum_ind (hd : Pairwise fun l m => Disjoint (U l) (U m)) {x : X d} {l₀ : Fin L} (hx : x ∈ U l₀) (a : Fin L → ℝ≥0∞) :
    ∑ l, a l * (U l).indicator 1 x = a l₀ := by
  rw [Finset.sum_eq_single l₀ (fun l _ hl => ?_) (by simp)]
  · rw [indicator_of_mem hx]; simp
  · rw [indicator_of_notMem fun h => (hd hl).le_bot ⟨h, hx⟩, mul_zero]

lemma Atil_eq (hd : Pairwise fun l m => Disjoint (U l) (U m)) (A : Fin L → Fin L → ℝ≥0∞) {x y : X d} {l₀ k₀ : Fin L} (hx : x ∈ U l₀)
    (hy : y ∈ U k₀) : Atil A U x y = A l₀ k₀ := by
  unfold Atil
  have h1 : ∀ l, ∑ k, A l k * ((U l).indicator 1 x * (U k).indicator 1 y) = A l k₀ * (U l).indicator 1 x := fun l => by
    have := sum_ind hd hy fun k => A l k * (U l).indicator (1 : X d → ℝ≥0∞) x
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h1]
  exact sum_ind hd hx fun l => A l k₀

lemma sum_Atil (hd : Pairwise fun l m => Disjoint (U l) (U m)) (A : Fin L → Fin L → ℝ≥0∞) {n : ℕ} {z : Fin n → Pt d q}
    (hz : ∀ i, (z i).1 ∈ ⋃ l, U l) : ∑ i, ∑ j ∈ Finset.univ.erase i, Atil A U (z i).1 (z j).1 = costTwo A (cntU U z) := by
  choose τ hτ using fun i => mem_iUnion.1 (hz i)
  rw [cntU_eq hd hτ, ← sum_pairs_cnt]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Atil_eq hd A (hτ i) (hτ j)

end assign

namespace IsComps

variable (hU : IsComps f ρ U) {Γ : GC d q s}
include hU

lemma meas (l : Fin L) : MeasurableSet (U l) := (hU.op l).measurableSet

/-- The von Weizsäcker lower bound. -/
lemma weiz_le_kinetic (hd : Γ.dens = ρ) : weiz f ≤ Γ.kinetic := by
  by_cases hk : Γ.kinetic = ∞
  · rw [hk]; exact le_top
  have hd' : Γ.dens univ ≠ ∞ := by rw [hd]; exact hU.rho_ne_top
  have h1 := Γ.sqrtDens hk hd'
  rw [hd] at h1
  rw [weiz_congr (sqrtDens_unique hU.sq h1)]
  exact Γ.weiz_le hk hd'

/-- **The product structure in the components.** -/
lemma prod_struct (hd : Γ.dens = ρ) (hk : Γ.kinetic = weiz f) (m : ℕ) (i : Fin (m + 1)) (l : Fin L) :
    PS (Γ (m + 1)).μ i f (U l) (Γ (m + 1)).ψ := by
  have hkt : Γ.kinetic ≠ ∞ := by rw [hk]; exact hU.sq.weiz_ne_top
  have hd' : Γ.dens univ ≠ ∞ := by rw [hd]; exact hU.rho_ne_top
  have h1 := Γ.sqrtDens hkt hd'
  rw [hd] at h1
  have hae := sqrtDens_unique hU.sq h1
  have h2 := Γ.kinetic_eq_weiz_add hkt hd'
  rw [hk, weiz_congr hae] at h2
  have h3 : ∫⁻ x, Γ.theta x = 0 := by
    have h4 : weiz Γ.sqrtD ≠ ∞ := by rw [← weiz_congr hae]; exact hU.sq.weiz_ne_top
    have h5 : weiz Γ.sqrtD + 0 = weiz Γ.sqrtD + ∫⁻ x, Γ.theta x := by rw [add_zero]; exact h2
    exact ((ENNReal.add_right_inj h4).1 h5).symm
  have h4 : ∀ᵐ x, Γ.theta x = 0 := (lintegral_eq_zero_iff Γ.measurable_theta).1 h3
  have h5 := Γ.prod_structure hkt hd' (hU.op l) (hU.conn l) (fun x hx => ?_) (h4.mono fun x hx _ => hx) m i
  · filter_upwards [h5] with y ⟨g, hg⟩
    refine ⟨g, ?_⟩
    filter_upwards [hg, hae] with x a1 a2 hx
    rw [a1 hx, a2]
  · have hx0 := hU.mem_pos hx
    obtain ⟨r, hr, hr1⟩ := Metric.continuousAt_iff.1 hU.cont.continuousAt (f x / 2) (by positivity) 
    refine ⟨r, hr, f x / 2, by positivity, ?_⟩
    filter_upwards [hae] with y hy hyb
    have := hr1 (Metric.mem_ball.1 hyb)
    rw [Real.dist_eq, abs_lt] at this
    rw [← hy]; linarith [this.1]

lemma massR_eq {φ : X d → ℝ≥0∞} (hφ : Measurable φ) : massR f φ = ∫⁻ x, φ x ∂ρ := (hU.lintegral_rho hφ).symm

/-- The interaction of two particles. -/
lemma pair_ex (hd : Γ.dens = ρ) (hk : Γ.kinetic = weiz f) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) {m : ℕ}
    {i j : Fin (m + 1)} (hij : j ≠ i) :
    (Γ (m + 1)).ex (fun z => w ((z i).1 - (z j).1)) = (Γ (m + 1)).ex fun z => Atil (Acomp w ρ U) U (z i).1 (z j).1 := by
  have hsf := hU.sfin
  set C := Γ (m + 1) with hC
  have hi : ∀ l, Measurable ((U l).indicator (1 : X d → ℝ≥0∞)) := fun l => measurable_one.indicator (hU.meas l)
  have hi0 : ∀ l x, x ∉ U l → (U l).indicator (1 : X d → ℝ≥0∞) x = 0 := fun l x hx => indicator_of_notMem hx _
  have hp : ∀ i : Fin (m + 1), Measurable fun z : Fin (m + 1) → Pt d q => (z i).1 := fun i => by fun_prop
  have hwm : Measurable fun z : Fin (m + 1) → Pt d q => w ((z i).1 - (z j).1) := hw.comp ((hp i).sub (hp j))
  have hUm : MeasurableSet (⋃ l, U l) := MeasurableSet.iUnion fun l => hU.meas l
  have hd0 : C.dens (⋃ l, U l)ᶜ = 0 := by
    have h1 : Γ.dens (⋃ l, U l)ᶜ = 0 := by rw [hd]; exact hU.compl_zero
    exact le_antisymm (h1 ▸ (Measure.le_sum (fun n => (Γ n).dens) (m + 1)) _) zero_le
  have hae := C.ae_mem hUm hd0
  -- one pair of components
  have key : ∀ l k, C.ex (fun z => (U l).indicator 1 (z i).1 * (U k).indicator 1 (z j).1 * w ((z i).1 - (z j).1))
      = Acomp w ρ U l k * C.ex fun z => (U l).indicator 1 (z i).1 * (U k).indicator 1 (z j).1 := by
    intro l k
    have h1 := PS.pair_formula₂ hU.sq.meas C.meas hij (hU.prod_struct hd hk m i l) (hU.prod_struct hd hk m j k) (hU.meas l) (hU.meas k) hw
      (hi l) (hi0 l) (hi k) (hi0 k)
    have h2 : ∀ l, massR f ((U l).indicator 1) = ρ (U l) := fun l => by rw [hU.massR_eq (hi l), lintegral_indicator_one (hU.meas l)]
    have e1 : ∀ y, Measurable fun x => (U l).indicator (1 : X d → ℝ≥0∞) x * w (x - y) := fun y =>
      (hi l).mul (hw.comp (measurable_id.sub measurable_const))
    have e2 : Measurable fun y => ∫⁻ x, (U l).indicator (1 : X d → ℝ≥0∞) x * w (x - y) ∂ρ :=
      Measurable.lintegral_prod_right' (f := fun p : X d × X d => (U l).indicator (1 : X d → ℝ≥0∞) p.2 * w (p.2 - p.1))
        (((hi l).comp measurable_snd).mul (hw.comp (measurable_snd.sub measurable_fst)))
    have h3 : massR f (fun y => (U k).indicator 1 y * massR f fun x => (U l).indicator 1 x * w (x - y))
        = dirD w (ρ.restrict (U l)) (ρ.restrict (U k)) := by
      simp only [hU.massR_eq (e1 _)]
      rw [hU.massR_eq ((hi k).fun_mul e2), dirD_symm hw hwe]
      unfold dirD
      rw [← lintegral_indicator (hU.meas k)]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ U k
      · rw [indicator_of_mem hy, indicator_of_mem hy, Pi.one_apply, one_mul, ← lintegral_indicator (hU.meas l)]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ U l
        · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, one_mul, ← hwe, neg_sub]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
    rw [h2, h2, h3] at h1
    have h4 : ρ (U k) * (ρ (U l) * C.ex fun z => (U l).indicator 1 (z i).1 * (U k).indicator 1 (z j).1 * w ((z i).1 - (z j).1))
        = dirD w (ρ.restrict (U l)) (ρ.restrict (U k)) * C.ex fun z => (U l).indicator 1 (z i).1 * (U k).indicator 1 (z j).1 := h1
    unfold Acomp
    rw [mul_assoc, ← h4]
    have a1 := ENNReal.inv_mul_cancel (hU.lam_ne_zero l) (hU.lam_ne_top l)
    have a2 := ENNReal.inv_mul_cancel (hU.lam_ne_zero k) (hU.lam_ne_top k)
    calc _ = ((ρ (U l))⁻¹ * ρ (U l)) * ((ρ (U k))⁻¹ * ρ (U k))
          * C.ex (fun z => (U l).indicator 1 (z i).1 * (U k).indicator 1 (z j).1 * w ((z i).1 - (z j).1)) := by rw [a1, a2, one_mul, one_mul]
      _ = _ := by ring
  have hm2 : ∀ l k, Measurable fun z : Fin (m + 1) → Pt d q => (U l).indicator (1 : X d → ℝ≥0∞) (z i).1 * (U k).indicator (1 : X d → ℝ≥0∞) (z j).1 := fun l k =>
    ((hi l).comp (hp i)).fun_mul ((hi k).comp (hp j))
  have h5 : C.ex (fun z => w ((z i).1 - (z j).1)) = ∑ l, ∑ k, C.ex fun z => (U l).indicator 1 (z i).1 * (U k).indicator 1 (z j).1 * w ((z i).1 - (z j).1) := by
    have e1 : ∀ l k, C.ex (fun z => (U l).indicator 1 (z i).1 * (U k).indicator 1 (z j).1 * w ((z i).1 - (z j).1))
        = ∫⁻ z, (U l).indicator 1 (z i).1 * (U k).indicator 1 (z j).1 * w ((z i).1 - (z j).1) ∂C.law := fun l k =>
      (C.lintegral_law ((hm2 l k).fun_mul hwm)).symm
    simp only [e1]
    rw [← C.lintegral_law hwm, Finset.sum_congr rfl fun l _ => (lintegral_finsetSum _ fun k _ => (hm2 l k).fun_mul hwm).symm,
      ← lintegral_finsetSum _ fun l _ => Finset.measurable_fun_sum _ fun k _ => (hm2 l k).fun_mul hwm]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with z hz
    obtain ⟨l₀, hl₀⟩ := mem_iUnion.1 (hz i)
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 (hz j)
    have := Atil_eq hU.disj (fun _ _ => w ((z i).1 - (z j).1)) hl₀ hk₀
    refine Eq.trans (Eq.symm this) ?_
    unfold Atil
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h5]
  simp only [key]
  have e2 : ∀ l k, Acomp w ρ U l k * C.ex (fun z => (U l).indicator 1 (z i).1 * (U k).indicator 1 (z j).1)
      = ∫⁻ z, Acomp w ρ U l k * ((U l).indicator 1 (z i).1 * (U k).indicator 1 (z j).1) ∂C.law := fun l k => by
    rw [lintegral_const_mul _ (hm2 l k), C.lintegral_law (hm2 l k)]
  simp only [e2]
  have hm3 : Measurable fun z : Fin (m + 1) → Pt d q => Atil (Acomp w ρ U) U (z i).1 (z j).1 := by
    unfold Atil
    exact Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun k _ => (hm2 l k).const_mul _
  rw [← C.lintegral_law hm3, Finset.sum_congr rfl fun l _ => (lintegral_finsetSum _ fun k _ => (hm2 l k).const_mul _).symm,
    ← lintegral_finsetSum _ fun l _ => Finset.measurable_fun_sum _ fun k _ => (hm2 l k).const_mul _]
  rfl

/-- **The cost of the states with the smallest kinetic energy.** -/
theorem cost_eq (hd : Γ.dens = ρ) (hk : Γ.kinetic = weiz f) {w : X d → ℝ≥0∞} (hw : Measurable w) (hwe : ∀ x, w (-x) = w x) :
    Γ.cost w = ∑' ν, Γ.cntLaw U ν * costNu (Acomp w ρ U) ν := by
  have hUm : MeasurableSet (⋃ l, U l) := MeasurableSet.iUnion fun l => hU.meas l
  have h1 : ∀ n, 2 * (Γ n).cost w = (Γ n).ex fun z => costTwo (Acomp w ρ U) (cntU U z) := by
    intro n
    have hd0 : (Γ n).dens (⋃ l, U l)ᶜ = 0 := by
      have h1 : Γ.dens (⋃ l, U l)ᶜ = 0 := by rw [hd]; exact hU.compl_zero
      exact le_antisymm (h1 ▸ (Measure.le_sum (fun n => (Γ n).dens) n) _) zero_le
    have hae := (Γ n).ae_mem hUm hd0
    have hi : ∀ l, Measurable ((U l).indicator (1 : X d → ℝ≥0∞)) := fun l => measurable_one.indicator (hU.meas l)
    have hp : ∀ i : Fin n, Measurable fun z : Fin n → Pt d q => (z i).1 := fun i => by fun_prop
    have hwm : ∀ i j : Fin n, Measurable fun z : Fin n → Pt d q => w ((z i).1 - (z j).1) := fun i j => hw.comp ((hp i).sub (hp j))
    have hm3 : ∀ i j : Fin n, Measurable fun z : Fin n → Pt d q => Atil (Acomp w ρ U) U (z i).1 (z j).1 := fun i j => by
      unfold Atil
      exact Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun k _ => (((hi l).comp (hp i)).mul ((hi k).comp (hp j))).const_mul _
    have e1 : (Γ n).ex (fun z => costTwo (Acomp w ρ U) (cntU U z))
        = ∑ i, ∑ j ∈ Finset.univ.erase i, (Γ n).ex fun z => Atil (Acomp w ρ U) U (z i).1 (z j).1 := by
      simp only [← (Γ n).lintegral_law (hm3 _ _)]
      rw [← (Γ n).lintegral_law (measurable_comp_cntU hU.meas _), Finset.sum_congr rfl fun i _ => (lintegral_finsetSum _ fun j _ => hm3 i j).symm,
        ← lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hm3 i j]
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with z hz
      exact (sum_Atil hU.disj _ hz).symm
    have e2 : (Γ n).ex (pairSum w Finset.univ) = ∑ i, ∑ j ∈ Finset.univ.erase i, (Γ n).ex fun z => w ((z i).1 - (z j).1) := by
      simp only [← (Γ n).lintegral_law (hwm _ _)]
      rw [← (Γ n).lintegral_law (measurable_pairSum hw _), Finset.sum_congr rfl fun i _ => (lintegral_finsetSum _ fun j _ => hwm i j).symm,
        ← lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hwm i j]
      rfl
    rw [(Γ n).two_mul_cost hw hwe, e1, e2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    cases n with
    | zero => exact i.elim0
    | succ m => exact hU.pair_ex hd hk hw hwe (Finset.ne_of_mem_erase hj)
  have h3 : 2 * Γ.cost w = 2 * ∑' ν, Γ.cntLaw U ν * costNu (Acomp w ρ U) ν := by
    unfold GC.cost
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    simp only [h1]
    rw [← Γ.sum_cntLaw hU.meas]
    refine tsum_congr fun ν => ?_
    rw [← two_mul_costNu (hU.Acomp_symm hw hwe)]; ring
  exact (ENNReal.mul_right_inj two_ne_zero (by norm_num)).1 h3

end IsComps

end GCOT
