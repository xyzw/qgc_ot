import GCOT.CanReturn
import GCOT.CanLocal

/-!
# Reassembling the remainders at positive exchange rate

We keep the host in every branch and both groups in each exchange branch.
The incoming particle and its N−1 companions are counted with the same
constant weight by normalization over the host.
-/
open MeasureTheory
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

namespace GCOT.CanRepair
open CanSwap
variable {d q N : ℕ} {s : Stat} {w : X d → ℝ≥0∞} {ħ : ℝ}

variable {P : Type} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
  {V : P × (Fin N → Pt d q) → ℂ} {C : Comp d q s N} {i : Fin N} {r R p t M : ℝ} {L : ℝ≥0}

theorem unscaled (hw : Measurable w) (hwe : ∀ x, w (-x) = w x)
    (hs : CanScale C r R p) (hV : Measurable V) (had : s.Adm (Finset.univ.erase i) V)
    (hfin : mass μ V ≠ ∞) (hk : kin μ V ≠ ∞) (ħ : ℝ)
    (hL : ∀ j, LipschitzWith L (rate C r R i j)) (hM : ∀ j x, |rate C r R i j x| ≤ M)
    (ht : 0 < t) (htM : t * (N * M ^ 2) ≤ 1 / 2) :
    ∃ A : Comp d q s N,
      A.trace = mass μ V + ENNReal.ofReal t * N * mass μ V ∧
      (∀ φ : X d → ℝ≥0∞, Measurable φ → (∫⁻ x, φ x ∂A.dens) =
        mass μ V * (∫⁻ x, φ x ∂C.dens) + ENNReal.ofReal t * N * expect μ V (oneSum φ Finset.univ)) ∧
      2 * A.energy ħ w ≤ 2 * (mass μ V * C.energy ħ w) + ENNReal.ofReal t * N *
        (2 * (ENNReal.ofReal (ħ^2) * kin μ V) + expect μ V (pairSum w (Finset.univ.erase i)) +
          2 * (mass μ V * canB N s ħ w r R p)) +
        2 * (ENNReal.ofReal t ^ 2 * (ENNReal.ofReal (ħ^2) * (error d N M L (mass μ V) (kin μ V) + N))) := by
  let ν := μ.prod C.μ
  let f := tens V C.ψ
  let u := rate C r R i
  let g := canBranch f u t
  let T := ENNReal.ofReal t
  let m := mass μ V
  let W := 2 * ((N-1:ℕ) : ℝ≥0∞) * supW w r
  let G := ENNReal.ofReal (4*p/((1-2*p)*(R-r)^2))
  let J := 2 * s.bC d * ENNReal.ofReal (1/r^2)
  have hT : 0 < T := ENNReal.ofReal_pos.mpr ht
  have hf : Measurable f := measurable_tens hV C.meas
  have hg : ∀ o, Measurable (g o) := fun o => measurable_canBranch hf hL o
  have h0 : 0 ≤ M := (abs_nonneg _).trans (hM i 0)
  have hn : ∀ j x, ∫⁻ y, ENNReal.ofReal (u j (joinP (x,y)) ^ 2) ∂C.plaw = 1 := hs.normL i
  have hm (j : Fin N) : mass ν (g (some j)) = T * m := by
    rw [mass_eq_expect, show m = expect μ V 1 from mass_eq_expect μ V]
    exact selected μ C hV hL ht.le hn j (H := 1) measurable_one
  have hmt : mass ν (g none) + (∑ j, mass ν (g (some j))) = m := by
    have a := all_right μ C hV hL hM ht.le htM (H := 1) measurable_one
    rw [← C.trace_eq_ex, hs.trace, mul_one] at a
    simp_rw [mass_eq_expect]
    exact a
  have hmf : mass ν (g none) ≠ ∞ := ne_top_of_le_ne_top hfin (le_self_add.trans_eq hmt)
  obtain ⟨ha,hb⟩ := admissible had C t r R
  obtain ⟨B,bt,bd,bc,bk⟩ := Comp.extract_fixed ν (leftS N N)ᶜ (group_compl_card none)
    (hg none) hmf ha
  have hsupp (j : Fin N) (z) (hz : g (some j) z ≠ 0) : canL C r R (i,j) (pos z.2) ≠ 0 := by
    intro he
    simp [g, canBranch, smallG, u, rate, he] at hz
  have reg (j : Fin N) := canonical_regroup ν hs.pos (group_card (some (i,j)))
    (group_compl_card (some (i,j))) (i := Sum.inr j) (j := Sum.inl i)
    (by simp) (by simp) (hg (some j)) (by rw [hm]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (hb j).1 (hb j).2 (by
      intro z hz
      have hh := hsupp j z hz
      constructor
      · rintro (l | l) hl hne
        · exact hs.right hh (by simpa using hl)
        · simp at hl; subst l; contradiction
      · rintro (l | l) hl hne
        · simp at hl; subst l; contradiction
        · exact hs.left hh (by simpa using hl)) (T^2) (by rw [sq]; exact ENNReal.mul_pos hT.ne' hT.ne')
  choose D dt dd dc dk using reg
  obtain ⟨F,ft,fd,fe⟩ := Comp.exists_sum_same ħ hw Finset.univ D
  refine ⟨B.add F,?_,?_,?_⟩
  · rw [Comp.trace_add, bt, ft]
    simp only [dt, two_mul, Finset.sum_add_distrib]
    rw [← add_assoc, hmt]
    simp only [hm, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [T, m]; ring
  · intro φ hφ
    have eq : (oneSum (q := q) φ (leftS N N)ᶜ) = fun z => oneSum φ Finset.univ (z ∘ Sum.inr) := by
      ext1 z; unfold oneSum; rw [sum_leftS_compl]; rfl
    have ee (j : Fin N) : (∫⁻ x, φ x ∂(D j).dens) =
        expect ν (g (some j)) (fun z => oneSum φ Finset.univ (z ∘ Sum.inr)) +
          T * expect μ V (oneSum φ Finset.univ) := by
      have eo : (oneSum (q := q) φ (Finset.univ : Finset (Fin N ⊕ Fin N))) =
          fun z => oneSum φ Finset.univ (z ∘ Sum.inr) + oneSum φ Finset.univ (z ∘ Sum.inl) := by
        ext1 z; simp [oneSum,Fintype.sum_sum_type, add_comm]
      have mr : Measurable fun z : Fin N ⊕ Fin N → Pt d q => oneSum φ Finset.univ (z ∘ Sum.inr) :=
        (measurable_oneSum hφ _).comp (by fun_prop)
      rw [dd j φ hφ, eo, expect_add ν (hg _) mr]
      exact congrArg (_ + ·) (selected μ C hV hL ht.le hn j (measurable_oneSum hφ _))
    rw [Comp.dens_add, lintegral_add_measure, bd φ hφ, eq, fd, lintegral_finsetSum_measure]
    simp_rw [ee]
    have ar := all_right μ C hV hL hM ht.le htM (measurable_oneSum hφ Finset.univ)
    rw [Finset.sum_add_distrib, ← add_assoc, ar, ← C.lintegral_dens hφ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [T]; ring
  · have hcost : 2 * B.cost w + ∑ j, 2 * (D j).cost w ≤
        m * (2 * C.cost w) + T * N *
          (expect μ V (pairSum w (Finset.univ.erase i)) + 2 * W * m) := by
      have step (j : Fin N) : 2 * (D j).cost w ≤
          expect ν (g (some j)) (fun z => pairSum w Finset.univ (z ∘ Sum.inr)) +
          T * (expect μ V (pairSum w (Finset.univ.erase i)) + 2 * W * m) := by
        rw [dc j w hw hwe]
        refine (branch_cost hs hw hwe ν (hg _) j (hsupp j)).trans (le_of_eq ?_)
        rw [hm, selected μ C hV hL ht.le hn j (measurable_pairSum hw _)]
        dsimp [W,T]; ring
      refine (add_le_add le_rfl (Finset.sum_le_sum fun j _ => step j)).trans (le_of_eq ?_)
      have ee : pairSum (q := q) w (leftS N N)ᶜ = fun z => pairSum w Finset.univ (z ∘ Sum.inr) :=
        funext (pairSum_leftS_compl w)
      have ar := all_right μ C hV hL hM ht.le htM (measurable_pairSum hw Finset.univ)
      rw [bc w hw hwe, ee, Finset.sum_add_distrib, ← add_assoc, ar, ← C.two_mul_cost hw hwe,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [m]; ring
    have hgrad (j : Fin N) : ∀ᵐ x : Fin N → X d, (∫⁻ y, gradSqP (u j) (joinP (x,y)) ∂C.plaw) ≤ G := by
      simpa only [u, rate, G, one_mul, gradSqP_const, one_pow, ENNReal.ofReal_one, zero_add] using
        hs.gradL (BL.const 1) i j
    have hkin : B.kinetic + ∑ j, (D j).kinetic ≤
        m * C.kinetic + T*N*(kin μ V + m*G) + T^2 * error d N M L m (kin μ V) +
        N * (J * (T*m) + T^2) := by
      refine (add_le_add bk (Finset.sum_le_sum fun j _ => dk j)).trans ?_
      simp_rw [hm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← add_assoc, ← add_assoc, mul_add (N:ℝ≥0∞)]
      exact (add_le_add (add_le_add (energy_bound μ C hV hfin hk hs.trace hL hM h0 ht.le htM hn hgrad)
        le_rfl) le_rfl).trans_eq (add_assoc _ _ _)
    have he : (B.add F).energy ħ w ≤ B.energy ħ w + ∑ j, (D j).energy ħ w := by
      refine le_trans ?_ (add_le_add le_rfl fe)
      unfold Comp.energy
      rw [Comp.cost_add hw, add_add_add_comm (_ * _) (B.cost w) (_ * _), ← mul_add]
      exact add_le_add_left (mul_le_mul_right (Comp.kinetic_add_le _ _) _) _
    have ec : ENNReal.ofReal (ħ ^ 2 / r ^ 2) =
        ENNReal.ofReal (ħ ^ 2) * ENNReal.ofReal (1/r^2) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
    refine (mul_le_mul_right he 2).trans ?_
    refine le_trans (le_of_eq ?_) ((add_le_add (mul_le_mul_right hkin (2*ENNReal.ofReal (ħ^2))) hcost).trans
      (le_of_eq ?_))
    · unfold Comp.energy
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    · unfold canB Comp.energy
      rw [ec]
      dsimp [T, m, G, J, W]; ring

end GCOT.CanRepair

