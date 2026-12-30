import GCOT.NecProd

/-!
# The unit tube
-/

open MeasureTheory Filter Topology Set Laplacian
open scoped ENNReal NNReal InnerProductSpace

namespace GCOT

variable {d : ℕ}

/-! ### The profile in the other directions -/

/-- A bump on `(-w,w)`. -/
noncomputable def crs (w u : ℝ) : ℝ := stp (1 - u / w) * stp (1 + u / w)

lemma contDiff_crs (w : ℝ) : ContDiff ℝ 2 (crs w) := by
  unfold crs
  have h1 : ContDiff ℝ 2 fun u : ℝ => 1 - u / w := by fun_prop
  have h2 : ContDiff ℝ 2 fun u : ℝ => 1 + u / w := by fun_prop
  exact ((stp_contDiff (n := 2)).comp h1).mul ((stp_contDiff (n := 2)).comp h2)

lemma crs_nonneg (w u : ℝ) : 0 ≤ crs w u := mul_nonneg (stp_nonneg _) (stp_nonneg _)

lemma crs_ne {w : ℝ} (hw : 0 < w) (u : ℝ) : crs w u ≠ 0 ↔ |u| < w := by
  unfold crs
  constructor
  · intro h
    have h1 : 0 < 1 - u / w := by by_contra h2; exact h (by rw [stp_zero (not_lt.1 h2), zero_mul])
    have h2 : 0 < 1 + u / w := by by_contra h2; exact h (by rw [stp_zero (not_lt.1 h2), mul_zero])
    rw [abs_lt]
    have h3 : u / w < 1 := by linarith
    have h4 : -1 < u / w := by linarith
    rw [div_lt_one hw] at h3
    rw [lt_div_iff₀ hw] at h4
    constructor <;> linarith
  · intro h
    rw [abs_lt] at h
    have h3 : u / w < 1 := by rw [div_lt_one hw]; exact h.2
    have h4 : -1 < u / w := by rw [lt_div_iff₀ hw]; linarith [h.1]
    exact (mul_pos (stp_pos (by linarith)) (stp_pos (by linarith))).ne'

lemma hasCompactSupport_crs {w : ℝ} (hw : 0 < w) : HasCompactSupport (crs w) :=
  HasCompactSupport.intro (isCompact_Icc (a := -w) (b := w)) fun x hx => by
    by_contra h
    have := (crs_ne hw x).1 h
    rw [abs_lt] at this
    exact hx ⟨this.1.le, this.2.le⟩

lemma hasCompactSupport_prH {a : ℝ} (ha : 0 < a) : HasCompactSupport (prH a) :=
  HasCompactSupport.intro (isCompact_Icc (a := a) (b := 1)) fun x hx => by
    by_contra h
    have := (prH_ne ha).1 h
    exact hx ⟨this.1.le, this.2.le⟩

lemma hasCompactSupport_prG {a : ℝ} (ha : 0 < a) : HasCompactSupport (prG a) := (hasCompactSupport_prH ha).mul_right

/-! ### Integrals of the profile -/

/-- The mass of the profile. -/
lemma mass_prH_ge {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 16) : 1 / 4 ≤ ∫⁻ r, ENNReal.ofReal (prH a r ^ 2) := by
  calc (1 / 4 : ℝ≥0∞) = ∫⁻ _ in Icc (1 / 4 : ℝ) (1 / 2), 1 := by
        rw [setLIntegral_one, Real.volume_Icc, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    _ ≤ ∫⁻ r in Icc (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal (prH a r ^ 2) := by
        refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
        have hr0 : 0 < r := by linarith [hr.1]
        rw [prH_sq_eq ha (by linarith [hr.1]) (by linarith [hr.2])]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 (by linarith [hr.2]) (by norm_num))
    _ ≤ _ := setLIntegral_le_lintegral _ _

lemma lintegral_prH_le {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ≥0∞) :
    ∫⁻ r, F r * ENNReal.ofReal (prH a r ^ 2) ≤ ∫⁻ r in Ioo (0 : ℝ) 1, F r * ENNReal.ofReal (r ^ (-1 / 4 : ℝ)) := by
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun r => ?_
  by_cases h : prH a r = 0
  · rw [h]; simp
  · obtain ⟨h1, h2⟩ := (prH_ne ha).1 h
    have hr : 0 < r := ha.trans h1
    rw [indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr, h2⟩)]
    gcongr
    exact prH_sq_le a hr

lemma lintegral_rpow_quarter : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-1 / 4 : ℝ)) ≤ 2 := by
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ (-1 / 4 : ℝ)) volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : ∫ r in (0 : ℝ)..1, r ^ (-1 / 4 : ℝ) = 4 / 3 := by
    rw [integral_rpow (Or.inl (by norm_num))]; norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using Real.rpow_nonneg hr.1.le _)]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h2
  rw [h2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

lemma mass_prH_le {a : ℝ} (ha : 0 < a) : ∫⁻ r, ENNReal.ofReal (prH a r ^ 2) ≤ 2 := by
  have := lintegral_prH_le ha fun _ => 1
  simp only [one_mul] at this
  exact this.trans lintegral_rpow_quarter

/-- The mass close to the origin. -/
lemma inv_prH_ge {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 16) :
    ENNReal.ofReal (1 / (4 * a ^ (1 / 4 : ℝ))) ≤ ∫⁻ r, ENNReal.ofReal (1 / r) * ENNReal.ofReal (prH a r ^ 2) := by
  set q := a ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos ha _
  calc ENNReal.ofReal (1 / (4 * q)) = ∫⁻ _ in Icc (2 * a) (4 * a), ENNReal.ofReal (1 / (4 * a) * (1 / (2 * q))) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring
    _ ≤ ∫⁻ r in Icc (2 * a) (4 * a), ENNReal.ofReal (1 / r) * ENNReal.ofReal (prH a r ^ 2) := by
        refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
        have hr0 : 0 < r := by linarith [hr.1]
        rw [prH_sq_eq ha hr.1 (by linarith [hr.2]), ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hr0 hr.2)) (ENNReal.ofReal_le_ofReal ?_)
        have h1 : r ^ (1 / 4 : ℝ) ≤ 2 * q := by
          calc r ^ (1 / 4 : ℝ) ≤ (16 * a) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hr0.le (by linarith [hr.2]) (by norm_num)
            _ = 2 * q := by
              rw [Real.mul_rpow (by norm_num) ha.le]
              congr 1
              rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, Real.rpow_neg hr0.le, one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hr0 _) h1
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-! ### The unit tube -/

/-- The unit tube, with its two functions. -/
structure UTube (d : ℕ) [NeZero d] (a w K : ℝ) (b g : X d → ℝ) : Prop where
  hb : ContDiff ℝ 2 b
  hbc : HasCompactSupport b
  hb0 : ∀ y, 0 ≤ b y
  hg : ContDiff ℝ 2 g
  hgc : HasCompactSupport g
  hg0 : ∀ y, 0 ≤ g y
  supp : ∀ y, b y ≠ 0 ↔ (a < y 0 ∧ y 0 < 1) ∧ ∀ k, k ≠ 0 → |y k| < w
  suppg : ∀ y, g y ≠ 0 ↔ b y ≠ 0
  comp : ∀ y, b y ≠ 0 → Δ g y / g y ≤ Δ b y / b y + (4 * K + 1) - a ^ (1 / 4 : ℝ) / 8 / y 0
  norm : ∫⁻ y, ENNReal.ofReal (b y ^ 2) = 1
  upper : ∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ y, F (y 0) * ENNReal.ofReal (b y ^ 2)
    ≤ 4 * ∫⁻ r in Ioo (0 : ℝ) 1, F r * ENNReal.ofReal (r ^ (-1 / 4 : ℝ))
  lower : ENNReal.ofReal (1 / (8 * a ^ (1 / 4 : ℝ))) ≤ ∫⁻ y, ENNReal.ofReal (1 / y 0) * ENNReal.ofReal (b y ^ 2)

/-- The factors. -/
noncomputable def facs (d : ℕ) [NeZero d] (w : ℝ) (f : ℝ → ℝ) (k : Fin d) : ℝ → ℝ := if k = 0 then f else crs w

section facs

variable [NeZero d] {w : ℝ} (hw : 0 < w) {f : ℝ → ℝ}

lemma facs_zero : facs d w f 0 = f := by unfold facs; simp

lemma facs_ne {k : Fin d} (hk : k ≠ 0) : facs d w f k = crs w := by unfold facs; simp [hk]

lemma contDiff_facs (hf : ContDiff ℝ 2 f) (k : Fin d) : ContDiff ℝ 2 (facs d w f k) := by
  unfold facs; split_ifs
  · exact hf
  · exact contDiff_crs w

include hw in
lemma hasCompactSupport_facs (hf : HasCompactSupport f) (k : Fin d) : HasCompactSupport (facs d w f k) := by
  unfold facs; split_ifs
  · exact hf
  · exact hasCompactSupport_crs hw

lemma facs_nonneg (hf : ∀ x, 0 ≤ f x) (k : Fin d) (x : ℝ) : 0 ≤ facs d w f k x := by
  unfold facs; split_ifs
  · exact hf x
  · exact crs_nonneg w x

include hw in
lemma prodF_facs_ne (y : X d) : prodF (facs d w f) y ≠ 0 ↔ f (y 0) ≠ 0 ∧ ∀ k : Fin d, k ≠ 0 → |y k| < w := by
  unfold prodF
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h
    refine ⟨by have := h 0 (Finset.mem_univ _); rwa [facs_zero] at this, fun k hk => ?_⟩
    have := h k (Finset.mem_univ _)
    rw [facs_ne hk] at this
    exact (crs_ne hw _).1 this
  · rintro ⟨h1, h2⟩ k -
    by_cases hk : k = 0
    · subst hk; rwa [facs_zero]
    · rw [facs_ne hk]; exact (crs_ne hw _).2 (h2 k hk)

end facs

theorem exists_utube (d : ℕ) [NeZero d] {a w K : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 16) (hw : 0 < w) (hK0 : 0 ≤ K) (hK : ∀ x, deriv stp x ≤ K) :
    ∃ b g : X d → ℝ, UTube d a w K b g := by
  have hH2 := contDiff_prH ha
  have hG2 := contDiff_prG ha
  have hHc := hasCompactSupport_prH ha
  have hGc := hasCompactSupport_prG ha
  have hG0 : ∀ r, 0 ≤ prG a r := fun r => by
    by_cases h : prH a r = 0
    · unfold prG; rw [h, zero_mul]
    · obtain ⟨h1, h2⟩ := (prH_ne ha).1 h
      exact mul_nonneg (prH_nonneg ha r) (by linarith [(prF_mem ha h1.le h2.le).1])
  have hGne : ∀ r, prG a r ≠ 0 ↔ prH a r ≠ 0 := fun r => by
    constructor
    · intro h h2; exact h (by unfold prG; rw [h2, zero_mul])
    · intro h
      obtain ⟨h1, h2⟩ := (prH_ne ha).1 h
      exact mul_ne_zero h (by linarith [(prF_mem ha h1.le h2.le).1] : (0 : ℝ) < prF a r).ne'
  -- compact supports
  have hcs : ∀ f : ℝ → ℝ, (∀ r, f r ≠ 0 → a < r ∧ r < 1) → HasCompactSupport (prodF (facs d w f)) := fun f hf => by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : X d) (√(∑ _k : Fin d, (1 + w) ^ 2))) fun y hy => ?_
    by_contra h
    obtain ⟨h1, h2⟩ := (prodF_facs_ne hw y).1 h
    refine hy ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
    have h3 : |y k| ≤ 1 + w := by
      by_cases hk : k = 0
      · subst hk; have := hf _ h1; rw [abs_of_pos (ha.trans this.1)]; linarith [this.2]
      · linarith [h2 k hk]
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  set b : X d → ℝ := prodF (facs d w (prH a)) with hb
  set g : X d → ℝ := prodF (facs d w (prG a)) with hg
  have hb2 : ContDiff ℝ 2 b := contDiff_prodF (contDiff_facs hH2)
  have hg2 : ContDiff ℝ 2 g := contDiff_prodF (contDiff_facs hG2)
  have hbc : HasCompactSupport b := hcs _ fun r => (prH_ne ha).1
  have hgc : HasCompactSupport g := hcs _ fun r h => (prH_ne ha).1 ((hGne r).1 h)
  have hb0 : ∀ y, 0 ≤ b y := fun y => Finset.prod_nonneg fun k _ => facs_nonneg (prH_nonneg ha) k _
  have hg0 : ∀ y, 0 ≤ g y := fun y => Finset.prod_nonneg fun k _ => facs_nonneg hG0 k _
  have hbs : ∀ y, b y ≠ 0 ↔ (a < y 0 ∧ y 0 < 1) ∧ ∀ k, k ≠ 0 → |y k| < w := fun y => by rw [hb, prodF_facs_ne hw, prH_ne ha]
  have hgs : ∀ y, g y ≠ 0 ↔ b y ≠ 0 := fun y => by rw [hb, hg, prodF_facs_ne hw, prodF_facs_ne hw, hGne]
  have hcomp : ∀ y, b y ≠ 0 → Δ g y / g y ≤ Δ b y / b y + (4 * K + 1) - a ^ (1 / 4 : ℝ) / 8 / y 0 := fun y hy => by
    obtain ⟨⟨h1, h2⟩, -⟩ := (hbs y).1 hy
    rw [hg, hb, quot_prodF (contDiff_facs hG2) ((hgs y).2 hy), quot_prodF (contDiff_facs hH2) hy,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), ← Finset.add_sum_erase (a := (0 : Fin d)) _ (fun c => deriv (deriv (facs d w (prH a) c)) (y c) / _) (Finset.mem_univ (0 : Fin d)),
      facs_zero, facs_zero]
    have h3 := prG_ineq ha (by linarith) hK0 hK h1 h2
    have h4 : ∑ c ∈ Finset.univ.erase (0 : Fin d), deriv (deriv (facs d w (prG a) c)) (y c) / facs d w (prG a) c (y c)
        = ∑ c ∈ Finset.univ.erase (0 : Fin d), deriv (deriv (facs d w (prH a) c)) (y c) / facs d w (prH a) c (y c) :=
      Finset.sum_congr rfl fun c hc => by rw [facs_ne (Finset.ne_of_mem_erase hc), facs_ne (Finset.ne_of_mem_erase hc)]
    rw [h4]
    linarith
  -- integrals
  have hmarg : ∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ y, F (y 0) * ENNReal.ofReal (b y ^ 2)
      = (∏ k ∈ Finset.univ.erase (0 : Fin d), ∫⁻ x, ENNReal.ofReal (facs d w (prH a) k x ^ 2)) * ∫⁻ r, F r * ENNReal.ofReal (prH a r ^ 2) := fun F hF => by
    have := lintegral_marg_prod (G := facs d w (prH a)) (fun k => (contDiff_facs hH2 k).continuous) (hasCompactSupport_facs hw hHc) 0 hF
    rw [facs_zero] at this; exact this
  set c : ℝ≥0∞ := ∏ k ∈ Finset.univ.erase (0 : Fin d), ∫⁻ x, ENNReal.ofReal (facs d w (prH a) k x ^ 2) with hc
  set Z₁ : ℝ≥0∞ := ∫⁻ r, ENNReal.ofReal (prH a r ^ 2) with hZ₁
  have hZ : ∫⁻ y, ENNReal.ofReal (b y ^ 2) = c * Z₁ := by
    have := hmarg (fun _ => 1) measurable_const
    simpa using this
  have hbi : Integrable fun y => b y ^ 2 := (hb2.continuous.pow 2).integrable_of_hasCompactSupport (by simp_rw [sq]; exact hbc.mul_right)
  have hZt : c * Z₁ ≠ ∞ := by rw [← hZ]; exact hbi.lintegral_lt_top.ne
  have hZ10 : Z₁ ≠ 0 := by
    have h1 : (1 / 4 : ℝ≥0∞) ≤ Z₁ := mass_prH_ge ha ha2
    exact (lt_of_lt_of_le (by simp) h1).ne'
  have hZ1t : Z₁ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top (mass_prH_le ha)
  have hc0 : c ≠ 0 := by
    rw [hc, Finset.prod_ne_zero_iff]
    intro k hk
    rw [facs_ne (Finset.ne_of_mem_erase hk)]
    intro h0
    have hmc : Measurable fun x => ENNReal.ofReal (crs w x ^ 2) := ((contDiff_crs w).continuous.measurable.pow_const 2).ennreal_ofReal
    rw [lintegral_eq_zero_iff hmc] at h0
    have h1 : ∀ᵐ x : ℝ, x ∉ Ioo (-w) w := by
      filter_upwards [h0] with x hx hx2
      have h2 := (crs_ne hw x).2 (abs_lt.2 hx2)
      have h3 : crs w x ^ 2 ≤ 0 := by simpa using hx
      exact h2 (by nlinarith [sq_nonneg (crs w x)])
    have h2 : volume (Ioo (-w) w) = 0 := by
      have := ae_iff.1 h1
      simp only [not_not, ofPred_mem_eq] at this
      exact this
    rw [Real.volume_Ioo] at h2
    have := ENNReal.ofReal_eq_zero.1 h2
    linarith
  -- normalization
  set Z : ℝ := (c * Z₁).toReal with hZr
  have hZ0 : 0 < Z := ENNReal.toReal_pos (mul_ne_zero hc0 hZ10) hZt
  have hZe : ENNReal.ofReal Z = c * Z₁ := ENNReal.ofReal_toReal hZt
  set e : ℝ := (√Z)⁻¹ with he
  have he0 : 0 < e := inv_pos.2 (Real.sqrt_pos.2 hZ0)
  have he2 : e ^ 2 = Z⁻¹ := by rw [he, inv_pow, Real.sq_sqrt hZ0.le]
  have hsq : ∀ y, ENNReal.ofReal ((e * b y) ^ 2) = (c * Z₁)⁻¹ * ENNReal.ofReal (b y ^ 2) := fun y => by
    rw [mul_pow, he2, ENNReal.ofReal_mul (inv_nonneg.2 hZ0.le), ENNReal.ofReal_inv_of_pos hZ0, hZe]
  have hinv : ∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ y, F (y 0) * ENNReal.ofReal ((e * b y) ^ 2) = Z₁⁻¹ * ∫⁻ r, F r * ENNReal.ofReal (prH a r ^ 2) := fun F hF => by
    simp_rw [hsq]
    have h1 : ∀ y : X d, F (y 0) * ((c * Z₁)⁻¹ * ENNReal.ofReal (b y ^ 2)) = (c * Z₁)⁻¹ * (F (y 0) * ENNReal.ofReal (b y ^ 2)) := fun y => by ring
    simp_rw [h1]
    have hct : c ≠ ∞ := fun h => hZt (by rw [h, ENNReal.top_mul hZ10])
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (mul_ne_zero hc0 hZ10)), hmarg F hF, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)]
    calc c⁻¹ * Z₁⁻¹ * (c * ∫⁻ r, F r * ENNReal.ofReal (prH a r ^ 2)) = c⁻¹ * c * (Z₁⁻¹ * ∫⁻ r, F r * ENNReal.ofReal (prH a r ^ 2)) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hc0 hct, one_mul]
  have hlap : ∀ y, Δ (fun y => e * b y) y = e * Δ b y := fun y => by
    exact InnerProductSpace.laplacian_smul (𝕜 := ℝ) e (f := b) (x := y) hb2.contDiffAt
  refine ⟨fun y => e * b y, g, ?_⟩
  exact {
    hb := contDiff_const.mul hb2
    hbc := hbc.mul_left
    hb0 := fun y => mul_nonneg he0.le (hb0 y)
    hg := hg2
    hgc := hgc
    hg0 := hg0
    supp := fun y => by rw [← hbs y]; simp [he0.ne']
    suppg := fun y => by rw [hgs y]; simp [he0.ne']
    comp := fun y hy => by
      have hy' : b y ≠ 0 := right_ne_zero_of_mul hy
      rw [hlap, mul_div_mul_left _ _ he0.ne']
      exact hcomp y hy'
    norm := by
      have := hinv (fun _ => 1) measurable_const
      simp only [one_mul] at this
      rw [this, ENNReal.inv_mul_cancel hZ10 hZ1t]
    upper := fun F hF => by
      rw [hinv F hF]
      refine mul_le_mul' ?_ (lintegral_prH_le ha F)
      have h1 : (1 / 4 : ℝ≥0∞) ≤ Z₁ := mass_prH_ge ha ha2
      calc Z₁⁻¹ ≤ (1 / 4 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 h1
        _ = 4 := by rw [one_div, inv_inv]
    lower := by
      rw [hinv (fun r => ENNReal.ofReal (1 / r)) (by fun_prop)]
      have h1 := inv_prH_ge ha ha2
      have h2 : Z₁ ≤ 2 := mass_prH_le ha
      calc ENNReal.ofReal (1 / (8 * a ^ (1 / 4 : ℝ))) = 2⁻¹ * ENNReal.ofReal (1 / (4 * a ^ (1 / 4 : ℝ))) := by
            rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; field_simp; ring
        _ ≤ _ := mul_le_mul' (ENNReal.inv_le_inv.2 h2) h1 }

end GCOT
