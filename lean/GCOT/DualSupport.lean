import GCOT.RemovalLimit
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Supporting functionals and finite removal rates

Work in any linear space of measurable multipliers on which short segments
through 1 have finite energy. Convexity of the actual grand-canonical
functional bounds opposite slopes. Hahn–Banach gives a support attaining
the left derivative in any prescribed direction, including signed ones.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section
namespace GCOT.GC

variable {d q : ℕ} {s : Stat} {ħ : ℝ} {w : X d → ℝ≥0∞} {ρ : Measure (X d)}
    {S : Submodule ℝ (X d → ℝ)}

/-- Algebraic interior at the reference density, with directions in S. -/
structure DualInterior (q : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞) (ρ : Measure (X d))
    (S : Submodule ℝ (X d → ℝ)) : Prop where
  cost : Measurable w
  finite : universalF d q s ħ w ρ ≠ ∞
  meas : ∀ g : S, Measurable g.val
  segment : ∀ g : S, ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ x, t * g.val x ≤ 1) ∧
    universalF d q s ħ w (removedDens ρ g.val t) ≠ ∞

/-- Supporting inequality at 1 in the coordinates f = 1 − t g.
Infinite energies impose no constraint. -/
def Supports (q : ℕ) (s : Stat) (ħ : ℝ) (w : X d → ℝ≥0∞) (ρ : Measure (X d))
    (ℓ : S →ₗ[ℝ] ℝ) : Prop :=
  ∀ (g : S) (t : ℝ), 0 < t → (∀ x, t * g.val x ≤ 1) →
    universalF d q s ħ w (removedDens ρ g.val t) ≠ ∞ →
    (universalF d q s ħ w ρ).toReal - t * ℓ g ≤
      (universalF d q s ħ w (removedDens ρ g.val t)).toReal

theorem Supports.rate_le {ℓ : S →ₗ[ℝ] ℝ} (h : Supports q s ħ w ρ ℓ) (g : S) :
    removalRate q s ħ w ρ g.val ≤ (ℓ g : EReal) := by
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun hg => iSup_le fun hf => ?_
  rw [EReal.coe_le_coe_iff, removalQuot, div_le_iff₀ ht]
  linarith [h g t ht hg hf]

namespace DualInterior

variable (h : DualInterior q s ħ w ρ S)
include h

private lemma midpoint (g k : S) {t : ℝ} (ht : 0 < t)
    (hg : ∀ x, t * g.val x ≤ 1) (hk : ∀ x, t * k.val x ≤ 1)
    (hgf : universalF d q s ħ w (removedDens ρ g.val t) ≠ ∞)
    (hkf : universalF d q s ħ w (removedDens ρ k.val t) ≠ ∞) :
    removalQuot q s ħ w ρ g.val t + removalQuot q s ħ w ρ k.val t ≤
      removalQuot q s ħ w ρ (g+k).val (t/2) := by
  let a : ℝ≥0 := ⟨1/2, by norm_num⟩
  have ha : a + a = 1 := by apply NNReal.eq; change (1:ℝ)/2 + 1/2 = 1; norm_num
  have hm (f : S) : Measurable (fun x => ENNReal.ofReal (1-t*f.val x)) :=
    (measurable_const.sub ((h.meas f).const_mul t)).ennreal_ofReal
  have he : removedDens ρ (g+k).val (t/2) =
      a • removedDens ρ g.val t + a • removedDens ρ k.val t := by
    have hh : (fun x => ENNReal.ofReal (1-t/2*(g+k).val x)) =
        (a : ℝ≥0∞) • (fun x => ENNReal.ofReal (1-t*g.val x)) +
        (a : ℝ≥0∞) • (fun x => ENNReal.ofReal (1-t*k.val x)) := by
      ext x
      simp only [Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show 1-t/2*(g.val x + k.val x) =
          (a : ℝ)*(1-t*g.val x) + (a : ℝ)*(1-t*k.val x) by
            rw [show (a : ℝ) = 1/2 from rfl]; ring,
        ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (sub_nonneg.mpr (hg x)))
          (mul_nonneg a.coe_nonneg (sub_nonneg.mpr (hk x))),
        ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul a.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]
    unfold removedDens
    rw [hh, withDensity_add_left ((hm g).const_smul _), withDensity_smul _ (hm g),
      withDensity_smul _ (hm k), ENNReal.smul_def, ENNReal.smul_def]
  have hc := universalE_convex (q := q) (s := s) ħ (measurable_pairC h.cost)
    (removedDens ρ g.val t) (removedDens ρ k.val t) ha
  rw [← he, universalE_pairC, universalE_pairC, universalE_pairC] at hc
  have h1 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := a)) hgf
  have h2 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := a)) hkf
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1,h2⟩) hc
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, show (a : ℝ) = 1/2 from rfl] at h3
  unfold removalQuot
  rw [← add_div, div_div_eq_mul_div, div_le_div_iff_of_pos_right ht]
  linarith

/-- The removal rate is a real number, even for signed directions. -/
theorem rate_finite (g : S) :
    removalRate q s ħ w ρ g.val ≠ ⊤ ∧ removalRate q s ħ w ρ g.val ≠ ⊥ := by
  obtain ⟨hbot, hlim⟩ := removal_limit h.cost (h.meas g) h.finite (h.segment g)
  obtain ⟨u, hu, hu', huf⟩ := (eventually_mem_nhdsWithin.and (h.segment (-g))).exists
  change 0 < u at hu
  refine ⟨ne_top_of_le_ne_top (EReal.coe_ne_top (-removalQuot q s ħ w ρ (-g).val u))
    (le_of_tendsto hlim ?_), hbot⟩
  filter_upwards [h.segment g, h.segment (-g), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with t hg hk ht htu
  rw [EReal.coe_le_coe_iff]
  have hi := h.midpoint g (-g) ht hg.1 hk.1 hg.2 hk.2
  have hz : removalQuot q s ħ w ρ (g + -g).val (t/2) = 0 := by
    simp [removalQuot, removedDens, withDensity_one, show (fun _ : X d => (1:ℝ≥0∞)) = 1 by rfl]
  rw [hz] at hi
  linarith [removalQuot_anti h.cost (h.meas (-g)) h.finite ht (le_of_lt htu) hu' huf]

theorem rate_eq (g : S) :
    ((removalRate q s ħ w ρ g.val).toReal : EReal) = removalRate q s ħ w ρ g.val :=
  EReal.coe_toReal (h.rate_finite g).1 (h.rate_finite g).2

theorem limit (g : S) :
    Tendsto (removalQuot q s ħ w ρ g.val) (𝓝[>] 0)
      (𝓝 (removalRate q s ħ w ρ g.val).toReal) := by
  rw [← EReal.tendsto_coe, h.rate_eq]
  exact (removal_limit h.cost (h.meas g) h.finite (h.segment g)).2

omit h in
private lemma rescale {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t * a) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (a := (0:ℝ)) tendsto_id |>.mul_const a),
    eventually_mem_nhdsWithin.mono fun _ ht => mul_pos ht ha⟩

theorem superadd (g k : S) :
    (removalRate q s ħ w ρ g.val).toReal + (removalRate q s ħ w ρ k.val).toReal ≤
      (removalRate q s ħ w ρ (g+k).val).toReal := by
  refine le_of_tendsto_of_tendsto ((h.limit g).add (h.limit k))
    ((h.limit (g+k)).comp (rescale (show (0:ℝ) < 1/2 by norm_num))) ?_
  filter_upwards [h.segment g, h.segment k, self_mem_nhdsWithin] with t hg hk ht
  simpa only [Function.comp_apply, mul_one_div] using h.midpoint g k ht hg.1 hk.1 hg.2 hk.2

theorem hom {a : ℝ} (ha : 0 < a) (g : S) :
    (removalRate q s ħ w ρ (a • g).val).toReal = a * (removalRate q s ħ w ρ g.val).toReal := by
  refine tendsto_nhds_unique (h.limit (a • g))
    ((((h.limit g).comp (rescale ha)).const_mul a).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Function.comp_apply, removalQuot, removedDens, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, mul_assoc]
  field_simp

omit h in
private lemma extend {E : Type*} [AddCommGroup E] [Module ℝ E] (p : E → ℝ)
    (hm : ∀ a : ℝ, 0 < a → ∀ x, p (a • x) = a * p x)
    (ha : ∀ x y, p (x+y) ≤ p x + p y) (x : E) :
    ∃ l : E →ₗ[ℝ] ℝ, l x = p x ∧ ∀ y, l y ≤ p y := by
  have hz : p 0 = 0 := by
    have := hm 2 (by norm_num) 0
    rw [smul_zero] at this
    linarith
  let f : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' x (p x) (by
    intro c hc
    rcases smul_eq_zero.mp hc with h0|h0
    · simp [h0]
    · simp [h0, hz])
  have hf : ∀ y : f.domain, f y ≤ p y := by
    rintro ⟨y,hy⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases lt_trichotomy a 0 with hneg|rfl|hpos
    · have hs := ha (a • x) (-a • x)
      rw [hm _ (neg_pos.mpr hneg), neg_smul, add_neg_cancel, hz] at hs
      linarith
    · simp [hz]
    · exact (hm a hpos x).symm.le
  obtain ⟨l,hl,hl'⟩ := exists_extension_of_le_sublinear f p hm ha hf
  refine ⟨l, ?_, hl'⟩
  rw [← f.domain.coe_mk x (Submodule.mem_span_singleton_self _), hl]
  unfold f
  exact LinearPMap.mkSpanSingleton'_apply_self _ _ _ _

theorem supports_of_le (ℓ : S →ₗ[ℝ] ℝ)
    (hb : ∀ k : S, (removalRate q s ħ w ρ k.val).toReal ≤ ℓ k) :
    Supports q s ħ w ρ ℓ := by
  intro k t ht hk hf
  have hq : (removalQuot q s ħ w ρ k.val t : EReal) ≤ removalRate q s ħ w ρ k.val := by
    unfold removalRate
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le hk (le_iSup_of_le hf le_rfl)))
  rw [← h.rate_eq k, EReal.coe_le_coe_iff] at hq
  have hu := hq.trans (hb k)
  rw [removalQuot, div_le_iff₀ ht] at hu
  linarith

omit h in
private lemma super_support {E : Type*} [AddCommGroup E] [Module ℝ E] (r : E → ℝ)
    (hm : ∀ a : ℝ, 0 < a → ∀ x, r (a • x) = a * r x)
    (ha : ∀ x y, r x + r y ≤ r (x+y)) (x : E) :
    ∃ l : E →ₗ[ℝ] ℝ, r x = l x ∧ ∀ y, r y ≤ l y := by
  obtain ⟨L,hL,hb⟩ := extend (fun y => -r y) (fun a h₀ k => by rw [hm a h₀, mul_neg])
    (fun k l => by rw [← neg_add]; exact neg_le_neg (ha k l)) x
  refine ⟨-L, ?_, fun k => le_neg.mpr (hb k)⟩
  rw [LinearMap.neg_apply, hL, neg_neg]

private lemma tangent (g : S) : ∃ ℓ : S →ₗ[ℝ] ℝ, (removalRate q s ħ w ρ g.val).toReal = ℓ g ∧
    ∀ k : S, (removalRate q s ħ w ρ k.val).toReal ≤ ℓ k := by
  apply super_support (fun k : S => (removalRate q s ħ w ρ k.val).toReal) _ _ g
  · intro a ha k
    exact h.hom ha k
  · exact h.superadd

/-- The supporting functional can attain the left derivative in a prescribed direction. -/
theorem exists_support (g : S) :
    ∃ ℓ : S →ₗ[ℝ] ℝ, Supports q s ħ w ρ ℓ ∧ removalRate q s ħ w ρ g.val = (ℓ g : EReal) := by
  obtain ⟨ℓ,he,hl⟩ := h.tangent g
  exact ⟨ℓ, h.supports_of_le ℓ hl, (h.rate_eq g).symm.trans (congrArg (fun x : ℝ => (x : EReal)) he)⟩

theorem minimum (g : S) :
    IsLeast {r : ℝ | ∃ ℓ : S →ₗ[ℝ] ℝ, Supports q s ħ w ρ ℓ ∧ ℓ g = r}
      (removalRate q s ħ w ρ g.val).toReal := by
  obtain ⟨ℓ,hs,he⟩ := h.exists_support g
  refine ⟨⟨ℓ,hs, by rw [he, EReal.toReal_coe]⟩, ?_⟩
  rintro _ ⟨l,hl,rfl⟩
  rw [← EReal.coe_le_coe_iff, h.rate_eq]
  exact hl.rate_le g

end DualInterior
end GCOT.GC
