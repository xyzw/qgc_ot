import GCOT.Stability

/-!
# A law-preserving variation of two real amplitudes

We work with the unnormalized mixture of weights c and 1. The construction uses
only absolute values, minima, norms and the Lipschitz map (w,t) ↦ √(w²-t²)
on the cone 0 ≤ 2t ≤ w. This also handles the common zero set.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν} {f g : Z → ℝ}

lemma Flow.Reg.rsub (hf : τ.Reg f) (hg : τ.Reg g) : τ.Reg fun z => f z - g z := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hf.add (hg.deriv_const_mul (-1)).1

lemma Flow.Reg.local_eq (hf : τ.Reg f) (hg : τ.Reg g) :
    ∀ᵐ z ∂ν, f z = g z → τ.deriv f z = τ.deriv g z := by
  obtain ⟨hn, hd⟩ := hg.deriv_const_mul (-1)
  filter_upwards [(hf.add hn).deriv_eq_zero, hf.deriv_add hn, hd] with z hz h1 h2 he
  have h3 := hz (by simp [he])
  rw [h1, h2] at h3
  linarith

lemma Flow.Reg.rabs (hf : τ.Reg f) : τ.Reg fun z => |f z| := by
  simpa only [Real.norm_eq_abs] using hf.norm

lemma Flow.Reg.rmin (hf : τ.Reg f) (hg : τ.Reg g) : τ.Reg fun z => min (f z) (g z) := by
  have h := (((hf.add hg).rsub (hf.rsub hg).rabs).deriv_const_mul (1/2)).1
  have he : (fun z => min (f z) (g z)) = fun z => 1/2 * (f z + g z - |f z - g z|) := by
    ext z
    rcases le_total (f z) (g z) with hz|hz
    · rw [min_eq_left hz, abs_of_nonpos (sub_nonpos.mpr hz)]
      ring
    · rw [min_eq_right hz, abs_of_nonneg (sub_nonneg.mpr hz)]
      ring
  rwa [he]

lemma Flow.Reg.rmax (hf : τ.Reg f) (hg : τ.Reg g) : τ.Reg fun z => max (f z) (g z) := by
  have h := (hf.add hg).rsub (hf.rmin hg)
  have he : (fun z => max (f z) (g z)) = fun z => f z + g z - min (f z) (g z) := by
    ext z
    linarith [min_add_max (f z) (g z)]
  rwa [he]

namespace Tent

/-- The residual amplitude b - a min(b,(2R|u| - b)₊). -/
def H (R a u b : ℝ) : ℝ := b - a * min b (max (2*R*|u|-b) 0)

/-- Clamp b to the region on which it can change. -/
def L (R u b : ℝ) : ℝ := min b (2*R*|u|)

def Y (R a c u b : ℝ) : ℝ :=
  √(c*u^2 + L R u b ^ 2 - H R a u (L R u b) ^ 2)

/-- Sign-preserving first wave of the modified mixture. -/
def F (R a c u b : ℝ) : ℝ := if u < 0 then -Y R a c u b else Y R a c u b

structure Params (R a c : ℝ) : Prop where
  radius : 0 < R
  lo : 0 ≤ a
  hi : a ≤ 1
  weight : 1 ≤ c
  cone : 16*R^2 ≤ c

variable {R a c u b : ℝ}

lemma bounds (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (R u : ℝ) :
    0 ≤ H R a u b ∧ H R a u b ≤ b := by
  have hm : 0 ≤ min b (max (2*R*|u|-b) 0) := le_min hb (le_max_right _ _)
  exact ⟨sub_nonneg.mpr (mul_le_of_le_one_left hm ha1 |>.trans (min_le_left ..)),
    sub_le_self _ (mul_nonneg ha hm)⟩

lemma cap (hR : 0 < R) (hb : 0 ≤ b) (u : ℝ) :
    0 ≤ L R u b ∧ L R u b ≤ 2*R*|u| :=
  ⟨le_min hb (by positivity), min_le_right ..⟩

lemma outer (h : 2*R*|u| ≤ b) (hb : 0 ≤ b) (a : ℝ) : H R a u b = b := by
  simp [H, max_eq_right (sub_nonpos.mpr h), min_eq_right hb]

lemma inner (h : b ≤ R*|u|) (a : ℝ) : H R a u b = (1-a)*b := by
  rw [H, min_eq_left (le_max_of_le_left (by linarith))]
  ring

lemma middle (h : R*|u| ≤ b) (h' : b ≤ 2*R*|u|) (a : ℝ) :
    H R a u b = (1+a)*b + (-2*a*R)*|u| := by
  rw [H, max_eq_left (sub_nonneg.mpr h'), min_eq_right (by linarith)]
  ring

lemma Y_sq (p : Params R a c) (hb : 0 ≤ b) (u : ℝ) :
    Y R a c u b ^ 2 = c*u^2 + L R u b ^ 2 - H R a u (L R u b) ^ 2 := by
  obtain ⟨h0,h1⟩ := bounds p.lo p.hi (cap p.radius hb u).1 R u
  have hc : 0 ≤ c := zero_le_one.trans p.weight
  exact Real.sq_sqrt (sub_nonneg.mpr ((pow_le_pow_left₀ h0 h1 2).trans
    (le_add_of_nonneg_left (by positivity))))

lemma norm_eq (p : Params R a c) (hb : 0 ≤ b) (u : ℝ) :
    F R a c u b ^ 2 + H R a u b ^ 2 = c*u^2 + b^2 := by
  have he : F R a c u b ^ 2 = Y R a c u b ^ 2 := by unfold F; split <;> simp
  rw [he, Y_sq p hb]
  rcases le_total b (2*R*|u|) with h|h
  · rw [L, min_eq_left h]; ring
  · rw [outer h hb, L, min_eq_right h, outer le_rfl (by have := p.radius; positivity)]
    ring

lemma Y_bound (p : Params R a c) (hb : 0 ≤ b) (u : ℝ) :
    Y R a c u b ≤ √(c+(2*R)^2)*|u| := by
  have hc : 0 ≤ c := zero_le_one.trans p.weight
  obtain ⟨hl,hl'⟩ := cap p.radius hb u
  apply le_of_sq_le_sq _ (by positivity)
  rw [Y_sq p hb, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
  have := pow_le_pow_left₀ hl hl' 2
  rw [mul_pow, sq_abs] at this
  nlinarith [sq_nonneg (H R a u (L R u b))]

lemma odd (p : Params R a c) (hb : 0 ≤ b) (u : ℝ) :
    F R a c (-u) b = - F R a c u b := by
  have he : Y R a c (-u) b = Y R a c u b := by simp only [Y, L, H, abs_neg, neg_sq]
  unfold F
  rw [he]
  rcases lt_trichotomy u 0 with h|rfl|h
  · simp [h, not_lt.mpr h.le]
  · have hz := Y_bound p hb 0
    simp only [abs_zero, mul_zero] at hz
    have hz' : Y R a c 0 b = 0 := le_antisymm hz (Real.sqrt_nonneg _)
    simp [hz']
  · simp [h, not_lt.mpr h.le]

def cone : Set ℂ := {z | 0 ≤ z.im ∧ 2*z.im ≤ z.re}
def root (z : ℂ) : ℝ := √(z.re^2-z.im^2)

lemma root_bounds {z : ℂ} (hz : z ∈ cone) :
    root z ^ 2 = z.re^2 - z.im^2 ∧ z.re ≤ 2 * root z := by
  obtain ⟨h1,h2⟩ := hz
  have ht : 4*z.im^2 ≤ z.re^2 := by nlinarith [pow_le_pow_left₀ (by positivity) h2 2]
  have he : root z ^ 2 = z.re^2 - z.im^2 := Real.sq_sqrt (by nlinarith [sq_nonneg z.im])
  refine ⟨he, le_of_sq_le_sq ?_ (by unfold root; positivity)⟩
  nlinarith [sq_nonneg z.re]

lemma root_lip : LipschitzOnWith 4 root cone := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  obtain ⟨ez,bz⟩ := root_bounds hz
  obtain ⟨ew,bw⟩ := root_bounds hw
  obtain ⟨iz,rz⟩ := hz
  obtain ⟨iw,rw'⟩ := hw
  rw [Real.dist_eq, dist_eq_norm]
  norm_num
  have h1 := Complex.abs_re_le_norm (z-w)
  have h2 := Complex.abs_im_le_norm (z-w)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  have pz : 0 ≤ root z := Real.sqrt_nonneg _
  have pw : 0 ≤ root w := Real.sqrt_nonneg _
  by_cases h : 0 < root z + root w
  · apply le_of_mul_le_mul_right _ h
    rw [← abs_of_pos h, ← abs_mul]
    have he : (root z-root w)*(root z+root w) =
        (z.re-w.re)*(z.re+w.re) - (z.im-w.im)*(z.im+w.im) := by
      nlinarith only [ez, ew]
    rw [he, abs_of_pos h]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ z.re+w.re by linarith),
      abs_of_nonneg (show 0 ≤ z.im+w.im by linarith)]
    calc
      _ ≤ ‖z-w‖ * (z.re+w.re) + ‖z-w‖ * (z.im+w.im) := by
        gcongr; linarith
      _ ≤ _ := by
        rw [← mul_add, mul_assoc, mul_comm (4 : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  · rw [show root z - root w = 0 by linarith, abs_zero]; positivity

lemma regH (hf : τ.Reg f) (hg : τ.Reg g) (R a : ℝ) :
    τ.Reg fun z => H R a (f z) (g z) := by
  have hz : τ.Reg (fun _ => (0 : ℝ)) := by
    simpa only [zero_mul] using (hf.deriv_const_mul 0).1
  exact hg.rsub (((hg.rmin ((((hf.rabs.deriv_const_mul (2*R)).1).rsub hg).rmax hz)).deriv_const_mul a).1)

lemma regF (p : Params R a c) (hf : τ.Reg f) (hg : τ.Reg g) (hb : ∀ z, 0 ≤ g z) :
    τ.Reg fun z => F R a c (f z) (g z) := by
  have hc : 0 ≤ c := zero_le_one.trans p.weight
  let l := fun z => L R (f z) (g z)
  let t := fun z => H R a (f z) (l z)
  let w := fun z => ‖Flow.cpl (fun z => √c*f z) l z‖
  have hl : τ.Reg l := hg.rmin (hf.rabs.deriv_const_mul (2*R)).1
  have ht : τ.Reg t := regH hf hl R a
  have hw : τ.Reg w := ((hf.deriv_const_mul √c).1.cpl hl).norm
  have he (z : Z) : w z ^ 2 = c*f z ^ 2 + l z ^ 2 := by
    simp only [w, Flow.cpl, Complex.sq_norm, Complex.normSq_apply, ← sq, mul_pow, Real.sq_sqrt hc]
  have hs (z : Z) : Flow.cpl w t z ∈ cone := by
    obtain ⟨hl0,hl1⟩ := cap p.radius (hb z) (f z)
    obtain ⟨h0,h1⟩ := bounds p.lo p.hi hl0 R (f z)
    refine ⟨h0, show 2*t z ≤ w z from le_of_sq_le_sq ?_ (norm_nonneg _)⟩
    have hh := pow_le_pow_left₀ h0 (h1.trans hl1) 2
    rw [mul_pow, mul_pow, sq_abs] at hh
    rw [he]
    unfold t l
    nlinarith only [hh, mul_le_mul_of_nonneg_right p.cone (sq_nonneg (f z)), sq_nonneg (L R (f z) (g z))]
  let y := fun z => Y R a c (f z) (g z)
  have hy : τ.Reg y := by
    have heq : y = root ∘ Flow.cpl w t := by
      ext z
      simp only [Function.comp_apply, Flow.cpl, root, he, y, Y, l, t]
    rw [heq]
    exact (hw.cpl ht).comp (by unfold root; fun_prop) hs (by simp [cone]) (by simp [root]) root_lip
  have hn : τ.Reg (fun z => -y z) := by simpa using (hy.deriv_const_mul (-1)).1
  let M := √(c+(2*R)^2)
  have heq : (fun z => F R a c (f z) (g z)) =
      fun z => max (-y z) (min (M*f z) (y z)) := by
    ext z
    have h : y z ≤ M*|f z| := Y_bound p (hb z) _
    have h0 : 0 ≤ y z := Real.sqrt_nonneg _
    unfold F
    split
    next hz =>
      rw [abs_of_neg hz] at h
      rw [min_eq_left (by linarith : M*f z ≤ y z), max_eq_left (by linarith)]
    next hz =>
      rw [abs_of_nonneg (le_of_not_gt hz)] at h
      rw [min_eq_right h, max_eq_right (by linarith)]
  rw [heq]
  exact hn.rmax ((hf.deriv_const_mul M).1.rmin hy)

end Tent
end
end GCOT
