import GCOT.Tent
import GCOT.Truncation
import GCOT.NormDerivative

/-!
# Kinetic savings of the triangular variation

At finite weight c the remainder in the energy inequality is at most
(36 R² / c) times the cut-off Fisher integral at 2R.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GCOT.Tent
noncomputable section
variable {R a c u b f h du db df dh α δ : ℝ}

/-- Cancel the radial derivative before estimating the remaining square. -/
lemma angular (hu : u ≠ 0) (hf : 0 < f^2)
    (he : f^2+h^2 = c*u^2+b^2) (hd : f*df+h*dh = c*u*du+b*db)
    (hs : u*dh-h*du = α*(u*db-b*du)) (herr : (b-α*h)^2 ≤ δ*f^2) :
    df^2 + dh^2 ≤ c*du^2 + db^2 + (α^2-1+δ)*((u*db-b*du)^2/u^2) := by
  have hr : f*(u*df-f*du) = (b-α*h)*(u*db-b*du) := by
    linear_combination u*hd - du*he - h*hs
  have hm : (u*df-f*du)^2 ≤ δ*(u*db-b*du)^2 := by
    apply le_of_mul_le_mul_left _ hf
    rw [← mul_pow, hr, mul_pow, ← mul_assoc, mul_comm (f^2) δ]
    exact mul_le_mul_of_nonneg_right herr (sq_nonneg _)
  have hkey : (df^2 + dh^2 - (c*du^2 + db^2))*u^2 =
      (u*df-f*du)^2 + (u*dh-h*du)^2 - (u*db-b*du)^2 := by
    linear_combination 2*u*du*hd - du^2*he
  rw [← sub_le_iff_le_add', ← mul_div_assoc, le_div_iff₀ (sq_pos_of_ne_zero hu),
    hkey, hs, mul_pow]
  linear_combination hm

lemma error_bound (p : Params R a c) (hb : 0 ≤ b) (hb' : b ≤ 2*R*|u|)
    (hα : 0 ≤ α) (hα' : α ≤ 2) (hd : 0 < δ) (hc : 36*R^2 ≤ δ*c) :
    (b-α*H R a u b)^2 ≤ δ * F R a c u b ^ 2 := by
  obtain ⟨hh,hh'⟩ := bounds p.lo p.hi hb R u
  have ha : α*H R a u b ≤ 2*b := mul_le_mul hα' hh' hh (by norm_num)
  have hx : |b-α*H R a u b| ≤ 6*R*|u| := by
    rw [abs_le]
    constructor <;> linarith [mul_nonneg hα hh]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs, mul_pow, mul_pow, sq_abs] at hsq
  have hlow : c*u^2 ≤ F R a c u b ^ 2 := by
    linarith [norm_eq p hb u, pow_le_pow_left₀ hh hh' 2]
  norm_num at hsq
  refine hsq.trans ((mul_le_mul_of_nonneg_right hc (sq_nonneg u)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hlow hd.le

section
variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {τ : Flow Z ν} {v w : Z → ℝ}

lemma slope (hv : τ.Reg v) (hw : τ.Reg w) (hh : τ.Reg (fun z => H R a (v z) (w z)))
    (α β : ℝ) :
    ∀ᵐ z ∂ν, H R a (v z) (w z) = α*w z + β*|v z| →
      v z * τ.deriv (fun z => H R a (v z) (w z)) z - H R a (v z) (w z) * τ.deriv v z =
        α*(v z*τ.deriv w z - w z*τ.deriv v z) := by
  obtain ⟨h1,d1⟩ := hw.deriv_const_mul α
  obtain ⟨h2,d2⟩ := hv.rabs.deriv_const_mul β
  obtain ⟨hn,dn⟩ := hv.deriv_const_mul (-1)
  filter_upwards [hh.local_eq (h1.add h2), h1.deriv_add h2, d1, d2,
    hv.rabs.local_eq hv, hv.rabs.local_eq hn, dn] with z hl hd ha hb hp hm hd' he
  rw [hl he, hd, ha, hb, he]
  rcases le_total 0 (v z) with hz|hz
  · rw [hp (abs_of_nonneg hz), abs_of_nonneg hz]; ring
  · rw [hm (by simp [abs_of_nonpos hz]), hd', abs_of_nonpos hz]; ring

set_option maxHeartbeats 800000 in
lemma pointwise (p : Params R a c) (hv : τ.Reg v) (hw : τ.Reg w) (hb : ∀ z, 0 ≤ w z)
    (hd : 0 < δ) (hc : 36*R^2 ≤ δ*c) :
    ∀ᵐ z ∂ν,
      (τ.deriv (fun z => F R a c (v z) (w z)) z)^2 +
      (τ.deriv (fun z => H R a (v z) (w z)) z)^2 +
      4*a * cutDensity R (v z) (w z) (τ.deriv v z) (τ.deriv w z) ≤
      c*(τ.deriv v z)^2 + (τ.deriv w z)^2 + (2*a+a^2+δ) *
        cutDensity (2*R) (v z) (w z) (τ.deriv v z) (τ.deriv w z) := by
  let f := fun z => F R a c (v z) (w z)
  let h := fun z => H R a (v z) (w z)
  have hf : τ.Reg f := regF p hv hw hb
  have hh : τ.Reg h := regH hv hw R a
  have he (z : Z) : f z ^ 2 + h z ^ 2 = c*v z ^ 2 + w z ^ 2 := norm_eq p (hb z) _
  filter_upwards [Flow.deriv_balance hv hw hf hh he, hf.deriv_eq_zero, hh.local_eq hw,
    slope hv hw hh (1-a) 0, slope hv hw hh (1+a) (-2*a*R)] with z hz h0 ho hi hm
  have hw0 := hb z
  have hc0 := zero_le_one.trans p.weight
  have hlow : c*v z ^ 2 ≤ f z ^ 2 := by
    have hh' : 0 ≤ h z ∧ h z ≤ w z := bounds p.lo p.hi hw0 R _
    linarith [he z, pow_le_pow_left₀ hh'.1 hh'.2 2]
  have hpos (hu : v z ≠ 0) : 0 < f z ^ 2 :=
    lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le p.weight) (sq_pos_of_ne_zero hu)) hlow
  change τ.deriv f z ^ 2 + τ.deriv h z ^ 2 + _ ≤ _
  simp only [cutDensity, abs_of_nonneg hw0]
  have hsmall : R*|v z| ≤ 2*R*|v z| := by linarith [mul_nonneg p.radius.le (abs_nonneg (v z))]
  by_cases h2 : w z < 2*R*|v z|
  · have hu : v z ≠ 0 := by intro hu; rw [hu,abs_zero,mul_zero] at h2; exact hw0.not_gt h2
    rw [ite_eq_left h2]
    split
    next h1 =>
      have ht := angular hu (hpos hu) (he z) hz (hi (by rw [inner h1.le, zero_mul, add_zero]))
        (error_bound p hw0 h2.le (by linarith [p.hi]) (by linarith [p.lo]) hd hc)
      linear_combination ht
    next h1 =>
      have ht := angular hu (hpos hu) (he z) hz (hm (middle (le_of_not_gt h1) h2.le a))
        (error_bound p hw0 h2.le (by linarith [p.lo]) (by linarith [p.hi]) hd hc)
      linear_combination ht
  · have heh : h z = w z := outer (le_of_not_gt h2) hw0 a
    have hdh := ho heh
    rw [ite_eq_right h2, ite_eq_right (not_lt.mpr (hsmall.trans (le_of_not_gt h2))),
      mul_zero, mul_zero, add_zero, add_zero]
    by_cases hu : v z = 0
    · have hfz : f z = 0 := by
        have := he z
        rw [hu, heh] at this
        nlinarith
      rw [h0 hfz, hdh, zero_pow (by decide : 2 ≠ 0), zero_add]
      exact le_add_of_nonneg_left (by positivity)
    · have ht := angular (δ := 0) (α := 1) hu (hpos hu) (he z) hz
        (by rw [heh, hdh, one_mul]) (by simp [heh])
      simpa using ht


lemma energy (p : Params R a c) (hv : τ.Reg v) (hw : τ.Reg w) (hb : ∀ z, 0 ≤ w z)
    (hd : 0 < δ) (hc : 36*R^2 ≤ δ*c) :
    τ.energy (fun z => F R a c (v z) (w z)) + τ.energy (fun z => H R a (v z) (w z)) +
      ENNReal.ofReal (4*a) * τ.cutInfo R w v ≤
    ENNReal.ofReal c * τ.energy v + τ.energy w + ENNReal.ofReal (2*a+a^2+δ) * τ.cutInfo (2*R) w v := by
  have hf := regF p hv hw hb
  have hh := regH hv hw R a
  have hm (g : Z → ℝ) := (Flow.measurable_deriv (τ := τ) g).eNorm.pow_const 2
  unfold Flow.cutInfo
  rw [← hf.lintegral_deriv, ← hh.lintegral_deriv, ← hv.lintegral_deriv, ← hw.lintegral_deriv,
    ← lintegral_add_left (hm _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left ((hm _).fun_add (hm _)), ← lintegral_add_left ((hm _).const_mul _),
    ← lintegral_add_left (((hm _).const_mul _).fun_add (hm _))]
  refine lintegral_mono_ae ?_
  filter_upwards [pointwise p hv hw hb hd hc] with z hz
  have ha := p.lo
  have hc0 := zero_le_one.trans p.weight
  have h1 := cutDensity_nn R (v z) (w z) (τ.deriv v z) (τ.deriv w z)
  have h2 := cutDensity_nn (2*R) (v z) (w z) (τ.deriv v z) (τ.deriv w z)
  have h := ENNReal.ofReal_le_ofReal hz
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hc0, ENNReal.ofReal_mul (by positivity : 0 ≤ 2*a+a^2+δ)] at h
  simpa only [Flow.enorm_real_sq] using h

end

variable {d q n : ℕ} {s : Stat} {v w : (Fin n → Pt d q) → ℝ}

lemma kinetic (p : Params R a c) (hv : RealWave s v) (hw : RealWave .boson w)
    (hvr : ConfReg v) (hwr : ConfReg w) (hb : ∀ z, 0 ≤ w z)
    (hf : RealWave s (fun z => F R a c (v z) (w z)))
    (hh : RealWave .boson (fun z => H R a (v z) (w z)))
    (hd : 0 < δ) (hc : 36*R^2 ≤ δ*c) :
    hf.comp.kinetic + hh.comp.kinetic + ENNReal.ofReal (4*a) * truncFisher R w v ≤
      ENNReal.ofReal c * hv.comp.kinetic + hw.comp.kinetic +
        ENNReal.ofReal (2*a+a^2+δ) * truncFisher (2*R) w v := by
  rw [hf.kinetic, hh.kinetic, hv.kinetic, hw.kinetic]
  simp only [truncFisher, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    energy p (hvr i j) (hwr i j) hb hd hc

end
end GCOT.Tent
