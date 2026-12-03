import DomainWidth

open MoserWorm Set MeasureTheory Complex Metric
open scoped ENNReal

noncomputable section
namespace MoserWorm.GlobalStrict.Four

/-- The actual placed triangle gives a diameter bound in any convex containing set. -/
theorem chord_norm_le_budget {K : Set ℂ} (hK : Convex ℝ K) (p : Placement)
    (hsub : placementHull p ⊆ K) {B : ℝ} (hB0 : 0 ≤ B) (hvol : volume K ≤ ENNReal.ofReal B)
    {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) : ‖b-a‖ ≤ 8*B/Real.sqrt 3 := by
  obtain ⟨v,hv,w,hw,hwidth⟩ := DomainWidth.placed_triangle_cross_width p (b-a)
  have hd := DomainArea.chord_cross_bound hK ha hb (hsub hv) (hsub hw)
  have hfin : volume K ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hr := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hd
  have hB := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_ofReal hB0] at hB
  apply (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
  linarith

/-- Height is controlled by the area of the triangle above the anchored unit segment. -/
theorem im_abs_le_budget {K : Set ℂ} (hK : Convex ℝ K) (p : Placement)
    (hsub : placementHull p ⊆ K) {B : ℝ} (hB : 0 ≤ B)
    (hvol : volume K ≤ ENNReal.ofReal B) {z : ℂ} (hz : z ∈ K) :
    |z.im| ≤ 2*B := by
  have he := endpoint_mem_placementHull p
  have h := triangle_area_le_volume hK (hsub he.1) (hsub he.2) hz
  have hc : cross ((1/2 : ℂ) - (-(1/2) : ℂ)) (z - (-(1/2) : ℂ)) = z.im := by
    norm_num [cross]
  rw [hc] at h
  have hr := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).1 (h.trans hvol)
  rw [ENNReal.toReal_ofReal hB] at hr
  linarith

private theorem mem_closedBall_add {p delta : ℂ} {r : ℝ} (h : ‖delta‖ ≤ r) :
    p + delta ∈ closedBall p r := by
  rw [mem_closedBall, dist_eq_norm]
  simpa [add_sub_cancel_left] using h

private theorem norm_guard_re : ‖(1/100 : ℂ)‖ ≤ (1/100 : ℝ) := by
  rw [norm_div]
  norm_num

private theorem norm_guard_im : ‖(1/100 : ℂ)*Complex.I‖ ≤ (1/100 : ℝ) := by
  rw [norm_mul, Complex.norm_I, mul_one]
  exact norm_guard_re

/-- The original root's translation limits are valid up to the five-worm budget 0.241
when the actual centered body disks are in the convex containing hull. -/
theorem placement_domain_guard {K : Set ℂ} (hK : Convex ℝ K) (p : Placement)
    (hsub : placementHull p ⊆ K)
    (hvol : volume K ≤ ENNReal.ofReal (241/1000 : ℝ))
    (disks : ∀ i, closedBall (p.translation i) (1/100 : ℝ) ⊆ K) (i : Fin 3) :
    |(p.translation i).re| < (603894/1000000 : ℝ) ∧
      |(p.translation i).im| < (478/1000 : ℝ) := by
  let c := p.translation i
  have ea := hsub (endpoint_mem_placementHull p).1
  have eb := hsub (endpoint_mem_placementHull p).2
  have hright := (disks i) (mem_closedBall_add (p:=c) norm_guard_re)
  have hleft := (disks i) (mem_closedBall_add (p:=c)
    (delta:=-(1/100 : ℂ)) (by simpa only [norm_neg] using norm_guard_re))
  have hup := (disks i) (mem_closedBall_add (p:=c) norm_guard_im)
  have hdown := (disks i) (mem_closedBall_add (p:=c)
    (delta:=-((1/100 : ℂ)*Complex.I)) (by simpa only [norm_neg] using norm_guard_im))
  have hR := chord_norm_le_budget hK p hsub (by norm_num) hvol ea hright
  have hL := chord_norm_le_budget hK p hsub (by norm_num) hvol eb hleft
  have hU := im_abs_le_budget hK p hsub (by norm_num) hvol hup
  have hD := im_abs_le_budget hK p hsub (by norm_num) hvol hdown
  have hdom : ‖c + 1/100 - (-(1/2):ℂ)‖ ≤ 8*(241/1000)/Real.sqrt 3 := hR
  have hrom : ‖c + -(1/100) - (1/2:ℂ)‖ ≤ 8*(241/1000)/Real.sqrt 3 := hL
  have hr := (le_abs_self (c + 1/100 - (-(1/2):ℂ)).re).trans
    ((Complex.abs_re_le_norm _).trans hdom)
  have hl := (neg_le_abs (c + -(1/100) - (1/2:ℂ)).re).trans
    ((Complex.abs_re_le_norm _).trans hrom)
  have hu := (le_abs_self (c + (1/100:ℂ)*Complex.I).im).trans hU
  have hd := (neg_le_abs (c + -((1/100:ℂ)*Complex.I)).im).trans hD
  norm_num [Complex.add_re, Complex.add_im, Complex.mul_im] at hr hl hu hd
  have hs : (433/250 : ℝ) ≤ Real.sqrt 3 := by
    have hs0 := Real.sqrt_nonneg (3:ℝ)
    have hs2 := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
    by_contra! nh
    nlinarith [sq_nonneg (Real.sqrt 3 - (433/250:ℝ))]
  have hcap : 8*(241/1000 : ℝ)/Real.sqrt 3 ≤ 8*(241/1000)/(433/250) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  constructor
  · change |c.re| < _
    apply abs_lt.mpr
    constructor <;> linarith [show (8*(241/1000)/(433/250) : ℝ) < 603894/1000000+1/2+1/100 by norm_num]
  · change |c.im| < _
    apply abs_lt.mpr
    constructor <;> linarith

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.placement_domain_guard
