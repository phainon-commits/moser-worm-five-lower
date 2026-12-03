import TightFan
open Set Complex MoserWorm
namespace FifthStrict.Tight

private theorem affine_box {A B C xl xh yl yh x y : ℝ}
    (h : ∀ i j : Bool, 0 ≤ A*(if i then xh else xl) + B*(if j then yh else yl) + C)
    (xl' : xl ≤ x) (xh' : x ≤ xh) (yl' : yl ≤ y) (yh' : y ≤ yh) :
    0 ≤ A*x+B*y+C := by
  by_cases ha : 0 ≤ A
  · by_cases hb : 0 ≤ B
    · exact (h false false).trans (by simpa using add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left xl' ha) (mul_le_mul_of_nonneg_left yl' hb)) C)
    · exact (h false true).trans (by
        simpa using add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left xl' ha)
          (mul_le_mul_of_nonpos_left yh' (le_of_not_ge hb))) C)
  · by_cases hb : 0 ≤ B
    · exact (h true false).trans (by
        simpa using add_le_add_right (add_le_add (mul_le_mul_of_nonpos_left xh' (le_of_not_ge ha))
          (mul_le_mul_of_nonneg_left yl' hb)) C)
    · exact (h true true).trans (by
        simpa using add_le_add_right (add_le_add (mul_le_mul_of_nonpos_left xh' (le_of_not_ge ha))
          (mul_le_mul_of_nonpos_left yh' (le_of_not_ge hb))) C)

private theorem cross_mix (u x y : ℂ) (a b : ℝ) :
    cross u (a • x + b • y) = a * cross u x + b * cross u y := by
  simp only [cross_apply, Complex.smul_re, Complex.smul_im, Complex.add_re,
    Complex.add_im, smul_eq_mul]
  ring

theorem region_convex : Convex ℝ region := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x0,x9,xs⟩ := hx
  obtain ⟨y0,y9,ys⟩ := hy
  refine ⟨?_,?_,?_⟩
  · rw [cross_mix]
    exact add_nonneg (mul_nonneg ha x0) (mul_nonneg hb y0)
  · rw [cross_swap, cross_mix, cross_swap (ray 9) x, cross_swap (ray 9) y]
    linarith [mul_nonneg ha x9, mul_nonneg hb y9]
  intro i
  rw [cross_swap _ (ray i.succ), cross_mix, cross_mix,
    cross_swap (ray i.succ) x, cross_swap (ray i.succ) y]
  have hh := add_le_add (mul_le_mul_of_nonneg_left (xs i) ha)
    (mul_le_mul_of_nonneg_left (ys i) hb)
  nlinarith [show (a+b)*cross (ray i.castSucc) (ray i.succ) =
    cross (ray i.castSucc) (ray i.succ) by rw [hab, one_mul]]

private theorem check_form {k : Fin 13} {x : ℂ}
    (xl : ((lo k).1 : ℝ) ≤ x.re) (xh : x.re ≤ ((hi k).1 : ℝ))
    (yl : ((lo k).2 : ℝ) ≤ x.im) (yh : x.im ≤ ((hi k).2 : ℝ))
    (A B C : ℝ) (h : ∀ a b, 0 ≤ A*(liftQ (corner k a b)).re +
      B*(liftQ (corner k a b)).im + C) : 0 ≤ A*x.re+B*x.im+C := by
  apply affine_box _ xl xh yl yh
  intro a b
  have v := h a b
  cases a <;> cases b <;> simpa [corner, liftQ] using v

theorem region_of_box (k : Fin 13) (x : ℂ)
    (xl : ((lo k).1 : ℝ) ≤ x.re) (xh : x.re ≤ ((hi k).1 : ℝ))
    (yl : ((lo k).2 : ℝ) ≤ x.im) (yh : x.im ≤ ((hi k).2 : ℝ)) : x ∈ region := by
  have verify := check_form xl xh yl yh
  refine ⟨?_,?_,?_⟩
  · have h := verify (-(ray 0).im) (ray 0).re 0 (by
      intro a b
      have r := (corners_mem k a b).1
      simp only [cross_apply] at r
      linarith)
    simp only [cross_apply]
    linarith
  · have h := verify (ray 9).im (-(ray 9).re) 0 (by
      intro a b
      have r := (corners_mem k a b).2.1
      simp only [cross_apply] at r
      linarith)
    simp only [cross_apply]
    linarith
  intro i
  have h := verify ((ray i.castSucc).im-(ray i.succ).im)
      ((ray i.succ).re-(ray i.castSucc).re) (cross (ray i.castSucc) (ray i.succ)) (by
    intro a b
    have r := (corners_mem k a b).2.2 i
    simp only [cross_apply] at r ⊢
    linarith)
  simp only [cross_apply] at h ⊢
  linarith

#print axioms region_of_box
end FifthStrict.Tight
