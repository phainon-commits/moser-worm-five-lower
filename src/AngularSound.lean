import Core
import Mathlib.Tactic.Ring

namespace FifthAngular

/-- Positive Bernstein coefficients on a dyadic interval imply strict
    positivity of the corresponding quadratic at every real parameter. -/
theorem interval_poly_pos (A B C i z t : ℝ)
    (hz : 0 < z) (hl : i ≤ z*t) (hu : z*t ≤ i+1)
    (hL : 0 < A*z^2 + B*i*z + C*i^2)
    (hM : 0 < 2*(A*z^2 + B*i*z + C*i^2) + B*z + 2*C*i)
    (hR : 0 < A*z^2 + B*(i+1)*z + C*(i+1)^2) :
    0 < A+B*t+C*t^2 := by
  let u := z*t-i
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 1 := by dsimp [u]; linarith
  have h := FifthCertificate.bernstein_quadratic_pos
    (A*z^2+B*i*z+C*i^2)
    ((2*(A*z^2+B*i*z+C*i^2)+B*z+2*C*i)/2)
    (A*z^2+B*(i+1)*z+C*(i+1)^2) u hL (by linarith) hR hu0 hu1
  have heq : (A*z^2+B*i*z+C*i^2)*(1-u)^2 +
      2*((2*(A*z^2+B*i*z+C*i^2)+B*z+2*C*i)/2)*u*(1-u) +
      (A*z^2+B*(i+1)*z+C*(i+1)^2)*u^2 = z^2*(A+B*t+C*t^2) := by
    dsimp [u]
    ring
  rw [heq] at h
  have hz2 : 0 < z^2 := by positivity
  exact pos_of_mul_pos_right h (le_of_lt hz2)

/-- Three raw half-angle vertex support inequalities imply the weighted
    quadratic inequality after eliminating a common translation. -/
theorem raw_support_to_quadratic
    (w₁ w₂ w₃ n₁x n₁y n₂x n₂y n₃x n₃y x₁ y₁ x₂ y₂ x₃ y₃ h₁ h₂ h₃ D t tx ty : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hx : w₁*n₁x+w₂*n₂x+w₃*n₃x=0)
    (hy : w₁*n₁y+w₂*n₂y+w₃*n₃y=0)
    (h₁' : D*((1-t^2)*(n₁x*x₁+n₁y*y₁)+2*t*(-n₁x*y₁+n₁y*x₁)+(1+t^2)*(n₁x*tx+n₁y*ty)) ≤ h₁*(1+t^2))
    (h₂' : D*((1-t^2)*(n₂x*x₂+n₂y*y₂)+2*t*(-n₂x*y₂+n₂y*x₂)+(1+t^2)*(n₂x*tx+n₂y*ty)) ≤ h₂*(1+t^2))
    (h₃' : D*((1-t^2)*(n₃x*x₃+n₃y*y₃)+2*t*(-n₃x*y₃+n₃y*x₃)+(1+t^2)*(n₃x*tx+n₃y*ty)) ≤ h₃*(1+t^2)) :
    let P := D*(w₁*(n₁x*x₁+n₁y*y₁)+w₂*(n₂x*x₂+n₂y*y₂)+w₃*(n₃x*x₃+n₃y*y₃))
    let V := D*(w₁*(-n₁x*y₁+n₁y*x₁)+w₂*(-n₂x*y₂+n₂y*x₂)+w₃*(-n₃x*y₃+n₃y*x₃))
    let H := w₁*h₁+w₂*h₂+w₃*h₃
    (P-H)+2*V*t+(-P-H)*t^2 ≤ 0 := by
  dsimp
  have hsum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁' hw₁)
    (mul_le_mul_of_nonneg_left h₂' hw₂)) (mul_le_mul_of_nonneg_left h₃' hw₃)
  have cancel := FifthCertificate.balanced_translation w₁ w₂ w₃ n₁x n₂x n₃x n₁y n₂y n₃y tx ty hx hy
  have ident : w₁*(D*((1-t^2)*(n₁x*x₁+n₁y*y₁)+2*t*(-n₁x*y₁+n₁y*x₁)+(1+t^2)*(n₁x*tx+n₁y*ty)))+
      w₂*(D*((1-t^2)*(n₂x*x₂+n₂y*y₂)+2*t*(-n₂x*y₂+n₂y*x₂)+(1+t^2)*(n₂x*tx+n₂y*ty)))+
      w₃*(D*((1-t^2)*(n₃x*x₃+n₃y*y₃)+2*t*(-n₃x*y₃+n₃y*x₃)+(1+t^2)*(n₃x*tx+n₃y*ty))) =
      D*((1-t^2)*(w₁*(n₁x*x₁+n₁y*y₁)+w₂*(n₂x*x₂+n₂y*y₂)+w₃*(n₃x*x₃+n₃y*y₃))+
        2*t*(w₁*(-n₁x*y₁+n₁y*x₁)+w₂*(-n₂x*y₂+n₂y*x₂)+w₃*(-n₃x*y₃+n₃y*x₃))+
        (1+t^2)*(w₁*(n₁x*tx+n₁y*ty)+w₂*(n₂x*tx+n₂y*ty)+w₃*(n₃x*tx+n₃y*ty))) := by ring
  rw [ident, cancel] at hsum
  nlinarith

#print axioms raw_support_to_quadratic
#print axioms interval_poly_pos
end FifthAngular

