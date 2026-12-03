import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Algebraic components for fifth-worm support certificates. The geometric
    hypotheses (in particular the outer triangle cap) are not proved here. -/
namespace FifthCertificate

/-- The exact area of the similar portion of a triangle beyond the outer
    support line, expressed in the same unnormalized normal coordinates. -/
theorem similar_triangle_area (d c : ℝ) (hden : 0 < d + c) :
    ((d + c) / 2) * (d / (d + c)) ^ 2 = d ^ 2 / (2 * (d + c)) := by
  have hn : d + c ≠ 0 := ne_of_gt hden
  field_simp

/-- A positive triangle-cap area lower bound and an area budget imply the
    quadratic constraint used by the exterior support cap. -/
theorem cap_quadratic (a5 a4 budget d c : ℝ)
    (hgap : a4 + d ^ 2 / (2 * (d + c)) ≤ a5)
    (hbudget : a5 ≤ budget) (hden : 0 < d + c) :
    d ^ 2 ≤ (2 * (budget - a4)) * (d + c) := by
  have h := (div_le_iff₀ (by positivity : 0 < 2 * (d + c))).mp
    (show d ^ 2 / (2 * (d + c)) ≤ budget - a4 by linarith)
  nlinarith

/-- Exact upper-support consequence of a verified quadratic cap. -/
theorem cap_root_bound (B c d : ℝ) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (_hd : 0 ≤ d) (hquad : d ^ 2 ≤ B * (d + c)) :
    d ≤ (B + Real.sqrt (B ^ 2 + 4 * B * c)) / 2 := by
  have hdisc : 0 ≤ B ^ 2 + 4 * B * c := by positivity
  have hs : 0 ≤ Real.sqrt (B ^ 2 + 4 * B * c) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (B ^ 2 + 4 * B * c)) ^ 2 = B ^ 2 + 4 * B * c := Real.sq_sqrt hdisc
  nlinarith

/-- A rational outward square-root witness gives the computational cap
    used by an integer certificate, without trusting a square-root evaluator. -/
theorem cap_rational_sqrt (B c d r : ℝ)
    (_hB : 0 ≤ B) (_hc : 0 ≤ c) (_hd : 0 ≤ d) (hr : 0 ≤ r)
    (hdisc : B ^ 2 + 4 * B * c ≤ r ^ 2)
    (hquad : d ^ 2 ≤ B * (d + c)) : d ≤ (B + r) / 2 := by
  nlinarith

#print axioms cap_rational_sqrt

/-- Nonnegative Bernstein coefficients give nonnegativity throughout a
    half-angle parameter interval after affine normalization. -/
theorem bernstein_quadratic_nonneg (a b c t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ a * (1 - t) ^ 2 + 2 * b * t * (1 - t) + c * t ^ 2 := by
  positivity

/-- Strict endpoint coefficients yield strict positivity in the interior. -/
theorem bernstein_quadratic_pos (a b c t : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < a * (1 - t) ^ 2 + 2 * b * t * (1 - t) + c * t ^ 2 := by
  have hmid : 0 ≤ 2 * b * t * (1 - t) := by positivity
  by_cases h : t = 1
  · subst t; nlinarith
  · have hlt : t < 1 := lt_of_le_of_ne ht1 h
    have hp : 0 < a * (1 - t) ^ 2 := by positivity
    have hc' : 0 ≤ c * t ^ 2 := by positivity
    linarith

/-- Positive half-angle numerator remains positive after division by the
    strictly positive rotation denominator. -/
theorem half_angle_bernstein_pos (a b c t : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (a * (1 - t) ^ 2 + 2 * b * t * (1 - t) + c * t ^ 2) / (1 + t ^ 2) := by
  exact div_pos (bernstein_quadratic_pos a b c t ha hb hc ht0 ht1) (by positivity)

#print axioms similar_triangle_area
#print axioms half_angle_bernstein_pos

/-- Three balanced supporting normals eliminate a common translation. -/
theorem balanced_translation (w₁ w₂ w₃ nx₁ nx₂ nx₃ ny₁ ny₂ ny₃ tx ty : ℝ)
    (hx : w₁ * nx₁ + w₂ * nx₂ + w₃ * nx₃ = 0)
    (hy : w₁ * ny₁ + w₂ * ny₂ + w₃ * ny₃ = 0) :
    w₁ * (nx₁ * tx + ny₁ * ty) + w₂ * (nx₂ * tx + ny₂ * ty) +
      w₃ * (nx₃ * tx + ny₃ * ty) = 0 := by
  nlinarith [mul_eq_zero_of_left hx tx, mul_eq_zero_of_left hy ty]

/-- Weighted support inequalities remain valid after eliminating a shared translation. -/
theorem balanced_support_three
    (w₁ w₂ w₃ nx₁ nx₂ nx₃ ny₁ ny₂ ny₃ tx ty p₁ p₂ p₃ h₁ h₂ h₃ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hx : w₁ * nx₁ + w₂ * nx₂ + w₃ * nx₃ = 0)
    (hy : w₁ * ny₁ + w₂ * ny₂ + w₃ * ny₃ = 0)
    (h₁' : p₁ + nx₁ * tx + ny₁ * ty ≤ h₁)
    (h₂' : p₂ + nx₂ * tx + ny₂ * ty ≤ h₂)
    (h₃' : p₃ + nx₃ * tx + ny₃ * ty ≤ h₃) :
    w₁ * p₁ + w₂ * p₂ + w₃ * p₃ ≤ w₁ * h₁ + w₂ * h₂ + w₃ * h₃ := by
  have e := balanced_translation w₁ w₂ w₃ nx₁ nx₂ nx₃ ny₁ ny₂ ny₃ tx ty hx hy
  have t₁ := mul_nonneg hw₁ (sub_nonneg.mpr h₁')
  have t₂ := mul_nonneg hw₂ (sub_nonneg.mpr h₂')
  have t₃ := mul_nonneg hw₃ (sub_nonneg.mpr h₃')
  nlinarith

/-- Any finite balanced normal family removes a common translation. -/
theorem balanced_support_finite {ι : Type*} (s : Finset ι)
    (w nx ny p h : ι → ℝ) (tx ty : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∑ i ∈ s, w i * nx i = 0)
    (hy : ∑ i ∈ s, w i * ny i = 0)
    (hs : ∀ i ∈ s, p i + nx i * tx + ny i * ty ≤ h i) :
    ∑ i ∈ s, w i * p i ≤ ∑ i ∈ s, w i * h i := by
  have bound : (∑ i ∈ s, w i * (p i + nx i * tx + ny i * ty)) ≤
      ∑ i ∈ s, w i * h i := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (hs i hi) (hw i hi)
  have identity : (∑ i ∈ s, w i * (p i + nx i * tx + ny i * ty)) =
      (∑ i ∈ s, w i * p i) + (∑ i ∈ s, w i * nx i) * tx +
        (∑ i ∈ s, w i * ny i) * ty := by
    simp only [mul_add, mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]
  rw [identity, hx, hy] at bound
  simpa using bound

#print axioms balanced_support_finite

/-- A strictly positive Bernstein certificate rules out any nonpositive value. -/
theorem bernstein_quadratic_excludes (a b c t : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcontra : a * (1 - t) ^ 2 + 2 * b * t * (1 - t) + c * t ^ 2 ≤ 0) : False := by
  have h := bernstein_quadratic_pos a b c t ha hb hc ht0 ht1
  linarith

#print axioms balanced_support_three
#print axioms bernstein_quadratic_excludes
#print axioms cap_quadratic
#print axioms cap_root_bound
#print axioms bernstein_quadratic_nonneg
#print axioms bernstein_quadratic_pos
#print axioms balanced_translation
end FifthCertificate

