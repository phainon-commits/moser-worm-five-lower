import ExteriorTriangle
import Core

open MeasureTheory Set
namespace FifthGeometry

/-- Real budget form of the outer support cap, using actual Lebesgue volume. -/
theorem outer_support_budget (K H : Set MoserWorm.Plane)
    (a b v : MoserWorm.Plane) (h₀ hₒ s U r : ℝ)
    (hu : b - a ≠ 0)
    (ha : MoserWorm.cross (b - a) a = h₀)
    (hb : MoserWorm.cross (b - a) b = h₀)
    (hv : MoserWorm.cross (b - a) v = s)
    (hK : ∀ z ∈ K, MoserWorm.cross (b - a) z ≤ hₒ)
    (hKH : K ⊆ H) (hH : Convex ℝ H)
    (haK : a ∈ K) (hbK : b ∈ K) (hvH : v ∈ H)
    (houtside : hₒ < s) (hU : 0 ≤ U)
    (hbudget : volume H ≤ ENNReal.ofReal U)
    (hr : 0 ≤ r)
    (hsqrt : (2 * (U - (volume K).toReal)) ^ 2 +
      4 * (2 * (U - (volume K).toReal)) * (hₒ - h₀) ≤ r ^ 2) :
    s ≤ hₒ + (2 * (U - (volume K).toReal) + r) / 2 := by
  have hh : h₀ ≤ hₒ := by rw [← ha]; exact hK a haK
  have hden : 0 < s - h₀ := by linarith
  have hKfinite : volume K ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (measure_mono hKH) hbudget)
  have hcap := outer_support_triangle_cap K H a b v h₀ hₒ s hu ha hb hv hK hKH hH haK hbK hvH houtside
  have hfrac : 0 ≤ (s - hₒ)^2 / (2 * (s - h₀)) := by positivity
  rw [← ENNReal.ofReal_toReal hKfinite, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hfrac] at hcap
  have hreal : (volume K).toReal + (s - hₒ)^2 / (2 * (s - h₀)) ≤ U :=
    (ENNReal.ofReal_le_ofReal_iff hU).mp (le_trans hcap hbudget)
  have hquad : (s - hₒ)^2 ≤ 2 * (U - (volume K).toReal) * ((s - hₒ) + (hₒ - h₀)) := by
    have hf := (div_le_iff₀ (show 0 < 2 * (s - h₀) by positivity)).mp
      (show (s - hₒ)^2 / (2 * (s - h₀)) ≤ U - (volume K).toReal by linarith)
    nlinarith
  have hnonneg : 0 ≤ 2 * (U - (volume K).toReal) := by linarith
  have hbound := FifthCertificate.cap_rational_sqrt (2 * (U - (volume K).toReal))
    (hₒ - h₀) (s - hₒ) r hnonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (le_of_lt houtside)) hr hsqrt hquad
  linarith

#print axioms outer_support_budget
end FifthGeometry
