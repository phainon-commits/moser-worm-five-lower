import CapGeometry
import Budget
open Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.CapGeometry

theorem curved_cap {K H : Set ℂ} {a b v : ℂ} {h0 ho U L r : ℝ}
    (dir : b-a ≠ 0) (ba : cross (b-a) a = h0) (bb : cross (b-a) b = h0)
    (support : ∀ x ∈ K, cross (b-a) x ≤ ho)
    (sub : K ⊆ H) (conv : Convex ℝ H) (ha : a ∈ K) (hb : b ∈ K) (hv : v ∈ H)
    (nonnegU : 0 ≤ U) (lower : L ≤ (volume K).toReal) (upper : volume H ≤ ENNReal.ofReal U)
    (radius : 0 ≤ r) (square : (2*(U-L))^2+4*(2*(U-L))*(ho-h0) ≤ r^2) :
    cross (b-a) v ≤ ho + (2*(U-L)+r)/2 := by
  have fin := (measure_mono sub).trans upper
  have leU := ENNReal.toReal_mono ENNReal.ofReal_ne_top fin
  rw [ENNReal.toReal_ofReal nonnegU] at leU
  have nh : 0 ≤ ho-h0 := by linarith [support a ha]
  have hl : 0 ≤ 2*(U-(volume K).toReal) := by linarith
  have hh : 2*(U-(volume K).toReal) ≤ 2*(U-L) := by linarith
  have hs : (2*(U-(volume K).toReal))^2+4*(2*(U-(volume K).toReal))*(ho-h0) ≤ r^2 :=
    le_trans (by gcongr) square
  by_cases h : cross (b-a) v ≤ ho
  · linarith
  have e := FifthGeometry.outer_support_budget K H a b v h0 ho (cross (b-a) v) U r dir ba bb rfl
    support sub conv ha hb hv (lt_of_not_ge h) nonnegU upper radius hs
  linarith

theorem rect_support (rects : Fin 13 → Inner.Rect) (v : Fin 13 → ℂ)
    (enclose : ∀ i, Inner.insideRect (rects i) (v i)) (n : ℂ) (h : ℝ)
    (corners : ∀ (i : Fin 13) (a b : Bool), cross n (Inner.plane (Inner.cornerQ (rects i) a b)) ≤ h) :
    ∀ z ∈ convexHull ℝ (range v), cross n z ≤ h := by
  apply convexHull_min _ (convex_halfSpace_le (cross_isLinearMap_right n) h)
  rintro _ ⟨i,rfl⟩
  obtain ⟨xl,xh⟩ := (enclose i).1
  obtain ⟨yl,yh⟩ := (enclose i).2
  let a := decide (0 ≤ -n.im)
  let b := decide (0 ≤ n.re)
  have c := corners i a b
  by_cases na : 0 ≤ -n.im <;> by_cases nb : 0 ≤ n.re <;>
    simp [Inner.cornerQ, Inner.plane, a, b, na, nb, cross] at c ⊢
  · nlinarith [mul_le_mul_of_nonneg_left xh na,mul_le_mul_of_nonneg_left yh nb]
  · nlinarith [mul_le_mul_of_nonneg_left xh na,mul_le_mul_of_nonpos_left yl (le_of_not_ge nb)]
  · nlinarith [mul_le_mul_of_nonpos_left xl (le_of_not_ge na),mul_le_mul_of_nonneg_left yh nb]
  · nlinarith [mul_le_mul_of_nonpos_left xl (le_of_not_ge na),mul_le_mul_of_nonpos_left yl (le_of_not_ge nb)]
#print axioms curved_cap
#print axioms rect_support
end FifthStrict.CapGeometry
