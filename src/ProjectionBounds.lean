import KellerBridge

open Set

noncomputable section
namespace MoserWorm.GlobalStrict.Four

theorem mul_in_endpoint_range (c : ℝ) {x a b : ℝ} (h : x ∈ Icc a b) :
    c*x ∈ Icc (min (c*a) (c*b)) (max (c*a) (c*b)) := by
  by_cases hc : 0 ≤ c
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h.1 hc),
      (mul_le_mul_of_nonneg_left h.2 hc).trans (le_max_right _ _)⟩
  · have hc' : c ≤ 0 := le_of_not_ge hc
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h.2 hc'),
      (mul_le_mul_of_nonpos_left h.1 hc').trans (le_max_left _ _)⟩

/-- The exact rectangular interval calculation used by the certificate projector. -/
def projectedBounds (d : Plane) (xLo xHi yLo yHi : ℝ) : ℝ × ℝ :=
  (min (d.re*xLo) (d.re*xHi) + min (d.im*yLo) (d.im*yHi),
   max (d.re*xLo) (d.re*xHi) + max (d.im*yLo) (d.im*yHi))

theorem mem_projectedBounds (d p : Plane) {xLo xHi yLo yHi : ℝ}
    (hx : p.re ∈ Icc xLo xHi) (hy : p.im ∈ Icc yLo yHi) :
    abscissa d p ∈ Icc (projectedBounds d xLo xHi yLo yHi).1
      (projectedBounds d xLo xHi yLo yHi).2 := by
  have x := mul_in_endpoint_range d.re hx
  have y := mul_in_endpoint_range d.im hy
  change _ ≤ abscissa d p ∧ abscissa d p ≤ _
  rw [abscissa, projected_re]
  exact ⟨add_le_add x.1 y.1,add_le_add x.2 y.2⟩

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.mem_projectedBounds

