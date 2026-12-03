import Whole15047
import ActualHulls
import Coverage.Historical.Pipeline
import Mathlib.Analysis.Real.Pi.Bounds

open MoserWorm Complex MeasureTheory WormCoverage
namespace FifthStrict.CrownBand

private theorem sine_floor {x : ℝ} (lo : 29/50 ≤ x) (hi : x ≤ 64/25) :
    29/50 - (29/50 : ℝ)^3/6 ≤ Real.sin x := by
  have hp := Real.pi_gt_d2
  have hc := Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 29/50)
  by_cases side : x ≤ Real.pi/2
  · exact hc.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) side lo)
  · rw [← Real.sin_pi_sub x]
    exact hc.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))

theorem width_lower (p : Placement) : ENNReal.ofReal (7/16 * Real.sin (p.angle 2)) ≤ placementVolume p := by
  let l : ℂ := ⟨-(7/16),0⟩
  let r : ℂ := ⟨7/16,0⟩
  have hl : l ∈ vertices 2 := by simp [vertices,vertsC,l,Matrix.cons_val_two]
  have hr : r ∈ vertices 2 := by simp [vertices,vertsC,r,Matrix.cons_val_two]
  have h := GlobalStrict.Four.placementVerticalQuad p (placeVertex_mem_placementHull p 2 hl) (placeVertex_mem_placementHull p 2 hr)
  have he : ((placeVertex p 2 r).im-(placeVertex p 2 l).im)/2 = 7/16*Real.sin (p.angle 2) := by
    simp [placeVertex,l,r,Complex.add_im,Complex.mul_im,Complex.exp_ofReal_mul_I_im]
    <;> ring
  rwa [he] at h

theorem band_lower (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (lo : 29/50 ≤ p.angle 2) (hi : p.angle 2 ≤ 64/25) : (479/2000 : ℝ) ≤ normArea5 p w := by
  have h1 : (479/2000:ℝ) ≤ 7/16 * Real.sin (p.angle 2) := by linarith [sine_floor lo hi]
  have hs : placementHull p ⊆ normHull5 p w := by rw [← hull_of_labels]; exact native4_subset5 p w
  have h := ((ENNReal.ofReal_le_ofReal h1).trans (width_lower p)).trans (measure_mono hs)
  rw [← normArea_volume] at h
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h

theorem above_budget (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (lo : 29/50 ≤ p.angle 2) (hi : p.angle 2 ≤ 64/25) : U4 < normArea5 p w :=
  lt_of_lt_of_le (by norm_num [U4,U4Q]) (band_lower p w lo hi)
#print axioms band_lower
#print axioms above_budget
end FifthStrict.CrownBand

