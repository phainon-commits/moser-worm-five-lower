import CrownBand
open MoserWorm MeasureTheory Complex
namespace FifthStrict.TriangleBand

theorem width_lower (p : Placement) :
    ENNReal.ofReal (Real.cos (p.angle 0 - Real.pi / 6) / 4) ≤ placementVolume p := by
  let l : ℂ := ⟨-(1/4),-(Real.sqrt 3/12)⟩
  let t : ℂ := ⟨0,Real.sqrt 3/6⟩
  have hl : l ∈ vertices 0 := by simp [vertices,vertsT,l]
  have ht : t ∈ vertices 0 := by simp [vertices,vertsT,t]
  have h := GlobalStrict.Four.placementVerticalQuad p (placeVertex_mem_placementHull p 0 hl) (placeVertex_mem_placementHull p 0 ht)
  have he : ((placeVertex p 0 t).im-(placeVertex p 0 l).im)/2 = Real.cos (p.angle 0-Real.pi/6)/4 := by
    simp [placeVertex,l,t,Complex.add_im,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Real.cos_sub,Real.cos_pi_div_six,Real.sin_pi_div_six]
    <;> ring
  rwa [he] at h

theorem band_lower (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (lo : 234/1000 ≤ p.angle 0) (hi : p.angle 0 ≤ 813/1000) :
    (479/2000:ℝ) ≤ normArea5 p w := by
  let x := p.angle 0 - Real.pi/6
  have lo' : -(2897/10000:ℝ) ≤ x := by dsimp [x]; linarith [Real.pi_lt_d4]
  have hi' : x ≤ 2897/10000 := by dsimp [x]; linarith [Real.pi_gt_d4]
  have h1 : (479/2000:ℝ) ≤ Real.cos x / 4 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hi') (sub_nonneg.mpr lo')
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hs : placementHull p ⊆ normHull5 p w := by rw [← hull_of_labels]; exact native4_subset5 p w
  have h := ((ENNReal.ofReal_le_ofReal h1).trans (width_lower p)).trans (measure_mono hs)
  rw [← normArea_volume] at h
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h
#print axioms band_lower
end FifthStrict.TriangleBand

