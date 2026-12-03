import CrownBand
open MoserWorm Complex MeasureTheory
namespace FifthStrict.CrownExtension
noncomputable section

private theorem sloped (p : Placement) (w : ℂ ≃ᵢ ℂ) :
    (49/128:ℝ)*Real.sin (p.angle 2)-crownY*Real.cos (p.angle 2) ≤ normArea5 p w := by
  let u : ℂ := ⟨-(49/128),crownY⟩
  let v : ℂ := ⟨49/128,-crownY⟩
  have hu : u ∈ vertices 2 := by simp [vertices,vertsC,u]
  have hv : v ∈ vertices 2 := by simp [vertices,vertsC,v]
  have h := GlobalStrict.Four.placementVerticalQuad p (placeVertex_mem_placementHull p 2 hu) (placeVertex_mem_placementHull p 2 hv)
  have eq : ((placeVertex p 2 v).im-(placeVertex p 2 u).im)/2 =
      (49/128:ℝ)*Real.sin (p.angle 2)-crownY*Real.cos (p.angle 2) := by
    simp [placeVertex,u,v,Complex.add_im,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]; ring
  rw [eq] at h
  have sub : placementHull p ⊆ normHull5 p w := by rw [← hull_of_labels]; exact native4_subset5 p w
  have five := h.trans (measure_mono sub)
  rw [← normArea_volume] at five
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp five

private theorem small_box (t l h : ℝ) (hl : 0 ≤ l) (ht : l ≤ t) (th : t ≤ h) (bound : h ≤ Real.pi/2) :
    l-l^3/6 ≤ Real.sin t ∧ 1-h^2/2 ≤ Real.cos t := by
  constructor
  · exact (Real.sin_ge_sub_cube hl).trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (th.trans bound) ht)
  · have sq : t^2 ≤ h^2 := by gcongr <;> linarith
    linarith [Real.one_sub_sq_div_two_le_cos (x:=t)]

private theorem cover (p : Placement) (w : ℂ ≃ᵢ ℂ) {l h : ℝ}
    (hl : 0 ≤ l) (lo : l ≤ Real.pi-p.angle 2) (hi : Real.pi-p.angle 2 ≤ h)
    (bound : h ≤ Real.pi/2) (positive : 0 ≤ 1-h^2/2)
    (calcBound : (479/2000:ℝ) ≤ 49/128*(l-l^3/6)+(913/10000)*(1-h^2/2)) :
    (479/2000:ℝ) ≤ normArea5 p w := by
  have z := small_box (Real.pi-p.angle 2) l h hl lo hi bound
  have cy : (913/10000:ℝ) ≤ crownY := by
    have pos : 0 ≤ crownY := by unfold crownY; positivity
    nlinarith [crownY_sq]
  have prod := mul_le_mul cy z.2 positive (by linarith : 0 ≤ crownY)
  simp only [Real.sin_pi_sub,Real.cos_pi_sub] at z prod
  exact le_trans (by linarith [z.1] : (479/2000:ℝ) ≤ 49/128*Real.sin (p.angle 2)-crownY*Real.cos (p.angle 2)) (sloped p w)

theorem band_lower (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (lo : 2560/1000 ≤ p.angle 2) (hi : p.angle 2 ≤ 2719/1000) : (479/2000:ℝ) ≤ normArea5 p w := by
  by_cases a : p.angle 2 ≤ 2650/1000
  · apply cover p w (l:=4915/10000) (h:=5816/10000) <;> norm_num <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
  by_cases b : p.angle 2 ≤ 2700/1000
  · apply cover p w (l:=4415/10000) (h:=4916/10000) <;> norm_num <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
  by_cases c : p.angle 2 ≤ 2715/1000
  · apply cover p w (l:=4265/10000) (h:=4416/10000) <;> norm_num <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
  · apply cover p w (l:=4225/10000) (h:=4266/10000) <;> norm_num <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
#print axioms band_lower
end
end FifthStrict.CrownExtension
