import TriangleBand
open MoserWorm MeasureTheory Complex
namespace FifthStrict.UDiagonals
noncomputable section
private def d : ℝ := 11 * Real.pi / 48

private theorem vertical (p : Placement) (w : ℂ ≃ᵢ ℂ) (u v : ℂ)
    (hu : u ∈ vertices 1) (hv : v ∈ vertices 1) :
    |((placeVertex p 1 v).im - (placeVertex p 1 u).im) / 2| ≤ normArea5 p w := by
  have pu := placeVertex_mem_placementHull p 1 hu
  have pv := placeVertex_mem_placementHull p 1 hv
  have hs : placementHull p ⊆ normHull5 p w := by rw [← hull_of_labels]; exact native4_subset5 p w
  have f := (GlobalStrict.Four.placementVerticalQuad p pu pv).trans (measure_mono hs)
  have g := (GlobalStrict.Four.placementVerticalQuad p pv pu).trans (measure_mono hs)
  rw [← normArea_volume] at f g
  have a : ((placeVertex p 1 v).im-(placeVertex p 1 u).im)/2 ≤ normArea5 p w := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp f
  have b : ((placeVertex p 1 u).im-(placeVertex p 1 v).im)/2 ≤ normArea5 p w := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp g
  exact abs_le.mpr ⟨by linarith,a⟩

private def v₀ : ℂ := ⟨-(3 + 2*Real.cos (11*Real.pi/24) + Real.cos (11*Real.pi/12))/12,
  -(2*Real.sin (11*Real.pi/24) + Real.sin (11*Real.pi/12))/12⟩
private def v₁ : ℂ := ⟨(1 - 2*Real.cos (11*Real.pi/24) - Real.cos (11*Real.pi/12))/12,
  -(2*Real.sin (11*Real.pi/24) + Real.sin (11*Real.pi/12))/12⟩
private def v₂ : ℂ := ⟨(1 + 2*Real.cos (11*Real.pi/24) - Real.cos (11*Real.pi/12))/12,
  (2*Real.sin (11*Real.pi/24) - Real.sin (11*Real.pi/12))/12⟩
private def v₃ : ℂ := ⟨(1 + 2*Real.cos (11*Real.pi/24) + 3*Real.cos (11*Real.pi/12))/12,
  (2*Real.sin (11*Real.pi/24) + 3*Real.sin (11*Real.pi/12))/12⟩

private theorem hsum (a z : ℝ) :
    Real.sin (a-z) + Real.sin (a+z) = 2*Real.sin a*Real.cos z := by
  rw [Real.sin_sub,Real.sin_add]; ring

private theorem first_chord (p : Placement) (w : ℂ ≃ᵢ ℂ) :
    |Real.sin (p.angle 1+d)*Real.cos d/3| ≤ normArea5 p w := by
  have h := vertical p w v₀ v₂ (by simp [vertices,vertsU,v₀]) (by simp [vertices,vertsU,v₂])
  have eq : ((placeVertex p 1 v₂).im-(placeVertex p 1 v₀).im)/2 =
      (Real.sin (p.angle 1)+Real.sin (p.angle 1+11*Real.pi/24))/6 := by
    simp [placeVertex,v₀,v₂,Complex.add_im,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Real.sin_add] <;> ring
  have s := hsum (p.angle 1+d) d
  rw [show p.angle 1+d-d=p.angle 1 by ring,
    show p.angle 1+d+d=p.angle 1+11*Real.pi/24 by unfold d; ring] at s
  rwa [eq,s,show 2*Real.sin (p.angle 1+d)*Real.cos d/6=Real.sin (p.angle 1+d)*Real.cos d/3 by ring] at h

private theorem second_chord (p : Placement) (w : ℂ ≃ᵢ ℂ) :
    |Real.sin (p.angle 1+3*d)*Real.cos d/3| ≤ normArea5 p w := by
  have h := vertical p w v₁ v₃ (by simp [vertices,vertsU,v₁]) (by simp [vertices,vertsU,v₃])
  have eq : ((placeVertex p 1 v₃).im-(placeVertex p 1 v₁).im)/2 =
      (Real.sin (p.angle 1+11*Real.pi/24)+Real.sin (p.angle 1+11*Real.pi/12))/6 := by
    simp [placeVertex,v₁,v₃,Complex.add_im,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Real.sin_add] <;> ring
  have s := hsum (p.angle 1+3*d) d
  rw [show p.angle 1+3*d-d=p.angle 1+11*Real.pi/24 by unfold d; ring,
      show p.angle 1+3*d+d=p.angle 1+11*Real.pi/12 by unfold d; ring] at s
  rwa [eq,s,show 2*Real.sin (p.angle 1+3*d)*Real.cos d/6=Real.sin (p.angle 1+3*d)*Real.cos d/3 by ring] at h

private theorem chord_factor : 3/4 ≤ Real.cos d := by
  let t := Real.pi/24
  have ht : 13/100 ≤ t := by dsimp [t]; linarith [Real.pi_gt_d4]
  have ht' : t ≤ 14/100 := by dsimp [t]; linarith [Real.pi_lt_d4]
  have h3 : t^3 ≤ (14/100:ℝ)^3 := by gcongr
  have hs : 1/8 ≤ Real.sin t := by linarith [Real.sin_ge_sub_cube (show 0≤t by linarith)]
  have hh : Real.cos (2*d) = Real.sin t := by
    rw [show 2*d=Real.pi/2-t by dsimp [d,t]; ring,Real.cos_pi_div_two_sub]
  rw [Real.cos_two_mul] at hh
  have hc : 0 ≤ Real.cos d := Real.cos_nonneg_of_mem_Icc ⟨by dsimp [d]; linarith [Real.pi_pos],by dsimp [d]; linarith [Real.pi_pos]⟩
  nlinarith

private theorem close_peak (theta center shift : ℝ) (h : |theta-center| ≤ 289/1000)
    (phase : |Real.sin (theta+shift)| = |Real.cos (theta-center)|) :
    (479/2000:ℝ) ≤ |Real.sin (theta+shift)*Real.cos d/3| := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have prod := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)
  have hc : (1-(289/1000:ℝ)^2/2) ≤ Real.cos (theta-center) := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=theta-center)]
  rw [abs_div,abs_mul,phase,abs_of_nonneg (show 0 ≤ Real.cos d by linarith [chord_factor])]
  norm_num
  have bound := mul_le_mul (hc.trans (le_abs_self _)) chord_factor
    (by linarith [chord_factor]) (abs_nonneg (Real.cos (theta-center)))
  linarith

def bands (x : ℝ) : Prop :=
  (562/1000 ≤ x ∧ x ≤ 1139/1000) ∨ (2264/1000 ≤ x ∧ x ≤ 2841/1000) ∨
  (3704/1000 ≤ x ∧ x ≤ 4281/1000) ∨ (5406/1000 ≤ x ∧ x ≤ 5983/1000)

theorem band_lower (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : bands (p.angle 1)) :
    (479/2000:ℝ) ≤ normArea5 p w := by
  let x := p.angle 1
  change bands x at h
  rcases h with h|h|h|h
  · apply le_trans (close_peak x (13*Real.pi/48) d _ _) (first_chord p w)
    · exact abs_le.mpr ⟨by linarith [h.1,Real.pi_lt_d4],by linarith [h.2,Real.pi_gt_d6]⟩
    · rw [show x+d=(x-13*Real.pi/48)+Real.pi/2 by unfold d; ring,Real.sin_add_pi_div_two]
  · apply le_trans (close_peak x (39*Real.pi/48) (3*d) _ _) (second_chord p w)
    · exact abs_le.mpr ⟨by linarith [h.1,Real.pi_lt_d4],by linarith [h.2,Real.pi_gt_d6]⟩
    · rw [show x+3*d=((x-39*Real.pi/48)+Real.pi/2)+Real.pi by unfold d; ring,Real.sin_add_pi,Real.sin_add_pi_div_two,abs_neg]
  · apply le_trans (close_peak x (61*Real.pi/48) d _ _) (first_chord p w)
    · exact abs_le.mpr ⟨by linarith [h.1,Real.pi_lt_d4],by linarith [h.2,Real.pi_gt_d6]⟩
    · rw [show x+d=((x-61*Real.pi/48)+Real.pi/2)+Real.pi by unfold d; ring,Real.sin_add_pi,Real.sin_add_pi_div_two,abs_neg]
  · apply le_trans (close_peak x (87*Real.pi/48) (3*d) _ _) (second_chord p w)
    · exact abs_le.mpr ⟨by linarith [h.1,Real.pi_lt_d4],by linarith [h.2,Real.pi_gt_d6]⟩
    · rw [show x+3*d=((x-87*Real.pi/48)+Real.pi/2)+2*Real.pi by unfold d; ring,Real.sin_add_two_pi,Real.sin_add_pi_div_two]

#print axioms band_lower
end
end FifthStrict.UDiagonals
