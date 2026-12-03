import DomainArea
import UpperRadicals
import RationalTrig

open MoserWorm Set MeasureTheory Complex
open scoped ENNReal
noncomputable section
namespace MoserWorm.GlobalStrict.Four

/-- Anchored segment and any two actual positioned vertices give a height-difference bound.
Only their imaginary coordinates enter the shoelace formula. -/
theorem placementVerticalQuad (p : Placement) {u t : ℂ}
    (hu : u ∈ placementHull p) (ht : t ∈ placementHull p) :
    ENNReal.ofReal ((t.im-u.im)/2) ≤ placementVolume p := by
  have e := endpoint_mem_placementHull p
  have hp := DomainArea.quadrilateral_shoelace_le_volume (placementHull_convex p)
    e.1 hu e.2 ht
  have he : cross ((1/2:ℂ) - (-(1/2):ℂ)) (t-u) = t.im-u.im := by
    norm_num [cross,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.sub_im]
  rw [shoelace_quad,he] at hp
  exact hp

/-- If the initial height and first angular derivative obey these bounds, a rotation
by at most a tenth radian cannot raise the height. This only uses addition formulas. -/
theorem height_le_initial {x y a b : ℝ} (h0 : 0 ≤ b-a) (h1 : b-a ≤ 1/10)
    (hf : -(26/100 : ℝ) ≤ x*Real.sin a+y*Real.cos a)
    (hg : x*Real.cos a-y*Real.sin a ≤ -(8/100 : ℝ)) :
    x*Real.sin b+y*Real.cos b ≤ x*Real.sin a+y*Real.cos a := by
  let d := (b-a)/2
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hd1 : d ≤ (1/20:ℝ) := by dsimp [d]; linarith
  have hd : |d-0| ≤ (1/20:ℝ) := by simpa [abs_of_nonneg hd0] using hd1
  have hb := RationalTrig.trig_near d 0 (hd.trans (by norm_num))
  have hcb : (9/10:ℝ) ≤ Real.cos d := by
    have hh := (abs_le.mp hb.1).1
    simp only [Real.cos_zero] at hh
    linarith
  have hs0 : 0 ≤ Real.sin d :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [Real.two_le_pi])
  have hs1 : Real.sin d ≤ (1/10:ℝ) := by
    have hh := (abs_le.mp hb.2).2
    simp only [Real.sin_zero,sub_zero,abs_of_nonneg hd0] at hh
    linarith
  let f := x*Real.sin a+y*Real.cos a
  let g := x*Real.cos a-y*Real.sin a
  have hfs : -f*Real.sin d ≤ (26/100:ℝ)*(1/10) := by
    have hh : -f ≤ (26/100:ℝ) := by dsimp [f]; linarith
    exact (mul_le_mul_of_nonneg_right hh hs0).trans
      (mul_le_mul_of_nonneg_left hs1 (by norm_num))
  have hgc : g*Real.cos d ≤ -(8/100:ℝ)*(9/10) := by
    have hh : g ≤ -(8/100:ℝ) := hg
    exact (mul_le_mul_of_nonneg_right hh (by linarith)).trans
      (mul_le_mul_of_nonpos_left hcb (by norm_num))
  have hsign : -f*Real.sin d+g*Real.cos d ≤ 0 := by linarith
  have he : x*Real.sin b+y*Real.cos b-f =
      2*Real.sin d*(-f*Real.sin d+g*Real.cos d) := by
    have he : b=a+(d+d) := by dsimp [d]; ring
    rw [he,Real.sin_add a,Real.cos_add a,Real.sin_add d d,Real.cos_add d d]
    dsimp [f,g]
    linear_combination (x*Real.sin a+y*Real.cos a)*Real.sin_sq_add_cos_sq d
  have hp := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*Real.sin d) hsign
  rw [← he] at hp
  dsimp [f] at hp
  linarith

namespace Whole15047
open RationalTrig

def den : ℝ := 72057594037927936

/-- Original and unsplit, present with this geometry in both source ledgers. -/
def nativeBox : Fin 9 → ℤ × ℤ :=
  ![(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),
    (0,7074237752028440),(-21757574346970227,-16318180760227671),
    (-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),
    (-11977396707737753,-8610882487532389),(-8159090380113836,-5439393586742557),
    (0,4305441243766194)]

def coordinates (p : Placement) : Fin 9 → ℝ :=
  ![p.angle 0,p.angle 1,p.angle 2,(p.translation 0).re,(p.translation 0).im,
    (p.translation 1).re,(p.translation 1).im,(p.translation 2).re,(p.translation 2).im]

def InNativeBox (p : Placement) : Prop :=
  ∀ i : Fin 9, ((nativeBox i).1 : ℝ)/den ≤ coordinates p i ∧
      coordinates p i ≤ ((nativeBox i).2 : ℝ)/den

private def tv : ℂ := ⟨0,Real.sqrt 3/6⟩
private def uv : ℂ := ⟨-(3+2*Real.cos (11*Real.pi/24)+Real.cos (11*Real.pi/12))/12,
      -(2*Real.sin (11*Real.pi/24)+Real.sin (11*Real.pi/12))/12⟩
private theorem t_in : tv ∈ vertices 0 := by simp [tv,vertices,vertsT]
private theorem u_in : uv ∈ vertices 1 := by simp [uv,vertices,vertsU]

private theorem im_place (p : Placement) (i : Fin 3) (v : ℂ) :
    (placeVertex p i v).im = v.re*Real.sin (p.angle i)+
      v.im*Real.cos (p.angle i)+(p.translation i).im := by
  simp [placeVertex,Complex.add_im,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

def tHi : ℚ := 58951981266903670/72057594037927936
def uLo : ℚ := 35371188760142201/72057594037927936

private theorem t_cos : (6835/10000 : ℝ) ≤ Real.cos (tHi:ℝ) := by
  have hh := (trig_error tHi (by norm_num [tHi]) (by norm_num [tHi])).1
  have q : (6835/10000 : ℚ) ≤ sr tHi-er tHi := by decide +kernel
  have qr : ((6835/10000:ℚ):ℝ) ≤ ((sr tHi-er tHi:ℚ):ℝ) := by exact_mod_cast q
  push_cast at qr
  linarith [(abs_le.mp hh).1]

private theorem u_trig :
    (4713/10000 : ℝ) ≤ Real.sin (uLo:ℝ) ∧ Real.sin (uLo:ℝ) ≤ 4715/10000 ∧
    (8819/10000 : ℝ) ≤ Real.cos (uLo:ℝ) ∧ Real.cos (uLo:ℝ) ≤ 8820/10000 := by
  have hh := trig_error uLo (by norm_num [uLo]) (by norm_num [uLo])
  have a : (4713/10000 : ℚ) ≤ si uLo-er uLo := by decide +kernel
  have b : si uLo+er uLo ≤ (4715/10000 : ℚ) := by decide +kernel
  have c : (8819/10000 : ℚ) ≤ sr uLo-er uLo := by decide +kernel
  have d : sr uLo+er uLo ≤ (8820/10000 : ℚ) := by decide +kernel
  have ar : ((4713/10000:ℚ):ℝ) ≤ ((si uLo-er uLo:ℚ):ℝ) := by exact_mod_cast a
  have br : ((si uLo+er uLo:ℚ):ℝ) ≤ ((4715/10000:ℚ):ℝ) := by exact_mod_cast b
  have cr : ((8819/10000:ℚ):ℝ) ≤ ((sr uLo-er uLo:ℚ):ℝ) := by exact_mod_cast c
  have dr : ((sr uLo+er uLo:ℚ):ℝ) ≤ ((8820/10000:ℚ):ℝ) := by exact_mod_cast d
  push_cast at ar br cr dr
  exact ⟨by linarith [(abs_le.mp hh.2).1],by linarith [(abs_le.mp hh.2).2],
    by linarith [(abs_le.mp hh.1).1],by linarith [(abs_le.mp hh.1).2]⟩

private theorem uv_bounds :
    -(1913/10000 : ℝ) ≤ uv.re ∧ uv.re ≤ -(1912/10000) ∧
    -(1869/10000 : ℝ) ≤ uv.im ∧ uv.im ≤ -(1868/10000) := by
  obtain ⟨cl,ch⟩ := FifthStrict.Upper.ca_bound
  obtain ⟨dl,dh⟩ := FifthStrict.Upper.cos2_bound
  obtain ⟨sl,sh⟩ := FifthStrict.Upper.sa_bound
  obtain ⟨tl,th⟩ := FifthStrict.Upper.sin2_bound
  norm_num [FifthStrict.Upper.caL,FifthStrict.Upper.caH,FifthStrict.Upper.cpL,
    FifthStrict.Upper.cpH,FifthStrict.Upper.saL,FifthStrict.Upper.saH,
    FifthStrict.Upper.spL,FifthStrict.Upper.spH] at cl ch dl dh sl sh tl th
  dsimp [uv]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem t_height (p : Placement) (h : InNativeBox p) :
    (1076/10000 : ℝ) ≤ (placeVertex p 0 tv).im := by
  have ha := h 0
  change (56593902016227524:ℝ)/den ≤ p.angle 0 ∧ p.angle 0 ≤ (58951981266903670:ℝ)/den at ha
  have h0 : 0 ≤ p.angle 0 := by norm_num [den] at ha; linarith
  have hi : p.angle 0 ≤ (tHi:ℝ) := by norm_num [den,tHi] at ha ⊢; exact ha.2
  have hπ : (tHi:ℝ) ≤ Real.pi := by norm_num [tHi]; linarith [Real.two_le_pi]
  have hc := t_cos.trans (Real.cos_le_cos_of_nonneg_of_le_pi h0 hπ hi)
  have hr : (1732/1000:ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hp : (6835/10000:ℝ)*(1732/1000/6) ≤ Real.cos (p.angle 0)*(Real.sqrt 3/6) :=
    mul_le_mul hc (by linarith) (by norm_num) (by linarith)
  have ht := (h 4).1
  change ((-6458161865649292:ℤ):ℝ)/den ≤ (p.translation 0).im at ht
  norm_num [den] at ht
  rw [im_place]
  dsimp [tv]
  linarith

private theorem u_height (p : Placement) (h : InNativeBox p) :
    (placeVertex p 1 uv).im ≤ -(3743/10000 : ℝ) := by
  obtain ⟨xl,xh,yl,yh⟩ := uv_bounds
  obtain ⟨sl,sh,cl,ch⟩ := u_trig
  let a := (uLo:ℝ)
  have fLo : -(26/100:ℝ) ≤ uv.re*Real.sin a+uv.im*Real.cos a := by
    change (4713/10000:ℝ) ≤ Real.sin a at sl
    change Real.sin a ≤ (4715/10000:ℝ) at sh
    change (8819/10000:ℝ) ≤ Real.cos a at cl
    change Real.cos a ≤ (8820/10000:ℝ) at ch
    have h1 : -(1913/10000:ℝ)*(4715/10000) ≤ uv.re*Real.sin a :=
      (mul_le_mul_of_nonpos_left sh (by norm_num)).trans
        (mul_le_mul_of_nonneg_right xl (by linarith))
    have h2 : -(1869/10000:ℝ)*(8820/10000) ≤ uv.im*Real.cos a :=
      (mul_le_mul_of_nonpos_left ch (by norm_num)).trans
        (mul_le_mul_of_nonneg_right yl (by linarith))
    linarith
  have fHi : uv.re*Real.sin a+uv.im*Real.cos a ≤ -(2548/10000:ℝ) := by
    change (4713/10000:ℝ) ≤ Real.sin a at sl
    change (8819/10000:ℝ) ≤ Real.cos a at cl
    have h1 : uv.re*Real.sin a ≤ -(1912/10000:ℝ)*(4713/10000) :=
      (mul_le_mul_of_nonneg_right xh (by linarith)).trans
        (mul_le_mul_of_nonpos_left sl (by norm_num))
    have h2 : uv.im*Real.cos a ≤ -(1868/10000:ℝ)*(8819/10000) :=
      (mul_le_mul_of_nonneg_right yh (by linarith)).trans
        (mul_le_mul_of_nonpos_left cl (by norm_num))
    linarith
  have gg : uv.re*Real.cos a-uv.im*Real.sin a ≤ -(8/100:ℝ) := by
    change (8819/10000:ℝ) ≤ Real.cos a at cl
    change (4713/10000:ℝ) ≤ Real.sin a at sl
    change Real.sin a ≤ (4715/10000:ℝ) at sh
    have h1 : uv.re*Real.cos a ≤ -(1912/10000:ℝ)*(8819/10000) :=
      (mul_le_mul_of_nonneg_right xh (by linarith)).trans
        (mul_le_mul_of_nonpos_left cl (by norm_num))
    have h2 : -(1869/10000:ℝ)*(4715/10000) ≤ uv.im*Real.sin a :=
      (mul_le_mul_of_nonpos_left sh (by norm_num)).trans
        (mul_le_mul_of_nonneg_right yl (by linarith))
    linarith
  have ha := h 1
  change (35371188760142201:ℝ)/den ≤ p.angle 1 ∧
    p.angle 1 ≤ (42445426512170641:ℝ)/den at ha
  have ha0 : 0 ≤ p.angle 1-a := by norm_num [a,uLo,den] at ha ⊢; linarith
  have ha1 : p.angle 1-a ≤ (1/10:ℝ) := by norm_num [a,uLo,den] at ha ⊢; linarith
  have hf := height_le_initial ha0 ha1 fLo gg
  have ht := (h 6).2
  change (p.translation 1).im ≤ ((-8610882487532389:ℤ):ℝ)/den at ht
  norm_num [den] at ht
  rw [im_place]
  linarith

/-- Strict four-worm exclusion of the entire original rank 15047. -/
theorem strict (p : Placement) (h : InNativeBox p) :
    ENNReal.ofReal FifthStrict.U4 < placementVolume p := by
  have e := placementVerticalQuad p
    (placeVertex_mem_placementHull p 1 u_in) (placeVertex_mem_placementHull p 0 t_in)
  have hb : (24/100:ℝ) ≤ ((placeVertex p 0 tv).im-(placeVertex p 1 uv).im)/2 := by
    linarith [t_height p h,u_height p h]
  have ht : FifthStrict.U4 < (24/100:ℝ) := by norm_num [FifthStrict.U4,FifthStrict.U4Q]
  exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<24/100)).2 ht).trans_le
    ((ENNReal.ofReal_le_ofReal hb).trans e)

end Whole15047
end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.Whole15047.strict


