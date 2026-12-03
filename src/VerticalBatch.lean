import Whole15047

open MoserWorm Set MeasureTheory Complex
open scoped ENNReal
noncomputable section
namespace MoserWorm.GlobalStrict.Four.VerticalBatch

open RationalTrig
abbrev Box := Fin 9 → ℤ × ℤ
def N : ℚ := 72057594037927936
def lo (b : Box) (i : Fin 9) : ℚ := ((b i).1 : ℚ)/N
def hi (b : Box) (i : Fin 9) : ℚ := ((b i).2 : ℚ)/N

def InBox (b : Box) (p : Placement) : Prop :=
  ∀ i, (lo b i : ℝ) ≤ Whole15047.coordinates p i ∧ Whole15047.coordinates p i ≤ (hi b i : ℝ)

def tc (b : Box) := sr (hi b 0)-er (hi b 0)
def sl (b : Box) := si (lo b 1)-er (lo b 1)
def sh (b : Box) := si (lo b 1)+er (lo b 1)
def cl (b : Box) := sr (lo b 1)-er (lo b 1)
def ch (b : Box) := sr (lo b 1)+er (lo b 1)
def botLo (b : Box) : ℚ := -(1913/10000)*sh b-(1869/10000)*ch b
def botHi (b : Box) : ℚ := -(1912/10000)*sl b-(1868/10000)*cl b
def derivHi (b : Box) : ℚ := -(1912/10000)*cl b+(1869/10000)*sh b
def areaBound (b : Box) : ℚ := ((1732/1000/6)*tc b+lo b 4-(botHi b+hi b 6))/2

/-- Integer/rational data check common to each full original input box. -/
def Checks (b : Box) : Prop :=
  0 ≤ lo b 0 ∧ 0 ≤ hi b 0 ∧ hi b 0 ≤ 1 ∧
  0 ≤ lo b 1 ∧ lo b 1 ≤ 1 ∧ hi b 1-lo b 1 ≤ 1/10 ∧
  0 ≤ tc b ∧ 0 ≤ sl b ∧ 0 ≤ cl b ∧
  -(26/100) ≤ botLo b ∧ derivHi b ≤ -(8/100) ∧ FifthStrict.U4Q < areaBound b

instance (b : Box) : Decidable (Checks b) := by unfold Checks; infer_instance

private theorem cast_le {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
private theorem cast_lt {a b : ℚ} (h : a < b) : (a : ℝ) < (b : ℝ) := by exact_mod_cast h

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



theorem sound {b : Box} (valid : Checks b) (p : Placement) (mem : InBox b p) :
    ENNReal.ofReal FifthStrict.U4 < placementVolume p := by
  obtain ⟨ha0,ha1,ha2,hb0,hb1,hdelta,htc,hsl,hcl,hf,hg,harea⟩ := valid
  let a := (lo b 1:ℝ)
  let t := (hi b 0:ℝ)
  have ha1' : 0 ≤ t := by simpa [t] using cast_le ha1
  have ha2' : t ≤ 1 := by simpa [t] using cast_le ha2
  have hb0' : 0 ≤ a := by simpa [a] using cast_le hb0
  have hb1' : a ≤ 1 := by simpa [a] using cast_le hb1
  have ht := (trig_error (hi b 0) ha1' (by linarith)).1
  have hu := trig_error (lo b 1) hb0' (by linarith)
  have hsL : (sl b:ℝ) ≤ Real.sin a := by
    dsimp [a,sl]
    push_cast
    linarith [(abs_le.mp hu.2).1]
  have hsH : Real.sin a ≤ (sh b:ℝ) := by
    dsimp [a,sh]
    push_cast
    linarith [(abs_le.mp hu.2).2]
  have hcL : (cl b:ℝ) ≤ Real.cos a := by
    dsimp [a,cl]
    push_cast
    linarith [(abs_le.mp hu.1).1]
  have hcH : Real.cos a ≤ (ch b:ℝ) := by
    dsimp [a,ch]
    push_cast
    linarith [(abs_le.mp hu.1).2]
  have hs0 : 0 ≤ Real.sin a := (by simpa using cast_le hsl : 0 ≤ (sl b:ℝ)).trans hsL
  have hc0 : 0 ≤ Real.cos a := (by simpa using cast_le hcl : 0 ≤ (cl b:ℝ)).trans hcL
  have htL : (tc b:ℝ) ≤ Real.cos t := by
    dsimp [t,tc]
    push_cast
    linarith [(abs_le.mp ht).1]
  have hpTlo : 0 ≤ p.angle 0 := (by simpa using cast_le ha0 : 0 ≤ (lo b 0:ℝ)).trans (mem 0).1
  have hpT : p.angle 0 ≤ t := (mem 0).2
  have hc := htL.trans (Real.cos_le_cos_of_nonneg_of_le_pi hpTlo
    (by linarith [Real.two_le_pi]) hpT)
  have tc0 : 0 ≤ (tc b:ℝ) := by simpa using cast_le htc
  have hsqrt : (1732/1000:ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have top : (1732/1000/6:ℝ)*(tc b:ℝ)+(lo b 4:ℝ) ≤ (placeVertex p 0 tv).im := by
    have hm : (tc b:ℝ)*(1732/1000/6) ≤ Real.cos (p.angle 0)*(Real.sqrt 3/6) :=
      mul_le_mul hc (by linarith) (by norm_num) (tc0.trans hc)
    have hy : (lo b 4:ℝ) ≤ (p.translation 0).im := (mem 4).1
    rw [im_place]
    dsimp [tv]
    linarith
  obtain ⟨xl,xh,yl,yh⟩ := uv_bounds
  have fL : (botLo b:ℝ) ≤ uv.re*Real.sin a+uv.im*Real.cos a := by
    have h1 : -(1913/10000:ℝ)*(sh b:ℝ) ≤ uv.re*Real.sin a :=
      (mul_le_mul_of_nonpos_left hsH (by norm_num)).trans (mul_le_mul_of_nonneg_right xl hs0)
    have h2 : -(1869/10000:ℝ)*(ch b:ℝ) ≤ uv.im*Real.cos a :=
      (mul_le_mul_of_nonpos_left hcH (by norm_num)).trans (mul_le_mul_of_nonneg_right yl hc0)
    dsimp [botLo]
    push_cast
    linarith
  have fH : uv.re*Real.sin a+uv.im*Real.cos a ≤ (botHi b:ℝ) := by
    have h1 : uv.re*Real.sin a ≤ -(1912/10000:ℝ)*(sl b:ℝ) :=
      (mul_le_mul_of_nonneg_right xh hs0).trans (mul_le_mul_of_nonpos_left hsL (by norm_num))
    have h2 : uv.im*Real.cos a ≤ -(1868/10000:ℝ)*(cl b:ℝ) :=
      (mul_le_mul_of_nonneg_right yh hc0).trans (mul_le_mul_of_nonpos_left hcL (by norm_num))
    dsimp [botHi]
    push_cast
    linarith
  have gH : uv.re*Real.cos a-uv.im*Real.sin a ≤ (derivHi b:ℝ) := by
    have h1 : uv.re*Real.cos a ≤ -(1912/10000:ℝ)*(cl b:ℝ) :=
      (mul_le_mul_of_nonneg_right xh hc0).trans (mul_le_mul_of_nonpos_left hcL (by norm_num))
    have h2 : -(1869/10000:ℝ)*(sh b:ℝ) ≤ uv.im*Real.sin a :=
      (mul_le_mul_of_nonpos_left hsH (by norm_num)).trans (mul_le_mul_of_nonneg_right yl hs0)
    dsimp [derivHi]
    push_cast
    linarith
  have hδ0 : 0 ≤ p.angle 1-a := sub_nonneg.mpr (mem 1).1
  have hδ1 : p.angle 1-a ≤ 1/10 := by
    have h := cast_le hdelta
    push_cast at h
    have hu : p.angle 1 ≤ (hi b 1:ℝ) := (mem 1).2
    dsimp [a]
    linarith
  have hf' : -(26/100:ℝ) ≤ (botLo b:ℝ) := by have h := cast_le hf; push_cast at h; exact h
  have hg' : (derivHi b:ℝ) ≤ -(8/100:ℝ) := by have h := cast_le hg; push_cast at h; exact h
  have hbelow := (height_le_initial hδ0 hδ1 (hf'.trans fL) (gH.trans hg')).trans fH
  have bottom : (placeVertex p 1 uv).im ≤ (botHi b:ℝ)+(hi b 6:ℝ) := by
    have hy : (p.translation 1).im ≤ (hi b 6:ℝ) := (mem 6).2
    rw [im_place]
    linarith
  have raw : (areaBound b:ℝ) ≤ ((placeVertex p 0 tv).im-(placeVertex p 1 uv).im)/2 := by
    dsimp [areaBound]
    push_cast
    linarith
  have gt : FifthStrict.U4 < (areaBound b:ℝ) := cast_lt harea
  have nonneg : 0 ≤ FifthStrict.U4 := by norm_num [FifthStrict.U4,FifthStrict.U4Q]
  have e := placementVerticalQuad p (placeVertex_mem_placementHull p 1 u_in)
    (placeVertex_mem_placementHull p 0 t_in)
  exact ((ENNReal.ofReal_lt_ofReal_iff (nonneg.trans_lt gt)).2 gt).trans_le
    ((ENNReal.ofReal_le_ofReal raw).trans e)

def boxes : Fin 3 → Box := ![![(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-11977396707737753,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)],
  ![(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-20690987207508043,-16318180760227671),(-10960374384334558,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3135510544086695)],
  ![(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-21757574346970227,-19037877553598949),(-10566931273976187,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]]

theorem checkBatch : ∀ i : Fin 3, Checks (boxes i) := by decide +kernel
theorem batch_strict (i : Fin 3) (p : Placement) (hb : InBox (boxes i) p) :
    ENNReal.ofReal FifthStrict.U4 < placementVolume p := sound (checkBatch i) p hb

end MoserWorm.GlobalStrict.Four.VerticalBatch
#print axioms MoserWorm.GlobalStrict.Four.VerticalBatch.batch_strict
