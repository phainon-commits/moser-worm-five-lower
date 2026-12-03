import LastRectInterval
import PlacementLabels
import LastRectBinding

open MoserWorm Complex Set FifthStrict.Inner FifthStrict.LastKernels
noncomputable section
namespace MoserWorm.GlobalStrict.Four.LastRectWide
open HighTrig MoserWorm.GlobalStrict.Four.LastRect

structure Angle where
  m : ℚ
  r : ℚ
  c : I
  s : I
  cr : I
  sr : I

def TrigCheck (q : ℚ) (c s : I) : Prop :=
  0 ≤ q ∧ q ≤ 5 ∧ c.lo ≤ HighTrig.sr q-er q ∧ HighTrig.sr q+er q ≤ c.hi ∧
    s.lo ≤ si q-er q ∧ si q+er q ≤ s.hi
instance (q : ℚ) (c s : I) : Decidable (TrigCheck q c s) := by unfold TrigCheck; infer_instance

theorem trig_sound {q c s} (h : TrigCheck q c s) : Ok c (Real.cos q) ∧ Ok s (Real.sin q) := by
  obtain ⟨hq,hq4,hc0,hc1,hs0,hs1⟩ := h
  have h0 : 0 ≤ (q:ℝ) := by simpa using cast_le hq
  have h4 : (q:ℝ) ≤ 5 := by simpa using cast_le hq4
  have he := trig_error q h0 (by linarith)
  have a := cast_le hc0
  have b := cast_le hc1
  have c' := cast_le hs0
  have d := cast_le hs1
  push_cast at a b c' d
  exact ⟨⟨by linarith [(abs_le.mp he.1).1],by linarith [(abs_le.mp he.1).2]⟩,
      ⟨by linarith [(abs_le.mp he.2).1],by linarith [(abs_le.mp he.2).2]⟩⟩

def remC (a : Angle) : I := ⟨a.cr.lo,1⟩
def remS (a : Angle) : I := ⟨-a.sr.hi,a.sr.hi⟩

theorem rem_sound (a : Angle) (hr : 0 ≤ (a.r:ℝ)) (h1 : (a.r:ℝ) ≤ 1)
    (htr : TrigCheck a.r a.cr a.sr) {x : ℝ} (hx : |x| ≤ (a.r:ℝ)) :
    Ok (remC a) (Real.cos x) ∧ Ok (remS a) (Real.sin x) := by
  obtain ⟨hc,hs⟩ := trig_sound htr
  have π2 : (a.r:ℝ) ≤ Real.pi/2 := by linarith [Real.two_le_pi]
  have lin := abs_le.mp hx
  have monoC := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x)
    (by linarith [Real.two_le_pi] : (a.r:ℝ) ≤ Real.pi) hx
  rw [Real.cos_abs] at monoC
  have up := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ x by linarith [lin.1]) π2 lin.2
  have down := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ -(a.r:ℝ) by linarith) (show x ≤ Real.pi/2 by linarith [lin.2]) lin.1
  rw [Real.sin_neg] at down
  constructor
  · exact ⟨hc.1.trans monoC,by simpa [remC] using Real.cos_le_one x⟩
  · constructor
    · change ((-a.sr.hi:ℚ):ℝ) ≤ Real.sin x
      push_cast
      exact (neg_le_neg hs.2).trans down
    · exact up.trans hs.2

abbrev Raw := Fin 9 → ℤ × ℤ
def scale : ℚ := 72057594037927936
def raw (b : Raw) (i : Fin 9) : I := ⟨((b i).1:ℚ)/scale,((b i).2:ℚ)/scale⟩
def coords (p : Placement) : Fin 9 → ℝ :=
  ![p.angle 0,p.angle 1,p.angle 2,(p.translation 0).re,(p.translation 0).im,
    (p.translation 1).re,(p.translation 1).im,(p.translation 2).re,(p.translation 2).im]
def InRaw (b : Raw) (p : Placement) : Prop := ∀ i, Ok (raw b i) (coords p i)

def body (j : Fin 11) : Fin 3 := ![0,0,0,1,1,1,1,2,2,2,2] j
def index (j : Fin 11) : Fin 13 := ⟨j.val+2,by omega⟩
def angIdx (i : Fin 3) : Fin 9 := ⟨i.val,by omega⟩
def xIdx (i : Fin 3) : Fin 9 := ⟨3+2*i.val,by omega⟩
def yIdx (i : Fin 3) : Fin 9 := ⟨4+2*i.val,by omega⟩

def v0 : ℂ := -(1/2)
def v1 : ℂ := 1/2
def uc : ℝ := Real.cos (11*Real.pi/24)
def us : ℝ := Real.sin (11*Real.pi/24)
def ud : ℝ := Real.cos (11*Real.pi/12)
def ue : ℝ := Real.sin (11*Real.pi/12)

def template (i : Fin 11) : ℂ := ![
    ⟨-(1/4),-(Real.sqrt 3/12)⟩,⟨1/4,-(Real.sqrt 3/12)⟩,⟨0,Real.sqrt 3/6⟩,
    ⟨-(3+2*uc+ud)/12,-(2*us+ue)/12⟩,⟨(1-2*uc-ud)/12,-(2*us+ue)/12⟩,
    ⟨(1+2*uc-ud)/12,(2*us-ue)/12⟩,⟨(1+2*uc+3*ud)/12,(2*us+3*ue)/12⟩,
    ⟨-(7/16),0⟩,⟨49/128,-crownY⟩,⟨7/16,0⟩,⟨-(49/128),crownY⟩] i

theorem vertex_actual (p : Placement) (j : Fin 11) :
    labeledVertex p (index j) = placeVertex p (body j) (template j) := by
  fin_cases j <;> rfl

def baseRects := MoserWorm.GlobalStrict.Four.LastRect.baseRects
theorem base_sound (j : Fin 11) : boxOk (baseRects j) (template j) := MoserWorm.GlobalStrict.Four.LastRect.base_sound j

def AngleCheck (b : Raw) (a : Angle) (i : Fin 3) : Prop :=
  0 ≤ a.r ∧ a.r ≤ 1 ∧ a.m-a.r ≤ (raw b (angIdx i)).lo ∧
  (raw b (angIdx i)).hi ≤ a.m+a.r ∧ TrigCheck a.m a.c a.s ∧ TrigCheck a.r a.cr a.sr
instance (b : Raw) (a : Angle) (i : Fin 3) : Decidable (AngleCheck b a i) := by
  unfold AngleCheck
  infer_instance

def output (b : Raw) (angles : Fin 3 → Angle) (j : Fin 11) : I×I :=
  let i := body j
  let a := angles i
  let v := Turn (remC a) (remS a) (Turn a.c a.s (baseRects j))
  (add v.1 (raw b (xIdx i)),add v.2 (raw b (yIdx i)))

private theorem coordAngle (p : Placement) (i : Fin 3) :
    coords p (angIdx i) = p.angle i := by fin_cases i <;> rfl
private theorem coordRe (p : Placement) (i : Fin 3) :
    coords p (xIdx i) = (p.translation i).re := by fin_cases i <;> rfl
private theorem coordIm (p : Placement) (i : Fin 3) :
    coords p (yIdx i) = (p.translation i).im := by fin_cases i <;> rfl

theorem output_sound {b : Raw} {angles : Fin 3 → Angle} (p : Placement)
    (hp : InRaw b p) (hc : ∀ i, AngleCheck b (angles i) i) (j : Fin 11) :
    boxOk (output b angles j) (labeledVertex p (index j)) := by
  let i := body j
  let a := angles i
  obtain ⟨h0,h1,hlo,hhi,hm,hr⟩ := hc i
  have ha : Ok (raw b (angIdx i)) (p.angle i) := by
    simpa only [coordAngle] using hp (angIdx i)
  have hx : Ok (raw b (xIdx i)) (p.translation i).re := by
    simpa only [coordRe] using hp (xIdx i)
  have hy : Ok (raw b (yIdx i)) (p.translation i).im := by
    simpa only [coordIm] using hp (yIdx i)
  have hl := cast_le hlo
  have hh := cast_le hhi
  push_cast at hl hh
  have hδ : |p.angle i-(a.m:ℝ)| ≤ (a.r:ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [ha.1,ha.2]
  obtain ⟨hmC,hmS⟩ := trig_sound hm
  obtain ⟨hrC,hrS⟩ := rem_sound a (by simpa using cast_le h0) (by simpa using cast_le h1) hr hδ
  have hA := turn_ok hmC hmS (base_sound j)
  have hB := turn_ok hrC hrS hA
  have ih : Spin (p.angle i-(a.m:ℝ)) * (Spin a.m * template j) =
      Spin (p.angle i) * template j := by
    rw [← mul_assoc]
    unfold Spin
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [ih] at hB
  rw [vertex_actual]
  change boxOk (output b angles j) (Spin (p.angle i)*template j + p.translation i)
  exact ⟨add_ok hB.1 hx,add_ok hB.2 hy⟩

def Encloses (target : Rect) (xy : I×I) : Prop :=
  target.lx ≤ xy.1.lo ∧ xy.1.hi ≤ target.ux ∧ target.ly ≤ xy.2.lo ∧ xy.2.hi ≤ target.uy
instance (target : Rect) (xy : I×I) : Decidable (Encloses target xy) := by unfold Encloses; infer_instance

theorem inside_of_encloses {target xy z} (he : Encloses target xy) (hz : boxOk xy z) :
    insideRect target z :=
  ⟨⟨(cast_le he.1).trans hz.1.1,hz.1.2.trans (cast_le he.2.1)⟩,
    ⟨(cast_le he.2.2.1).trans hz.2.1,hz.2.2.trans (cast_le he.2.2.2)⟩⟩


end MoserWorm.GlobalStrict.Four.LastRectWide




