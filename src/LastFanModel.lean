import LastFanPolynomial

open MoserWorm Complex Set
noncomputable section
namespace MoserWorm.GlobalStrict.Four.LastFan
open LastRect

def center (a : I) : ℚ := (a.lo+a.hi)/2
def radius (a : I) : ℚ := (a.hi-a.lo)/2

theorem normalize {a : I} {x : ℝ} (h : Ok a x) :
    ∃ q : ℝ, |q|≤1 ∧ x=(center a:ℝ)+(radius a:ℝ)*q := by
  let c := (center a:ℝ)
  let r := (radius a:ℝ)
  have h1 : c-r ≤ x := by
    calc c-r = (a.lo:ℝ) := by dsimp [c,r,center,radius]; push_cast; ring
         _ ≤ x := h.1
  have h2 : x ≤ c+r := by
    calc x ≤ (a.hi:ℝ) := h.2
         _ = c+r := by dsimp [c,r,center,radius]; push_cast; ring
  have hr : 0 ≤ r := by linarith
  by_cases hzero : r=0
  · exact ⟨0,by norm_num,by linarith⟩
  · let q := (x-c)/r
    have he : r*q=x-c := by dsimp [q]; field_simp
    refine ⟨q,abs_le.mpr ⟨?_,?_⟩,by linarith⟩
    · dsimp [q]
      apply (le_div_iff₀ (lt_of_le_of_ne hr (Ne.symm hzero))).2
      linarith
    · dsimp [q]
      apply (div_le_iff₀ (lt_of_le_of_ne hr (Ne.symm hzero))).2
      linarith

def ri (i : Fin 3) (j : Fin 4) : V := ⟨1+4*i.val+j.val,by omega⟩

def params (b : Raw) (a : Fin 3 → Angle) (i : Fin 3) : Fin 4 → I :=
  ![raw b (xIdx i), raw b (yIdx i), remC (a i), remS (a i)]
def paramsR (a : Fin 3 → Angle) (p : Placement) (i : Fin 3) : Fin 4 → ℝ :=
  ![(p.translation i).re,(p.translation i).im,
    Real.cos (p.angle i-(a i).m),Real.sin (p.angle i-(a i).m)]

private theorem crAngle (p : Placement) (i : Fin 3) :
    coords p (angIdx i) = p.angle i := by fin_cases i <;> rfl
private theorem crRe (p : Placement) (i : Fin 3) :
    coords p (xIdx i) = (p.translation i).re := by fin_cases i <;> rfl
private theorem crIm (p : Placement) (i : Fin 3) :
    coords p (yIdx i) = (p.translation i).im := by fin_cases i <;> rfl

theorem params_ok {b : Raw} {a : Fin 3 → Angle} {p : Placement}
    (mem : InRaw b p) (checks : ∀ i, AngleCheck b (a i) i) (i : Fin 3) (j : Fin 4) :
    Ok (params b a i j) (paramsR a p i j) := by
  obtain ⟨h0,h1,hlo,hhi,_,hr⟩ := checks i
  have ha : Ok (raw b (angIdx i)) (p.angle i) := by simpa only [crAngle] using mem (angIdx i)
  have hl := cast_le hlo
  have hh := cast_le hhi
  push_cast at hl hh
  have hδ : |p.angle i-((a i).m:ℝ)| ≤ ((a i).r:ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [ha.1,ha.2]
  obtain ⟨hc,hs⟩ := rem_sound (a i) (by simpa using cast_le h0) (by simpa using cast_le h1) hr hδ
  have hx : Ok (raw b (xIdx i)) (p.translation i).re := by simpa only [crRe] using mem (xIdx i)
  have hy : Ok (raw b (yIdx i)) (p.translation i).im := by simpa only [crIm] using mem (yIdx i)
  fin_cases j
  · exact hx
  · exact hy
  · exact hc
  · exact hs

def packed (f : Fin 3→Fin 4→ℝ) : V → ℝ :=
  ![1,f 0 0,f 0 1,f 0 2,f 0 3,f 1 0,f 1 1,f 1 2,f 1 3,f 2 0,f 2 1,f 2 2,f 2 3]
def Decoder (b : Raw) (a : Fin 3 → Angle) (p : Placement) (z : V → ℝ) : Prop :=
  ∀ i j, paramsR a p i j = (center (params b a i j):ℝ)+(radius (params b a i j):ℝ)*z (ri i j)

theorem inputs {b : Raw} {a : Fin 3 → Angle} {p : Placement}
    (h : InRaw b p) (checks : ∀ i, AngleCheck b (a i) i) :
    ∃ z : V→ℝ, z 0=1 ∧ (∀ i, |z i|≤1) ∧ Decoder b a p z := by
  have hex (i : Fin 3) (j : Fin 4) := normalize (params_ok h checks i j)
  choose f hf using hex
  refine ⟨packed f,rfl,?_,?_⟩
  · intro i
    fin_cases i
    · norm_num [packed]
    · exact (hf 0 0).1
    · exact (hf 0 1).1
    · exact (hf 0 2).1
    · exact (hf 0 3).1
    · exact (hf 1 0).1
    · exact (hf 1 1).1
    · exact (hf 1 2).1
    · exact (hf 1 3).1
    · exact (hf 2 0).1
    · exact (hf 2 1).1
    · exact (hf 2 2).1
    · exact (hf 2 3).1
  · intro i j
    have e : packed f (ri i j)=f i j := by fin_cases i <;> fin_cases j <;> rfl
    rw [e]
    exact (hf i j).2

def zbase (a : Fin 3 → Angle) (j : Fin 11) : I×I :=
  let c := a (body j)
  Turn c.c c.s (baseRects j)
def zbaseR (a : Fin 3 → Angle) (j : Fin 11) : ℂ := Spin (a (body j)).m * template j

theorem zbase_ok {b : Raw} {a : Fin 3 → Angle} (checks : ∀ i, AngleCheck b (a i) i)
    (j : Fin 11) : boxOk (zbase a j) (zbaseR a j) := by
  have c := trig_sound (checks (body j)).2.2.2.2.1
  exact turn_ok c.1 c.2 (base_sound j)

def coeffs (par : Fin 4 → I) (base : I×I) (i : Fin 3) (imag : Bool) : L :=
  let u := if imag then (1:Fin 4) else 0
  let x := if imag then base.2 else base.1
  let y := if imag then base.1 else neg base.2
  [(0,add (add (pt (center (par u))) (scl x (center (par 2)))) (scl y (center (par 3)))),
   (ri i u,pt (radius (par u))), (ri i 2,scl x (radius (par 2))),
   (ri i 3,scl y (radius (par 3)))]

def coeffsR (par : Fin 4 → I) (base : ℂ) (i : Fin 3) (imag : Bool) : RL :=
  let u := if imag then (1:Fin 4) else 0
  let x := if imag then base.im else base.re
  let y := if imag then base.re else -base.im
  [(0,(center (par u):ℝ)+x*(center (par 2):ℝ)+y*(center (par 3):ℝ)),
   (ri i u,(radius (par u):ℝ)), (ri i 2,x*(radius (par 2):ℝ)),
   (ri i 3,y*(radius (par 3):ℝ))]

theorem coeffs_ok (par : Fin 4 → I) {w : I×I} {v : ℂ} (hv : boxOk w v)
    (i : Fin 3) (s : Bool) : linEncl (coeffs par w i s) (coeffsR par v i s) := by
  cases s
  · exact List.Forall₂.cons ⟨rfl,add_ok (add_ok (pt_ok _) (scl_ok hv.1 _)) (scl_ok (neg_ok hv.2) _)⟩
      (List.Forall₂.cons ⟨rfl,pt_ok _⟩ (List.Forall₂.cons ⟨rfl,scl_ok hv.1 _⟩
      (List.Forall₂.cons ⟨rfl,scl_ok (neg_ok hv.2) _⟩ List.Forall₂.nil)))
  · exact List.Forall₂.cons ⟨rfl,add_ok (add_ok (pt_ok _) (scl_ok hv.2 _)) (scl_ok hv.1 _)⟩
      (List.Forall₂.cons ⟨rfl,pt_ok _⟩ (List.Forall₂.cons ⟨rfl,scl_ok hv.2 _⟩
      (List.Forall₂.cons ⟨rfl,scl_ok hv.1 _⟩ List.Forall₂.nil)))

def moving (j : V) : Fin 11 := ⟨j.val-2,by omega⟩
def fixed (j : V) (imag : Bool) : ℚ := if imag then 0 else if j=0 then -1/2 else 1/2
def form (b : Raw) (a : Fin 3→Angle) (j : V) (imag : Bool) : L :=
  if j.val<2 then [(0,pt (fixed j imag))] else
    coeffs (params b a (body (moving j))) (zbase a (moving j)) (body (moving j)) imag
def formR (b : Raw) (a : Fin 3→Angle) (j : V) (imag : Bool) : RL :=
  if j.val<2 then [(0,(fixed j imag:ℝ))] else
    coeffsR (params b a (body (moving j))) (zbaseR a (moving j)) (body (moving j)) imag

theorem form_ok {b : Raw} {a : Fin 3→Angle} (checks : ∀ i, AngleCheck b (a i) i)
    (j : V) (imag : Bool) : linEncl (form b a j imag) (formR b a j imag) := by
  unfold form formR
  split
  · exact List.Forall₂.cons ⟨rfl,pt_ok _⟩ List.Forall₂.nil
  · exact coeffs_ok _ (zbase_ok checks _) _ _

theorem coeffs_value {b : Raw} {a : Fin 3→Angle} {p : Placement} {z : V→ℝ}
    (h0 : z 0=1) (hz : Decoder b a p z) (j : Fin 11) (imag : Bool) :
    lin z (coeffsR (params b a (body j)) (zbaseR a j) (body j) imag) =
      (if imag then (labeledVertex p (index j)).im else (labeledVertex p (index j)).re) := by
  let i := body j
  let ang := (a i).m
  have he : Spin (p.angle i-(ang:ℝ)) * (Spin ang * template j) =
      Spin (p.angle i)*template j := by
    rw [← mul_assoc]
    unfold Spin
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [vertex_actual]
  change _=(if imag then (Spin (p.angle i)*template j+p.translation i).im
    else (Spin (p.angle i)*template j+p.translation i).re)
  rw [← he]
  have hX := hz i 0
  have hY := hz i 1
  have hC := hz i 2
  have hS := hz i 3
  change (p.translation i).re = _ at hX
  change (p.translation i).im = _ at hY
  change Real.cos (p.angle i-(ang:ℝ)) = _ at hC
  change Real.sin (p.angle i-(ang:ℝ)) = _ at hS
  cases imag <;> simp only [Bool.false_eq_true,if_false,if_true,coeffsR,lin_cons,
    lin,List.map_nil,List.sum_nil,h0,mul_one,add_zero,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Spin,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  all_goals
    dsimp [zbaseR,Spin,i,ang] at hX hY hC hS ⊢
    simp only [hX,hY,hC,hS,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      h0,mul_one,add_zero,Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp only [← Complex.ofReal_ratCast,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    ring

theorem form_value {b : Raw} {a : Fin 3→Angle} {p : Placement} {z : V→ℝ}
    (h0 : z 0=1) (hz : Decoder b a p z) (j : V) (imag : Bool) :
    lin z (formR b a j imag) = if imag then (labeledVertex p j).im else (labeledVertex p j).re := by
  unfold formR
  split
  · rename_i h
    have cases : j=0 ∨ j=1 := by
      have h0 : j.val=0 ∨ j.val=1 := by omega
      exact h0.imp Fin.ext Fin.ext
    rcases cases with rfl | rfl <;> cases imag <;>
      norm_num [fixed,lin,h0,labeledVertex,labeledVertices,Complex.div_ofNat_re,Complex.div_ofNat_im]
  · rename_i h
    have eq : index (moving j)=j := Fin.ext (by change j.val-2+2=j.val; omega)
    simpa only [eq] using coeffs_value h0 hz (moving j) imag

end MoserWorm.GlobalStrict.Four.LastFan

