import LastFanModel

open MoserWorm Complex Set MeasureTheory FifthStrict.Inner
open scoped ENNReal
noncomputable section
namespace MoserWorm.GlobalStrict.Four.LastFan
open LastRect

structure W where
  weight : ℚ
  row : LabelRow

def projection (r : Rect) (dx dy : ℤ) : I :=
  add (scl ⟨r.lx,r.ux⟩ dx) (scl ⟨r.ly,r.uy⟩ dy)

theorem projection_ok {r : Rect} {z : ℂ} (h : insideRect r z) (row : LabelRow) :
    Ok (projection r row.directionX row.directionY) (abscissa row.direction z) := by
  have hx : Ok ⟨r.lx,r.ux⟩ z.re := h.1
  have hy : Ok ⟨r.ly,r.uy⟩ z.im := h.2
  have hs := add_ok (scl_ok hx (row.directionX:ℚ)) (scl_ok hy (row.directionY:ℚ))
  simp only [abscissa,projected_re,LabelRow.direction]
  push_cast at hs
  simpa only [projection,mul_comm] using hs

def pathCheck (r : V → Rect) (a : LabelRow) (v : V) : List V → Bool
  | [] => decide (v=a.finish)
  | q::qs => decide ((projection (r v) a.directionX a.directionY).hi ≤
      (projection (r q) a.directionX a.directionY).lo) && pathCheck r a q qs

theorem path_sound (r : V→Rect) (p : Placement)
    (enclose : ∀ i, insideRect (r i) (labeledVertex p i))
    (a : LabelRow) (v : V) (vs : List V) (h : pathCheck r a v vs=true) :
    OrderedLabels p a.direction a.finish v vs := by
  induction vs generalizing v with
  | nil =>
    change v=a.finish
    exact of_decide_eq_true h
  | cons q qs ih =>
    have hc := Bool.and_eq_true_iff.mp h
    have hb := cast_le (of_decide_eq_true hc.1)
    have hv := projection_ok (enclose v) a
    have hq := projection_ok (enclose q) a
    exact ⟨hv.2.trans (hb.trans hq.1),ih q hc.2⟩

def rowCheck (r : V→Rect) (a : W) : Bool :=
  ((decide (0 ≤ a.weight) && decide (a.row.directionX≠0 ∨ a.row.directionY≠0)) &&
    pathCheck r a.row a.row.start a.row.lower) && pathCheck r a.row a.row.start a.row.upper

theorem row_sound {r : V→Rect} {p : Placement}
    (enclose : ∀ i, insideRect (r i) (labeledVertex p i))
    {a : W} (h : rowCheck r a=true) : 0≤(a.weight:ℝ) ∧ a.row.Ordered p := by
  have hh := Bool.and_eq_true_iff.mp h
  have h1 := Bool.and_eq_true_iff.mp hh.1
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have hw : 0 ≤ a.weight := of_decide_eq_true h2.1
  have hn : a.row.directionX≠0 ∨ a.row.directionY≠0 := of_decide_eq_true h2.2
  have dir : a.row.direction≠0 := by
    intro hzero
    rcases hn with hx | hy
    · have e := congrArg Complex.re hzero
      change (a.row.directionX:ℝ)=0 at e
      exact hx (by exact_mod_cast e)
    · have e := congrArg Complex.im hzero
      change (a.row.directionY:ℝ)=0 at e
      exact hy (by exact_mod_cast e)
  exact ⟨by exact_mod_cast hw,dir,path_sound r p enclose _ _ _ h1.2,
    path_sound r p enclose _ _ _ hh.2⟩

def edge (b : Raw) (a : Fin 3→Angle) (i j : V) : P :=
  product (form b a i false) (form b a j true) ++ scaleP (-1)
    (product (form b a i true) (form b a j false))
def edgeR (b : Raw) (a : Fin 3→Angle) (i j : V) : RP :=
  productR (formR b a i false) (formR b a j true) ++ scaleR (-1)
    (productR (formR b a i true) (formR b a j false))

theorem edge_ok {b : Raw} {a : Fin 3→Angle} (checks : ∀ i, AngleCheck b (a i) i) (i j : V) :
    encl (edge b a i j) (edgeR b a i j) := by
  have h := encl_append (product_encl (form_ok checks i false) (form_ok checks j true))
    (scale_encl (-1) (product_encl (form_ok checks i true) (form_ok checks j false)))
  simpa [edge,edgeR] using h

theorem edge_value {b : Raw} {a : Fin 3→Angle} {p : Placement} {z : V→ℝ}
    (h0 : z 0=1) (hz : Decoder b a p z) (i j : V) :
    ev z (edgeR b a i j) = cross (labeledVertex p i) (labeledVertex p j) := by
  simp only [edgeR,ev_append,ev_scale,ev_product,form_value h0 hz,Bool.false_eq_true,if_false,if_true,cross_apply]
  ring

def pathPoly (b : Raw) (a : Fin 3→Angle) (i : V) : List V→P
  | [] => []
  | j::js => edge b a i j ++ pathPoly b a j js
def pathPolyR (b : Raw) (a : Fin 3→Angle) (i : V) : List V→RP
  | [] => []
  | j::js => edgeR b a i j ++ pathPolyR b a j js

theorem path_ok {b : Raw} {a : Fin 3→Angle} (checks : ∀ i, AngleCheck b (a i) i)
    (i : V) (vs : List V) : encl (pathPoly b a i vs) (pathPolyR b a i vs) := by
  induction vs generalizing i with
  | nil => exact List.Forall₂.nil
  | cons j js ih => exact encl_append (edge_ok checks i j) (ih j)

theorem path_value {b : Raw} {a : Fin 3→Angle} {p : Placement} {z : V→ℝ}
    (h0 : z 0=1) (hz : Decoder b a p z) (i : V) (vs : List V) :
    ev z (pathPolyR b a i vs) = turnSum (labeledVertex p i) (vs.map (labeledVertex p)) := by
  induction vs generalizing i with
  | nil => rfl
  | cons j js ih =>
    simp only [pathPolyR,ev_append,edge_value h0 hz,ih,List.map_cons,turnSum]

def mixPoly (b : Raw) (a : Fin 3→Angle) : List W→P
  | [] => []
  | r::rs =>
    scaleP (r.weight/2) (pathPoly b a r.row.start r.row.lower) ++
    scaleP (-r.weight/2) (pathPoly b a r.row.start r.row.upper) ++ mixPoly b a rs
def mixPolyR (b : Raw) (a : Fin 3→Angle) : List W→RP
  | [] => []
  | r::rs =>
    scaleR ((r.weight:ℝ)/2) (pathPolyR b a r.row.start r.row.lower) ++
    scaleR (-(r.weight:ℝ)/2) (pathPolyR b a r.row.start r.row.upper) ++ mixPolyR b a rs

def mixVal (p : Placement) (ws : List W) : ℝ := (ws.map fun r => (r.weight:ℝ)*r.row.area p).sum

theorem mix_ok {b : Raw} {a : Fin 3→Angle} (checks : ∀ i, AngleCheck b (a i) i)
    (ws : List W) : encl (mixPoly b a ws) (mixPolyR b a ws) := by
  induction ws with
  | nil => exact List.Forall₂.nil
  | cons r rs ih =>
    have h1 := scale_encl (r.weight/2) (path_ok checks r.row.start r.row.lower)
    have h2 := scale_encl (-r.weight/2) (path_ok checks r.row.start r.row.upper)
    simpa [mixPoly,mixPolyR] using encl_append (encl_append h1 h2) ih

theorem mix_value {b : Raw} {a : Fin 3→Angle} {p : Placement} {z : V→ℝ}
    (h0 : z 0=1) (hz : Decoder b a p z) (ws : List W) :
    ev z (mixPolyR b a ws) = mixVal p ws := by
  induction ws with
  | nil => rfl
  | cons r rs ih =>
    simp only [mixPolyR,ev_append,ev_scale,path_value h0 hz,ih,mixVal,List.map_cons,
      List.sum_cons,LabelRow.area]
    ring

theorem mix_bounded (p : Placement) (ws : List W)
    (h : ∀ r ∈ ws, 0≤(r.weight:ℝ) ∧ r.row.Ordered p) :
    mixVal p ws ≤ ((ws.map fun r => (r.weight:ℝ)).sum)*placementArea p := by
  induction ws with
  | nil => simp [mixVal]
  | cons r rs ih =>
    obtain ⟨hw,hr⟩ := h r (by simp)
    have hvol := LabelRow.area_le kellerQuadSound hr
    have hle : r.row.area p ≤ placementArea p :=
      (ENNReal.ofReal_le_iff_le_toReal (placementVolume_ne_top p)).1 hvol
    have hm := ih (fun u hu => h u (by simp [hu]))
    simp only [mixVal,List.map_cons,List.sum_cons]
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hle hw) hm

theorem certificate_sound {b : Raw} {a : Fin 3→Angle} (checks : ∀ i, AngleCheck b (a i) i)
    (p : Placement) (mem : InRaw b p) (rs : V→Rect)
    (enclose : ∀ i, insideRect (rs i) (labeledVertex p i)) (ws : List W)
    (geom : ws.all (rowCheck rs)=true) (weight : (ws.map W.weight).sum=1)
    (target : ℚ) (arith : target ≤ lower (collect (mixPoly b a ws))) :
    (target:ℝ) ≤ placementArea p := by
  obtain ⟨z,z0,zb,decode⟩ := inputs mem checks
  have hn := lower_sound (collect_encl (mix_ok checks ws)) z z0 zb
  rw [ev_collect,mix_value z0 decode] at hn
  have hm := mix_bounded p ws (fun r hr => row_sound enclose (List.all_eq_true.mp geom r hr))
  have hw : (ws.map fun r => (r.weight:ℝ)).sum=1 := by
    have e := congrArg (fun r : ℚ => (r:ℝ)) weight
    push_cast at e
    simpa [List.map_map,Function.comp_def] using e
  rw [hw,one_mul] at hm
  exact (cast_le arith).trans (hn.trans hm)

end MoserWorm.GlobalStrict.Four.LastFan

