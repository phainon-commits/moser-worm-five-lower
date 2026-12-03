import LastFanCertificate

open MoserWorm Set MeasureTheory FifthStrict.Inner
noncomputable section
namespace MoserWorm.GlobalStrict.Four.LastFan.Cached
open LastRect LastFan

abbrev Forms := V → Bool → L

/-- Componentwise outward weakening of a sparse interval list, preserving indices. -/
def widen {α : Type*} [DecidableEq α] : List (α × I) → List (α × I) → Bool
  | [],[] => true
  | t::ts,u::us => decide (t.1=u.1 ∧ t.2.lo≤u.2.lo ∧ u.2.hi≤t.2.hi) && widen ts us
  | _,_ => false

theorem weaken {α : Type*} [DecidableEq α] {a b : List (α×I)} {c : List (α×ℝ)}
    (h : widen a b=true) (ok : List.Forall₂ (fun i j => i.1=j.1 ∧ Ok i.2 j.2) b c) :
    List.Forall₂ (fun i j => i.1=j.1 ∧ Ok i.2 j.2) a c := by
  induction ok generalizing a with
  | nil =>
    cases a
    · exact List.Forall₂.nil
    · simp [widen] at h
  | @cons j k js ks hk hs ih =>
    cases a with
    | nil => simp [widen] at h
    | cons i is =>
      obtain ⟨hb,ht⟩ := Bool.and_eq_true_iff.mp h
      have hh : i.1=j.1 ∧ i.2.lo≤j.2.lo ∧ j.2.hi ≤ i.2.hi := of_decide_eq_true hb
      exact List.Forall₂.cons ⟨hh.1.trans hk.1,
        (cast_le hh.2.1).trans hk.2.1,hk.2.2.trans (cast_le hh.2.2)⟩ (ih ht)

def edgeCache (f : Forms) (i j : V) : P :=
  product (f i false) (f j true) ++ scaleP (-1) (product (f i true) (f j false))

def pathCache (f : Forms) (i : V) : List V → P
  | [] => []
  | j::js => edgeCache f i j ++ pathCache f j js

def rowCache (f : Forms) (r : W) : P :=
  scaleP (r.weight/2) (pathCache f r.row.start r.row.lower) ++
  scaleP (-r.weight/2) (pathCache f r.row.start r.row.upper)

theorem edge_ok {b : Raw} {a : Fin 3→Angle} (f : Forms)
    (h : ∀ i s, linEncl (f i s) (formR b a i s)) (i j : V) :
    encl (edgeCache f i j) (edgeR b a i j) := by
  have v := encl_append (product_encl (h i false) (h j true))
    (scale_encl (-1) (product_encl (h i true) (h j false)))
  simpa [edgeCache,edgeR] using v

theorem path_ok {b : Raw} {a : Fin 3→Angle} (f : Forms)
    (h : ∀ i s, linEncl (f i s) (formR b a i s)) (i : V) (xs : List V) :
    encl (pathCache f i xs) (pathPolyR b a i xs) := by
  induction xs generalizing i with
  | nil => exact List.Forall₂.nil
  | cons j js ih => exact encl_append (edge_ok f h i j) (ih j)

def rowR (b : Raw) (a : Fin 3→Angle) (r : W) : RP :=
  scaleR ((r.weight:ℝ)/2) (pathPolyR b a r.row.start r.row.lower) ++
  scaleR (-(r.weight:ℝ)/2) (pathPolyR b a r.row.start r.row.upper)

theorem row_ok {b : Raw} {a : Fin 3→Angle} (f : Forms)
    (h : ∀ i s, linEncl (f i s) (formR b a i s)) (r : W) :
    encl (rowCache f r) (rowR b a r) := by
  have h1 := scale_encl (r.weight/2) (path_ok f h r.row.start r.row.lower)
  have h2 := scale_encl (-r.weight/2) (path_ok f h r.row.start r.row.upper)
  simpa [rowCache,rowR] using encl_append h1 h2

theorem row_eval {b : Raw} {a : Fin 3→Angle} {p : Placement} {z : V→ℝ}
    (hz0 : z 0=1) (hz : Decoder b a p z) (r : W) :
    ev z (collectR (rowR b a r))=(r.weight:ℝ)*r.row.area p := by
  simp only [ev_collect,rowR,ev_append,ev_scale,path_value hz0 hz,LabelRow.area]
  ring

theorem row_list {b : Raw} {a : Fin 3→Angle} (f : Forms)
    (h : ∀ i s, linEncl (f i s) (formR b a i s))
    {data : List P} {ws : List W}
    (stages : List.Forall₂ (fun p r => widen p (collect (rowCache f r))=true) data ws) :
    encl data.flatten (ws.flatMap fun r => collectR (rowR b a r)) := by
  induction stages with
  | nil => exact List.Forall₂.nil
  | cons hstage _ ih => exact encl_append (weaken hstage (collect_encl (row_ok f h _))) ih

theorem collected_rows_eval {b : Raw} {a : Fin 3→Angle} {p : Placement} {z : V→ℝ}
    (h0 : z 0=1) (hz : Decoder b a p z) (ws : List W) :
    ev z (ws.flatMap fun r => collectR (rowR b a r))=mixVal p ws := by
  induction ws with
  | nil => rfl
  | cons r rs ih => simp only [List.flatMap_cons,ev_append,row_eval h0 hz,ih,
      mixVal,List.map_cons,List.sum_cons]

theorem sound {b : Raw} {a : Fin 3→Angle} (checks : ∀ i, AngleCheck b (a i) i)
    (p : Placement) (mem : InRaw b p) (rs : V→Rect)
    (enclose : ∀ i, insideRect (rs i) (labeledVertex p i)) (ws : List W)
    (geom : ws.all (rowCheck rs)=true) (weight : (ws.map W.weight).sum=1)
    (forms : Forms) (data : List P)
    (verifyForms : ∀ i s, widen (forms i s) (form b a i s)=true)
    (verifyRows : List.Forall₂ (fun p r => widen p (collect (rowCache forms r))=true) data ws)
    (target : ℚ) (arith : target ≤ lower (collect data.flatten)) :
    (target:ℝ) ≤ placementArea p := by
  obtain ⟨z,z0,zb,decode⟩ := inputs mem checks
  have hforms i s := weaken (verifyForms i s) (form_ok checks i s)
  have hn := lower_sound (collect_encl (row_list forms hforms verifyRows)) z z0 zb
  rw [ev_collect,collected_rows_eval z0 decode] at hn
  have hm := mix_bounded p ws (fun r hr => row_sound enclose (List.all_eq_true.mp geom r hr))
  have hw : (ws.map fun r => (r.weight:ℝ)).sum=1 := by
    have e := congrArg (fun r : ℚ => (r:ℝ)) weight
    push_cast at e
    simpa [List.map_map,Function.comp_def] using e
  rw [hw,one_mul] at hm
  exact (cast_le arith).trans (hn.trans hm)

end MoserWorm.GlobalStrict.Four.LastFan.Cached


