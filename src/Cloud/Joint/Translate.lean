import Dec03.IntegerCoreArea
open MoserWorm MeasureTheory Set
open scoped ENNReal
namespace FifthStrict.CloudJoint
set_option maxHeartbeats 0

/-- Integral affine expression in the two unknown grid translation coordinates. -/
abbrev Form := Int × Int × Int
def val (l : Form) (x y : ℝ) : ℝ := l.1*x + l.2.1*y + l.2.2
abbrev V := Bool × Int × Int
noncomputable def pos (v : V) (x y : ℝ) : ℂ :=
  ⟨((v.2.1 : ℝ) + (if v.1 then x else 0))/10000000,
   ((v.2.2 : ℝ) + (if v.1 then y else 0))/10000000⟩
def origin : V := (false,0,0)
def edge (a b : V) : Form :=
  ((if a.1 then b.2.2 else 0) - (if b.1 then a.2.2 else 0),
   (if b.1 then a.2.1 else 0) - (if a.1 then b.2.1 else 0),
   a.2.1*b.2.2 - a.2.2*b.2.1)
def orient (a b c : V) : Form := edge a b + edge b c + edge c a
def atV (l : List V) (i : Nat) := l.getD i origin
def areaL (l : List V) : Form :=
  ∑ i ∈ Finset.range l.length, edge (atV l i) (atV l ((i+1)%l.length))

theorem val_add (a b : Form) (x y : ℝ) : val (a+b) x y = val a x y + val b x y := by
  rcases a with ⟨a1,a2,a3⟩; rcases b with ⟨b1,b2,b3⟩
  simp [val]; ring

theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → Form) (x y : ℝ) :
    val (∑ i ∈ s, f i) x y = ∑ i ∈ s, val (f i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val]
  | @insert i s hi ih => simp only [Finset.sum_insert hi,val_add,ih]

theorem edge_real (a b : V) (x y : ℝ) :
    cross (pos a x y) (pos b x y) = val (edge a b) x y / 100000000000000 := by
  rcases a with ⟨ma,ax,ay⟩; rcases b with ⟨mb,bx,by'⟩
  cases ma <;> cases mb <;> simp [edge,pos,val,cross_apply] <;> ring

theorem orient_real (a b c : V) (x y : ℝ) :
    cross (pos b x y-pos a x y) (pos c x y-pos a x y) =
      val (orient a b c) x y / 100000000000000 := by
  have det (u v w : ℂ) : cross (v-u) (w-u) = cross u v + cross v w + cross w u := by
    simp only [cross_apply,Complex.sub_re,Complex.sub_im]; ring
  rw [det,edge_real,edge_real,edge_real,orient,val_add,val_add]; ring

theorem at_pos (l : List V) (i : Nat) (x y : ℝ) :
    (l.map (fun v => pos v x y)).getD i 0 = pos (atV l i) x y := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, atV]
  change (Option.map (fun v => pos v x y) l[i]?).getD 0 = pos (l[i]?.getD origin) x y
  cases l[i]? with
  | none => exact Complex.ext (by simp [origin,pos]) (by simp [origin,pos])
  | some v => rfl

theorem polygon_area (l : List V) (x y : ℝ) :
    shoelace (l.map (fun v => pos v x y)) = val (areaL l) x y / 200000000000000 := by
  simp only [shoelace,List.length_map,at_pos,edge_real,areaL,val_sum]
  rw [←Finset.sum_div]; ring

def spokes (l : List V) : List Form :=
  (List.range l.length).flatMap fun i =>
    if 2 ≤ i then
      orient (atV l 0) (atV l 1) (atV l i) ::
      (if i+1 < l.length then [orient (atV l 0) (atV l i) (atV l (i+1))] else [])
    else []

theorem fan_real {l : List V} {x y : ℝ} (sz : 3 ≤ l.length)
    (positive : ∀ f ∈ spokes l, 0 < val f x y) :
    FanConditions (l.map (fun v => pos v x y)) := by
  refine ⟨by simpa using sz, ?_, ?_⟩
  · intro i hi hlen
    have h : i < l.length := by simpa using hlen
    have mem : orient (atV l 0) (atV l 1) (atV l i) ∈ spokes l := by
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr h,by simp [hi]⟩
    simp only [at_pos,orient_real]
    exact div_pos (positive _ mem) (by norm_num)
  · intro i hi hlen
    have h : i+1 < l.length := by simpa using hlen
    have mem : orient (atV l 0) (atV l i) (atV l (i+1)) ∈ spokes l := by
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),by simp [hi,h]⟩
    simp only [at_pos,orient_real]
    exact div_pos (positive _ mem) (by norm_num)

def cap (f : Form) : Form := (-f.1,-f.2.1,IntegerCaps.ceilingGrid-f.2.2)
theorem cap_nonneg {f : Form} {x y : ℝ} (ok : val f x y ≤ IntegerCaps.ceilingGrid) :
    0 ≤ val (cap f) x y := by
  simp [cap,val] at *; linarith

theorem area_cap {l : List V} {x y : ℝ} {K : Set ℂ} (conv : Convex ℝ K)
    (upper : volume K ≤ ENNReal.ofReal IntegerCaps.gridBudget)
    (inK : ∀ v ∈ l, pos v x y ∈ K) (sz : 3 ≤ l.length)
    (positive : ∀ f ∈ spokes l, 0 < val f x y) : 0 ≤ val (cap (areaL l)) x y := by
  have mem : ∀ z ∈ l.map (fun v => pos v x y), z ∈ K := by
    intro z h; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact inK _ hv
  have bound := (fan_shoelace_pos_le_volume _ (fan_real sz positive) conv mem).2.trans upper
  rw [polygon_area] at bound
  have h := (ENNReal.ofReal_le_ofReal_iff (by norm_num [IntegerCaps.gridBudget,IntegerCaps.ceilingGrid])).mp bound
  apply cap_nonneg
  unfold IntegerCaps.gridBudget at h; norm_num [IntegerCaps.ceilingGrid] at h ⊢; linarith

end FifthStrict.CloudJoint
