import Std

namespace WormCoverage

abbrev Interval := Int × Int
abbrev Box := List Interval

def inBox {α : Type} [LE α] (cast : Int → α) (point : Nat → α) (axis : Nat) :
    Box → Prop
  | [] => True
  | (lo, hi) :: rest =>
      cast lo ≤ point axis ∧ point axis ≤ cast hi ∧ inBox cast point (axis + 1) rest

def contained : Box → Box → Bool
  | [], [] => true
  | (a,b) :: as, (c,d) :: cs => decide (c ≤ a) && decide (b ≤ d) && contained as cs
  | _, _ => false

theorem contained_sound {α : Type} [LE α] (cast : Int → α)
    (mono : ∀ {x y}, x ≤ y → cast x ≤ cast y)
    (trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z)
    (point : Nat → α) (axis : Nat) (inner outer : Box)
    (test : contained inner outer = true)
    (mem : inBox cast point axis inner) : inBox cast point axis outer := by
  induction inner generalizing axis outer with
  | nil =>
    cases outer <;> simp_all [contained, inBox]
  | cons h t ih =>
    cases outer with
    | nil => simp [inBox]
    | cons k s =>
      obtain ⟨a,b⟩ := h
      obtain ⟨c,d⟩ := k
      simp [contained] at test
      exact ⟨trans (mono test.1.1) mem.1, trans mem.2.1 (mono test.1.2),
        ih (axis+1) s test.2 mem.2.2⟩

def split : Box → Nat → Int → Option (Box × Box)
  | [], _, _ => none
  | (a,b) :: tail, 0, u =>
      if a ≤ u ∧ u ≤ b then some ((a,u) :: tail, (u,b) :: tail) else none
  | h :: tail, i+1, u =>
      (split tail i u).map fun (left,right) => (h :: left,h :: right)

theorem split_sound {α : Type} [LE α] (cast : Int → α) (point : Nat → α)
    (total : ∀ (a b : α), a ≤ b ∨ b ≤ a)
    (origin : Nat) (b : Box) (axis : Nat) (coord : Int) (lhs rhs : Box)
    (s : split b axis coord = some (lhs,rhs))
    (h : inBox cast point origin b) :
    inBox cast point origin lhs ∨ inBox cast point origin rhs := by
  induction b generalizing origin axis lhs rhs with
  | nil => simp [split] at s
  | cons hd tl ih =>
    obtain ⟨a,b⟩ := hd
    cases axis with
    | zero =>
      by_cases bound : a ≤ coord ∧ coord ≤ b
      · simp [split, bound] at s
        obtain ⟨rfl,rfl⟩ := s
        rcases total (point origin) (cast coord) with hle | hge
        · exact Or.inl ⟨h.1, hle, h.2.2⟩
        · exact Or.inr ⟨hge, h.2.1, h.2.2⟩
      · simp [split, bound] at s
    | succ i =>
      cases he : split tl i coord with
      | none => simp [split, he] at s
      | some child =>
        obtain ⟨l,r⟩ := child
        simp [split, he] at s
        obtain ⟨rfl,rfl⟩ := s
        rcases ih (origin+1) i l r he h.2.2 with hl | hr
        · exact Or.inl ⟨h.1,h.2.1,hl⟩
        · exact Or.inr ⟨h.1,h.2.1,hr⟩

inductive Cover where
  | discharged (ref : Nat)
  | retained (ref : Nat)
  | bisect (axis : Nat) (coord : Int) (left right : Cover)
  deriving Repr

def checksAt (tab : Array Box) (b : Box) (i : Nat) : Bool :=
  match tab[i]? with
  | none => false
  | some c => contained b c

def verify (discharged retained : Array Box) (b : Box) : Cover → Bool
  | .discharged i => checksAt discharged b i
  | .retained i => checksAt retained b i
  | .bisect i u l r =>
    match split b i u with
    | none => false
    | some (lb,rb) => verify discharged retained lb l && verify discharged retained rb r

def holdsSome {α : Type} [LE α] (cast : Int → α) (point : Nat → α)
    (tab : Array Box) : Prop :=
  ∃ (i : Nat) (b : Box), tab[i]? = some b ∧ inBox cast point 0 b

theorem checksAt_sound {α : Type} [LE α] (cast : Int → α)
    (mono : ∀ {x y}, x ≤ y → cast x ≤ cast y)
    (trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z)
    (point : Nat → α) (tab : Array Box) (b : Box) (i : Nat)
    (v : checksAt tab b i = true) (mem : inBox cast point 0 b) :
    holdsSome cast point tab := by
  cases he : tab[i]? with
  | none => simp [checksAt,he] at v
  | some p =>
    exact ⟨i,p,he,contained_sound cast mono trans point 0 b p
      (by simpa [checksAt,he] using v) mem⟩

theorem cover_sound {α : Type} [LE α] (cast : Int → α)
    (mono : ∀ {x y}, x ≤ y → cast x ≤ cast y)
    (trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z)
    (total : ∀ (x y : α), x ≤ y ∨ y ≤ x)
    (point : Nat → α) (discharged retained : Array Box)
    (b : Box) (tree : Cover) (check : verify discharged retained b tree = true)
    (mem : inBox cast point 0 b) :
    holdsSome cast point discharged ∨ holdsSome cast point retained := by
  induction tree generalizing b with
  | discharged i => exact Or.inl (checksAt_sound cast mono trans point discharged b i check mem)
  | retained i => exact Or.inr (checksAt_sound cast mono trans point retained b i check mem)
  | bisect a c l r il ir =>
    cases he : split b a c with
    | none => simp [verify,he] at check
    | some bs =>
      obtain ⟨lb,rb⟩ := bs
      simp [verify,he] at check
      rcases split_sound cast point total 0 b a c lb rb he mem with hm | hm
      · exact il lb check.1 hm
      · exact ir rb check.2 hm

theorem empty_no_point {α : Type} [LE α] (cast : Int → α) (point : Nat → α) :
    ¬ holdsSome cast point #[] := by
  rintro ⟨i,b,h,_⟩
  simp at h

theorem discharge_if_empty {α : Type} [LE α] (cast : Int → α)
    (mono : ∀ {x y}, x ≤ y → cast x ≤ cast y)
    (trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z)
    (total : ∀ (x y : α), x ≤ y ∨ y ≤ x)
    (point : Nat → α) (exclude : Prop) (discharged : Array Box)
    (cut_sound : holdsSome cast point discharged → exclude)
    (b : Box) (tree : Cover) (check : verify discharged #[] b tree = true)
    (mem : inBox cast point 0 b) : exclude := by
  exact (cover_sound cast mono trans total point discharged #[] b tree check mem).elim
    cut_sound (fun a => False.elim (empty_no_point cast point a))

structure Row where
  source : Box
  cuts : Array Box
  tree : Cover

def Row.valid (row : Row) : Bool := verify row.cuts #[] row.source row.tree

def validRows (rows : List Row) : Bool := rows.all Row.valid

theorem validRows_sound {α : Type} [LE α] (cast : Int → α)
    (mono : ∀ {x y}, x ≤ y → cast x ≤ cast y)
    (trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z)
    (total : ∀ (x y : α), x ≤ y ∨ y ≤ x)
    (point : Nat → α) (exclude : Prop) (rows : List Row)
    (accepted : validRows rows = true)
    (cut_sound : ∀ r ∈ rows, holdsSome cast point r.cuts → exclude)
    (row : Row) (belongs : row ∈ rows)
    (pace : inBox cast point 0 row.source) : exclude := by
  exact discharge_if_empty cast mono trans total point exclude row.cuts
    (cut_sound row belongs) row.source row.tree ((List.all_eq_true.mp accepted) row belongs) pace

end WormCoverage
