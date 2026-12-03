import Coverage.Real

namespace WormCoverage.Historical

inductive Tag where
  | highCut | carry | prior2483 | prior4052 | malformed
  deriving Repr, DecidableEq

inductive Tree where
  | leaf (kind : Tag)
  | branch (axis : Nat) (left right : Tree)

def closedChildren (box : Box) (axis : Nat) : Box × Box :=
  match box[axis]? with
  | none => (box,box)
  | some (a,b) => (split box axis ((a+b)/2)).getD (box,box)

theorem closedChildren_cover (point : Nat → ℝ) (b : Box) (axis : Nat)
    (mem : inBox nativeReal point 0 b) :
    inBox nativeReal point 0 (closedChildren b axis).1 ∨
    inBox nativeReal point 0 (closedChildren b axis).2 := by
  unfold closedChildren
  cases bh : b[axis]? with
  | none => simp [mem]
  | some r =>
    obtain ⟨x,y⟩ := r
    cases lab : split b axis ((x+y)/2) with
    | none => simp [lab,mem]
    | some p =>
      have h := split_sound nativeReal point le_total 0 b axis _ p.1 p.2
        (by simpa using lab) mem
      simpa [lab] using h

def Tree.leafCount : Tree → Nat
  | .leaf _ => 1
  | .branch _ l r => l.leafCount+r.leafCount

/-- A relation to real closed boxes, retaining the archive's one-based
preorder-leaf ordinal. -/
inductive At : Tree → Box → Nat → Nat → Box → Tag → Prop
  | leaf (kind) (root) (offset) :
      At (.leaf kind) root offset (offset+1) root kind
  | left {axis l r root offset ordinal dst kind}
      (h : At l (closedChildren root axis).1 offset ordinal dst kind) :
      At (.branch axis l r) root offset ordinal dst kind
  | right {axis l r root offset ordinal dst kind}
      (h : At r (closedChildren root axis).2 (offset+l.leafCount) ordinal dst kind) :
      At (.branch axis l r) root offset ordinal dst kind

theorem Tree.covers (point : Nat → ℝ) (t : Tree) (root : Box) (offset : Nat)
    (mem : inBox nativeReal point 0 root) :
    ∃ i b tag, At t root offset i b tag ∧ inBox nativeReal point 0 b := by
  induction t generalizing root offset with
  | leaf k => exact ⟨offset+1,root,k,.leaf k root offset,mem⟩
  | branch a l r il ir =>
    rcases closedChildren_cover point root a mem with hl | hr
    · obtain ⟨i,b,k,h,m⟩ := il _ offset hl
      exact ⟨i,b,k,.left h,m⟩
    · obtain ⟨i,b,k,h,m⟩ := ir _ (offset+l.leafCount) hr
      exact ⟨i,b,k,.right h,m⟩

def push (s : Option (List Tree)) (c : Char) : Option (List Tree) :=
  match s with
  | none => none
  | some stack =>
    if '0' ≤ c ∧ c ≤ '8' then
      match stack with
      | r :: l :: rest => some (.branch (c.toNat-'0'.toNat) l r :: rest)
      | _ => none
    else
      match c with
      | 'x' => some (.leaf .highCut :: stack)
      | 'h' => some (.leaf .carry :: stack)
      | 'a' => some (.leaf .prior2483 :: stack)
      | 'b' => some (.leaf .prior4052 :: stack)
      | _ => none

def decode (wire : String) : Option Tree :=
  match wire.foldl push (some []) with
  | some [t] => some t
  | _ => none

/-- Unreadable data produce an explicit low-threshold open case. -/
def conservativeTree (wire : String) : Tree :=
  (decode wire).getD (.leaf .malformed)

structure Part where
  id : Nat
  box : Box
  wire : String

def Part.at (p : Part) (id : Nat) (b : Box) (kind : Tag) : Prop :=
  At (conservativeTree p.wire) p.box 0 id b kind

inductive ExactAllowed : Tag → Prop
  | carry : ExactAllowed .carry
  | malformed : ExactAllowed .malformed

inductive HighAllowed : Tag → Prop
  | carry : HighAllowed .carry
  | prior2483 : HighAllowed .prior2483
  | prior4052 : HighAllowed .prior4052
  | malformed : HighAllowed .malformed

theorem high_from_part (point : Nat → ℝ) (p : Part)
    (located : inBox nativeReal point 0 p.box) (forbidden : Prop)
    (cuts : ∀ i b, p.at i b .highCut → inBox nativeReal point 0 b → forbidden) :
    forbidden ∨ ∃ i b tag, p.at i b tag ∧ HighAllowed tag ∧ inBox nativeReal point 0 b := by
  obtain ⟨i,b,k,h,m⟩ := (conservativeTree p.wire).covers point p.box 0 located
  cases k with
  | highCut => exact .inl (cuts i b h m)
  | carry => exact .inr ⟨i,b,_,h,.carry,m⟩
  | prior2483 => exact .inr ⟨i,b,_,h,.prior2483,m⟩
  | prior4052 => exact .inr ⟨i,b,_,h,.prior4052,m⟩
  | malformed => exact .inr ⟨i,b,_,h,.malformed,m⟩

theorem exact_from_part (point : Nat → ℝ) (p : Part)
    (located : inBox nativeReal point 0 p.box) (forbidden : Prop)
    (cuts : ∀ i b, p.at i b .highCut → inBox nativeReal point 0 b → forbidden)
    (priorA : ∀ i b, p.at i b .prior2483 → inBox nativeReal point 0 b → forbidden)
    (priorB : ∀ i b, p.at i b .prior4052 → inBox nativeReal point 0 b → forbidden) :
    forbidden ∨ ∃ i b tag, p.at i b tag ∧ ExactAllowed tag ∧ inBox nativeReal point 0 b := by
  rcases high_from_part point p located forbidden cuts with wrong | h
  · exact .inl wrong
  · obtain ⟨i,b,k,atbox,label,mem⟩ := h
    cases label with
    | carry => exact .inr ⟨i,b,_,atbox,.carry,mem⟩
    | prior2483 => exact .inl (priorA i b atbox mem)
    | prior4052 => exact .inl (priorB i b atbox mem)
    | malformed => exact .inr ⟨i,b,_,atbox,.malformed,mem⟩

def follow : Box → List (Nat × Bool) → Box
  | b, [] => b
  | b, (a,right) :: rest =>
    let p := closedChildren b a
    follow (if right then p.2 else p.1) rest

#print axioms exact_from_part

end WormCoverage.Historical
