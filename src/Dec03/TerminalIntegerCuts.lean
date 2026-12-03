import Coverage.Core

namespace WormCoverage.TerminalCuts

abbrev SourceId := Nat × Nat × Nat × Nat

structure Cut where
  id : Nat
  box : Box

inductive Program where
  | hit (ref : Nat)
  | cut (axis : Nat) (coord : Int) (left right : Program)

structure FrozenRow where
  id : SourceId
  box : Box
  program : Program

def accepts (catalog : Array Cut) (b : Box) : Program → Bool
  | .hit key =>
    match catalog[key]? with
    | none => false
    | some target => contained b target.box
  | .cut axis coord l r =>
    match split b axis coord with
    | none => false
    | some (lo,hi) => accepts catalog lo l && accepts catalog hi r

def validRows (catalog : Array Cut) (rows : List FrozenRow) : Bool :=
  rows.all fun row => accepts catalog row.box row.program

def selected (catalog : Array Cut) (p : Program) : Cut → Prop :=
  match p with
  | .hit ref => fun c => catalog[ref]? = some c
  | .cut _ _ l r => fun c => selected catalog l c ∨ selected catalog r c

theorem accepts_sound {α : Type} [LE α] (cast : Int → α)
    (mono : ∀ {x y}, x ≤ y → cast x ≤ cast y)
    (trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z)
    (total : ∀ (x y : α), x ≤ y ∨ y ≤ x)
    (point : Nat → α) (origin : Nat) (catalog : Array Cut) (b : Box) (p : Program)
    (ok : accepts catalog b p = true) (mem : inBox cast point origin b) :
    ∃ c : Cut, selected catalog p c ∧ inBox cast point origin c.box := by
  induction p generalizing b with
  | hit key =>
    cases h : catalog[key]? with
    | none => simp [accepts,h] at ok
    | some c =>
      exact ⟨c,h,contained_sound cast mono trans point origin b c.box
        (by simpa [accepts,h] using ok) mem⟩
  | cut axis coord l r il ir =>
    cases h : split b axis coord with
    | none => simp [accepts,h] at ok
    | some bs =>
      obtain ⟨lo,hi⟩ := bs
      have both : accepts catalog lo l = true ∧ accepts catalog hi r = true := by
        simpa [accepts,h] using ok
      rcases split_sound cast point total origin b axis coord lo hi h mem with hm | hm
      · obtain ⟨c,hs,hh⟩ := il lo both.1 hm
        exact ⟨c,Or.inl hs,hh⟩
      · obtain ⟨c,hs,hh⟩ := ir hi both.2 hm
        exact ⟨c,Or.inr hs,hh⟩

theorem validRows_sound {α : Type} [LE α] (cast : Int → α)
    (mono : ∀ {x y}, x ≤ y → cast x ≤ cast y)
    (trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z)
    (total : ∀ (x y : α), x ≤ y ∨ y ≤ x)
    (point : Nat → α) (origin : Nat) (catalog : Array Cut) (rows : List FrozenRow)
    (ok : validRows catalog rows = true) (source : FrozenRow) (member : source ∈ rows)
    (mem : inBox cast point origin source.box) :
    ∃ c : Cut, selected catalog source.program c ∧ inBox cast point origin c.box :=
  accepts_sound cast mono trans total point origin catalog source.box source.program
    ((List.all_eq_true.mp ok) source member) mem

theorem picks {catalog : Array Cut} {program : Program} {c : Cut}
    (hit : selected catalog program c) : ∃ ref : Nat, catalog[ref]? = some c := by
  induction program with
  | hit ref =>
    have h : catalog[ref]? = some c := hit
    exact ⟨ref,h⟩
  | cut _ _ _ _ l r =>
    cases hit with
    | inl h => exact l h
    | inr h => exact r h

#print axioms validRows_sound
#print axioms picks
end WormCoverage.TerminalCuts

