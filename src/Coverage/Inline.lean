import Coverage.Core

namespace WormCoverage

inductive InlineCover where
  | discharge (proofBox : Box)
  | branch (axis : Nat) (coord : Int) (left right : InlineCover)

def InlineCover.valid (b : Box) : InlineCover → Bool
  | .discharge c => contained b c
  | .branch i x l r =>
    match split b i x with
    | some (a,z) => l.valid a && r.valid z
    | none => false

def InlineCover.proofBoxes : InlineCover → List Box
  | .discharge c => [c]
  | .branch _ _ l r => l.proofBoxes ++ r.proofBoxes

theorem InlineCover.sound {α : Type} [LE α] (cast : Int → α)
    (mono : ∀ {x y}, x ≤ y → cast x ≤ cast y)
    (trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z)
    (total : ∀ (x y : α), x ≤ y ∨ y ≤ x)
    (point : Nat → α) (b : Box) (t : InlineCover)
    (valid : t.valid b = true) (mem : inBox cast point 0 b) :
    ∃ c ∈ t.proofBoxes, inBox cast point 0 c := by
  induction t generalizing b with
  | discharge c =>
    exact ⟨c, List.Mem.head _, contained_sound cast mono trans point 0 b c valid mem⟩
  | branch i x l r il ir =>
    cases eq : split b i x with
    | none => simp [InlineCover.valid,eq] at valid
    | some bs =>
      obtain ⟨a,z⟩ := bs
      simp [InlineCover.valid,eq] at valid
      rcases split_sound cast point total 0 b i x a z eq mem with hl | hr
      · rcases il a valid.1 hl with ⟨c,cl,p⟩
        exact ⟨c, List.mem_append_left _ cl, p⟩
      · rcases ir z valid.2 hr with ⟨c,cr,p⟩
        exact ⟨c, List.mem_append_right _ cr, p⟩

structure InlineRow where
  source : Box
  tree : InlineCover

def validInlineRows (data : List InlineRow) : Bool :=
  data.all (fun r => r.tree.valid r.source)

theorem validInlineRows_sound {α : Type} [LE α] (cast : Int → α)
    (mono : ∀ {x y}, x ≤ y → cast x ≤ cast y)
    (trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z)
    (total : ∀ (x y : α), x ≤ y ∨ y ≤ x)
    (point : Nat → α) (excluded : Prop) (rows : List InlineRow)
    (valid : validInlineRows rows = true)
    (discharged : ∀ row ∈ rows, ∀ c ∈ row.tree.proofBoxes, inBox cast point 0 c → excluded)
    (row : InlineRow) (listed : row ∈ rows) (mem : inBox cast point 0 row.source) :
    excluded := by
  rcases row.tree.sound cast mono trans total point row.source
      ((List.all_eq_true.mp valid) row listed) mem with ⟨c,hc,hp⟩
  exact discharged row listed c hc hp

end WormCoverage
