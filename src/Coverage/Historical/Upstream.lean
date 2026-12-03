import Coverage.Historical.Bridge

namespace WormCoverage.Historical.Upstream

def rowWires (bank : Array String) (part leaf : Nat) : Option (List String) :=
  let table := (bank[part]?).getD ""
  (table.splitOn "|").findSome? fun row =>
    match row.splitOn ":" with
    | [ordinal,wires] =>
      if ordinal.toNat? == some leaf then some (wires.splitOn ",") else none
    | _ => none

def wireAt (bank : Array String) (part leaf slot : Nat) : String :=
  (rowWires bank part leaf |>.getD [])[slot]?.getD "h"

def stageTree (bank : Array String) (part leaf slot : Nat) : Tree :=
  conservativeTree (wireAt bank part leaf slot)

def Kept (bank : Array String) (part leaf slot : Nat)
    (root : Box) (point : Nat → ℝ) : Prop :=
  ∃ localId b kind, At (stageTree bank part leaf slot) root 0 localId b kind ∧
    kind ≠ .highCut ∧ inBox nativeReal point 0 b

theorem replay_conservative_tree (bank : Array String) (part leaf slot : Nat)
    (root : Box) (point : Nat → ℝ) (inside : inBox nativeReal point 0 root)
    (excluded : Prop)
    (area : ∀ i b, At (stageTree bank part leaf slot) root 0 i b .highCut →
      inBox nativeReal point 0 b → excluded) :
    excluded ∨ Kept bank part leaf slot root point := by
  obtain ⟨i,b,k,h,m⟩ := (stageTree bank part leaf slot).covers point root 0 inside
  by_cases high : k = .highCut
  · subst k
    exact .inl (area i b h m)
  · exact .inr ⟨i,b,k,h,high,m⟩

theorem from_exact_candidate (bank : Array String) (point : Nat → ℝ)
    (candidate : HistoricalExactCandidate point) (excluded : Prop)
    (semantics : ∀ p leaf sourceKind b, OnArchive p → p.at leaf b sourceKind →
      ExactAllowed sourceKind → ∀ i c,
      At (stageTree bank p.id leaf 0) b 0 i c .highCut →
      inBox nativeReal point 0 c → excluded) :
    excluded ∨ ∃ p leaf b kind,
      OnArchive p ∧ p.at leaf b kind ∧ ExactAllowed kind ∧ Kept bank p.id leaf 0 b point := by
  obtain ⟨p,leaf,b,kind,archive,row,allowed,inside⟩ := candidate
  rcases replay_conservative_tree bank p.id leaf 0 b point inside excluded
      (semantics p leaf kind b archive row allowed) with ruled | remains
  · exact .inl ruled
  · exact .inr ⟨p,leaf,b,kind,archive,row,allowed,remains⟩

#print axioms replay_conservative_tree
#print axioms from_exact_candidate
end WormCoverage.Historical.Upstream
