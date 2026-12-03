import Coverage.SegmentedData.FrozenReal
open WormCoverage WormCoverage.GlobalData
namespace FifthStrict.Endpoint

inductive Chunks (α : Type) where
  | leaf (block : List α)
  | join (a b : Chunks α)

def Chunks.rows {α} : Chunks α → List α
  | .leaf block => block
  | .join a b => a.rows ++ b.rows

def Chunks.pick {α} (tree : Chunks α) (path : List Bool) (i : Nat) : Option α :=
  match tree,path with
  | .leaf block,[] => block[i]?
  | .join a _,false::rest => a.pick rest i
  | .join _ b,true::rest => b.pick rest i
  | _,_ => none

theorem Chunks.pick_mem {α} (t : Chunks α) (path : List Bool) (i : Nat) (r : α)
    (h : t.pick path i = some r) : r ∈ t.rows := by
  induction t generalizing path with
  | leaf block =>
    cases path with
    | nil => exact List.mem_of_getElem? h
    | cons x xs => cases h
  | join a b ha hb =>
    cases path with
    | nil => cases h
    | cons bit rest =>
      cases bit
      · exact List.mem_append_left _ (ha rest h)
      · exact List.mem_append_right _ (hb rest h)
end FifthStrict.Endpoint

