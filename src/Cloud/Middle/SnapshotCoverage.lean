import Dec03.DirectRoute

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict

namespace FifthStrict.CloudMiddle

def decodedPart (view : Snapshot) (part : Nat) : List (Later.SourceId × Box) :=
  (((view.shardRows[part]?).getD "").splitOn "|").filterMap (rowIn (atoms view) part)

theorem source_mem {view : Snapshot} {id : Later.SourceId} {b : Box}
    (hit : view.lookup id = some b) : (id,b) ∈ decodedPart view id.1 := by
  unfold Snapshot.lookup at hit
  obtain ⟨line, inTape, caseHit⟩ := List.exists_of_findSome?_eq_some hit
  unfold decodedPart
  apply List.mem_filterMap.mpr
  refine ⟨line,inTape,?_⟩
  cases reading : rowIn (atoms view) id.1 line with
  | none => simp [reading] at caseHit
  | some pair =>
    obtain ⟨k,c⟩ := pair
    by_cases same : k = id
    · have eq : c = b := by simpa [reading,same] using caseHit
      simpa [same,eq] using reading
    · simp [reading,same] at caseHit

theorem part_lt {view : Snapshot} {id : Later.SourceId} {b : Box}
    (hit : view.lookup id = some b) : id.1 < view.shardRows.size := by
  by_contra! outside
  have miss : view.shardRows[id.1]? = none := Array.getElem?_eq_none outside
  have mem := source_mem hit
  rw [decodedPart,miss] at mem
  have ep : "".splitOn "|" = [""] := by native_decide
  have ec : "".splitOn "," = [""] := by native_decide
  simp [ep, ec, rowIn] at mem

end FifthStrict.CloudMiddle


