import Dec03.DirectRoute
import Std.Data.HashSet.Lemmas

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

def checkLandedPart (src dst : Snapshot) (part : Nat)
    (rows : Array (Later.SourceId × Later.SourceId × Box)) : Bool :=
  let mSrc := DirectRoute.table src part
  let mDst := DirectRoute.table dst part
  rows.all fun r =>
    decide (r.1.1 = part ∧ Endpoint.lookup mSrc r.1 = some r.2.2 ∧
            r.2.1.1 = part ∧ Endpoint.lookup mDst r.2.1 = some r.2.2)

theorem landed_of_checkPart (src dst : Snapshot) (part : Nat)
    (rows : Array (Later.SourceId × Later.SourceId × Box))
    (ok : checkLandedPart src dst part rows = true) :
    ∀ i : Fin rows.size,
      src.lookup rows[i].1 = some rows[i].2.2 ∧
      dst.lookup rows[i].2.1 = some rows[i].2.2 := by
  intro i
  have h := (Array.all_eq_true_iff_forall_mem.mp ok) rows[i] (Array.getElem_mem i.isLt)
  obtain ⟨h1, hs, h2, hd⟩ := of_decide_eq_true h
  refine ⟨?_, ?_⟩
  · have hsh : DirectRoute.shardLedger src part rows[i].1 = some rows[i].2.2 := by
      unfold DirectRoute.shardLedger
      rw [if_pos h1]
      exact hs
    exact DirectRoute.scoped_hit src part _ _ hsh
  · have hsh : DirectRoute.shardLedger dst part rows[i].2.1 = some rows[i].2.2 := by
      unfold DirectRoute.shardLedger
      rw [if_pos h2]
      exact hd
    exact DirectRoute.scoped_hit dst part _ _ hsh

def checkLookupPart (view : Snapshot) (part : Nat)
    (queries : List (Later.SourceId × Box)) : Bool :=
  let m := DirectRoute.table view part
  queries.all fun q => decide (q.1.1 = part ∧ Endpoint.lookup m q.1 = some q.2)

theorem lookup_of_checkPart {view : Snapshot} {part : Nat}
    {queries : List (Later.SourceId × Box)}
    (ok : checkLookupPart view part queries = true) (i : Nat)
    {k : Later.SourceId} {b : Box} (hi : queries[i]? = some (k, b)) :
    view.lookup k = some b := by
  obtain ⟨hp, hl⟩ := of_decide_eq_true ((List.all_eq_true.mp ok) (k, b) (List.mem_of_getElem? hi))
  have hsh : DirectRoute.shardLedger view part k = some b := by
    unfold DirectRoute.shardLedger
    rw [if_pos hp]
    exact hl
  exact DirectRoute.scoped_hit view part k b hsh

def checkRules (rows : List (FullHigh.Rule × Box)) : Bool :=
  rows.all fun r => EfficientHigh.check r.1 r.2

theorem rule_of_checkRules {rows : List (FullHigh.Rule × Box)}
    (ok : checkRules rows = true) (i : Nat) {r : FullHigh.Rule} {b : Box}
    (hi : rows[i]? = some (r, b)) : EfficientHigh.check r b = true :=
  (List.all_eq_true.mp ok) (r, b) (List.mem_of_getElem? hi)

def fastKeysIn (ks : List (Nat × Nat × Nat)) (rows : List (Later.SourceId × Box)) : Bool :=
  let present := Std.HashSet.ofList (rows.map fun r => r.1.2)
  ks.all present.contains

theorem keysIn_of_fast {ks : List (Nat × Nat × Nat)} {rows : List (Later.SourceId × Box)}
    (ok : fastKeysIn ks rows = true) {k : Nat × Nat × Nat} (hk : k ∈ ks) :
    k ∈ rows.map (fun r => r.1.2) := by
  have good := (List.all_eq_true.mp ok) k hk
  simpa [Std.HashSet.contains_ofList] using good

def fastSourceComplete (view : Snapshot) (part : Nat)
    (rejected : List (Later.SourceId × Box))
    (landed : Array (Later.SourceId × Later.SourceId × Box)) : Bool :=
  let rejSet := Std.HashSet.ofList rejected
  let landSet := Std.HashSet.ofList (landed.toList.map fun y => (y.1, y.2.2))
  (decodedPart view part).all fun x => rejSet.contains x || landSet.contains x

theorem sourceComplete_of_fast {view : Snapshot} {part : Nat}
    {rejected : List (Later.SourceId × Box)}
    {landed : Array (Later.SourceId × Later.SourceId × Box)}
    (ok : fastSourceComplete view part rejected landed = true)
    {x : Later.SourceId × Box} (hx : x ∈ decodedPart view part) :
    x ∈ rejected ∨ ∃ y : Fin landed.size, x = (landed[y].1, landed[y].2.2) := by
  have h := (List.all_eq_true.mp ok) x hx
  rcases Bool.or_eq_true_iff.mp h with hr | hl
  · exact .inl (by simpa [Std.HashSet.contains_ofList] using hr)
  · have hmem : x ∈ landed.toList.map fun y => (y.1, y.2.2) := by
      simpa [Std.HashSet.contains_ofList] using hl
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hy)
    exact .inr ⟨⟨i, hi⟩, hyx.symm⟩

opaque parseLanded (s : String) : Array (Later.SourceId × Later.SourceId × Box) :=
  let rec go (toks : List String) (acc : Array (Later.SourceId × Later.SourceId × Box)) :
      Array (Later.SourceId × Later.SourceId × Box) :=
    match toks with
    | a1::b1::c1::d1::a2::b2::c2::d2::x0::y0::x1::y1::x2::y2::x3::y3::x4::y4::x5::y5::x6::y6::x7::y7::x8::y8::rest =>
      let e : Later.SourceId × Later.SourceId × Box :=
        ((a1.toNat!, b1.toNat!, c1.toNat!, d1.toNat!),
         (a2.toNat!, b2.toNat!, c2.toNat!, d2.toNat!),
         [(x0.toInt!, y0.toInt!), (x1.toInt!, y1.toInt!), (x2.toInt!, y2.toInt!),
          (x3.toInt!, y3.toInt!), (x4.toInt!, y4.toInt!), (x5.toInt!, y5.toInt!),
          (x6.toInt!, y6.toInt!), (x7.toInt!, y7.toInt!), (x8.toInt!, y8.toInt!)])
      go rest (acc.push e)
    | _ => acc
  if s.isEmpty then #[] else go (s.splitOn ",") #[]

end FifthStrict.CloudMiddle


