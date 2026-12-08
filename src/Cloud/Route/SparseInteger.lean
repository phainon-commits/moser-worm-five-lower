import Dec03.SparseRoute
import CropIntegerSnapshot
import Std.Data.HashMap.Lemmas
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.SparseInteger
open FifthStrict.SemanticRoute
open FifthStrict.SparseRoute
abbrev Entry := CropIntegerSnapshot.Entry
abbrev tab := CropIntegerSnapshot.ledger

theorem lookup_mem (rows : List Entry) (k : Endpoint.Key) (b : Box)
    (h : tab rows k = some b) : (k,b) ∈ rows := by
  induction rows with
  | nil => simp [tab, CropIntegerSnapshot.ledger] at h
  | cons e rest ih =>
    rcases e with ⟨j,z⟩
    by_cases same : j = k
    · subst j
      have hz : z = b := by simpa [tab, CropIntegerSnapshot.ledger, List.findSome?_cons] using h
      subst z
      exact List.mem_cons_self
    · have hr : tab rest k = some b := by
        simpa [tab, CropIntegerSnapshot.ledger, List.findSome?_cons, same] using h
      exact List.mem_cons_of_mem _ (ih hr)

theorem checked_subset (rows : List Entry) (dest : Ledger)
    (ok : rows.all (fun e => decide (dest e.1 = some e.2)) = true) :
    ∀ k b, tab rows k = some b → dest k = some b := by
  intro k b found
  have mem := lookup_mem rows k b found
  have pass := (List.all_eq_true.mp ok) (k,b) mem
  exact of_decide_eq_true pass

theorem empty_carries (dest : Ledger) : Carries (tab []) dest := by
  rintro p w ⟨k,b,h,_⟩
  simp [tab, CropIntegerSnapshot.ledger] at h

theorem append_carries (a b : List Entry) (dest : Ledger)
    (ha : Carries (tab a) dest) (hb : Carries (tab b) dest) :
    Carries (tab (a ++ b)) dest := by
  rintro p w ⟨k,z,found,inside⟩
  have split : (tab a k).orElse (fun _ => tab b k) = some z := by
    simpa [tab, CropIntegerSnapshot.ledger, List.findSome?_append] using found
  cases hit : tab a k with
  | none =>
    apply hb p w
    exact ⟨k,z,by simpa [hit] using split,inside⟩
  | some q =>
    have same : q = z := by simpa [hit] using split
    subst q
    exact ha p w ⟨k,z,hit,inside⟩

theorem sub_carries (src changed dest : Ledger)
    (included : ∀ k b, src k = some b → overlay changed dest k = some b)
    (step : Carries changed dest) : Carries src dest := by
  rintro p w ⟨k,b,found,inside⟩
  exact overlay_carries step p w ⟨k,b,included k b found,inside⟩

def entryMap (rows : List Entry) : Std.HashMap Endpoint.Key Box :=
  rows.foldr (fun e acc => acc.insert e.1 e.2) {}

theorem entryMap_getElem? (rows : List Entry) (k : Endpoint.Key) :
    (entryMap rows)[k]? = tab rows k := by
  induction rows with
  | nil => simp [entryMap, tab, CropIntegerSnapshot.ledger]
  | cons e rest ih =>
    rcases e with ⟨j, z⟩
    by_cases hk : j = k
    · subst j
      simp [entryMap, tab, CropIntegerSnapshot.ledger]
    · simpa [entryMap, tab, CropIntegerSnapshot.ledger, List.findSome?_cons, hk, Std.HashMap.getElem?_insert] using ih

def fastOverlaySubset (src changed target : List Entry) : Bool :=
  let cm := entryMap changed
  let tm := entryMap target
  src.all fun e => decide ((cm[e.1]?.orElse fun _ => tm[e.1]?) = some e.2)

theorem checked_overlay_fast (src changed target : List Entry)
    (ok : fastOverlaySubset src changed target = true) :
    ∀ k b, tab src k = some b → overlay (tab changed) (tab target) k = some b := by
  intro k b found
  have mem := lookup_mem src k b found
  have pass := of_decide_eq_true ((List.all_eq_true.mp ok) (k, b) mem)
  simpa [overlay, entryMap_getElem?] using pass

def fastDirectSubset (src target : List Entry) : Bool :=
  let tm := entryMap target
  src.all fun e => decide (tm[e.1]? = some e.2)

theorem checked_direct_fast (src target : List Entry)
    (ok : fastDirectSubset src target = true) :
    ∀ k b, tab src k = some b → tab target k = some b := by
  intro k b found
  have mem := lookup_mem src k b found
  have pass := of_decide_eq_true ((List.all_eq_true.mp ok) (k, b) mem)
  simpa [entryMap_getElem?] using pass

def fastBatchLookup (target queries : List Entry) : Bool :=
  let tm := entryMap target
  queries.all fun e => decide (tm[e.1]? = some e.2)

theorem lookup_of_fastBatch {target queries : List Entry}
    (ok : fastBatchLookup target queries = true) (i : Nat) {k : Endpoint.Key} {b : Box}
    (hi : queries[i]? = some (k, b)) : tab target k = some b := by
  have pass := of_decide_eq_true ((List.all_eq_true.mp ok) (k, b) (List.mem_of_getElem? hi))
  simpa [entryMap_getElem?] using pass
end FifthStrict.CloudRoute.SparseInteger
