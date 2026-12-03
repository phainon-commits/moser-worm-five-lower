import Cloud.Middle.SnapshotCoverage
import Dec03.IntegerPackets
import Dec03.SemanticRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive

abbrev K := Endpoint.Key
abbrev Goes (s : Snapshot) (b : Box) := SemanticRoute.Enters s.lookup b
def Sound (s : Snapshot) (bs : List Box) : Prop := ∀ b ∈ bs, Goes s b

theorem nil_sound (s : Snapshot) : Sound s [] := by simp [Sound]
theorem append_sound {s : Snapshot} {a b : List Box} (ha : Sound s a) (hb : Sound s b) :
    Sound s (a ++ b) := fun z h => (List.mem_append.mp h).elim (ha z) (hb z)

def localLookup (m : Endpoint.Table) (part : Nat) (k : K) : Option Box :=
  if k.1 = part then Endpoint.lookup m k else none

def AllLinked (s : Snapshot) (q : Ledger) : Prop := ∀ k b, q k = some b → s.lookup k = some b

theorem part_link (s : Snapshot) (part : Nat) :
    AllLinked s (localLookup (DirectRoute.table s part) part) :=
  fun k b h => DirectRoute.scoped_hit s part k b h

abbrev Row := Box × DirectRoute.IntegerPacket
def inputs (rs : List Row) := rs.map Prod.fst
def batchCheck (q : Ledger) (rs : List Row) : Bool :=
  rs.all fun r => DirectRoute.integerCheck q [] r.2 r.1

theorem checked_batch {q : Ledger} {s : Snapshot} {rs : List Row}
    (links : AllLinked s q) (ok : batchCheck q rs = true) : Sound s (inputs rs) := by
  rintro b hb p w inside
  obtain ⟨⟨c,pk⟩,mem,eq⟩ := List.mem_map.mp hb
  change c = b at eq
  subst b
  have h := (List.all_eq_true.mp ok) _ mem
  rcases DirectRoute.integer_sound q [] (by simp [Endpoint.AllClear]) pk c h p w inside with hi | ⟨k,z,hz,hit⟩
  · exact .inl hi
  · exact .inr ⟨k,z,links k z hz,hit⟩

def commonBoxes (m : Endpoint.Table) (part : Nat) : List Box :=
  m.toList.filterMap fun e => if e.1.1 = part then e.2 else none

theorem common_sound (s : Snapshot) (part : Nat) :
    Sound s (commonBoxes (DirectRoute.table s part) part) := by
  rintro b memberB p w inside
  obtain ⟨⟨k,v⟩,mem,hit⟩ := List.mem_filterMap.mp memberB
  change (if k.1 = part then v else none) = some b at hit
  split at hit
  next owns =>
    subst v
    have get := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem
    have eq : DirectRoute.shardLedger s part k = some b := by
      simp [DirectRoute.shardLedger,owns,Endpoint.lookup,get]
    exact .inr ⟨k,b,DirectRoute.scoped_hit s part k b eq,inside⟩
  next => contradiction

theorem lookup_table (s : Snapshot) (k : K) :
    Endpoint.lookup (DirectRoute.table s k.1) k = s.lookup k := by
  unfold DirectRoute.table
  rw [Endpoint.seedTable_lookup]
  unfold Snapshot.lookup
  congr 1

def partOK (src dst : Snapshot) (part : Nat) :=
  ∀ (k : K) (b : Box), k.1 = part → src.lookup k = some b → Goes dst b

theorem signed_part {src dst : Snapshot} {part : Nat} {extra : List Box}
    (checks : Endpoint.boxesCheck (DirectRoute.table src part)
      (commonBoxes (DirectRoute.table dst part) part ++ extra) = true)
    (signed : Sound dst extra) : partOK src dst part := by
  rintro k b rfl found
  have loc := Endpoint.matched _ _ checks k b ((lookup_table src k).trans found)
  exact (List.mem_append.mp loc).elim (common_sound dst k.1 b) (signed b)

def Good (src dst : Snapshot) (ids : List Nat) : Prop := ∀ i ∈ ids, partOK src dst i
theorem good_nil (s t : Snapshot) : Good s t [] := by simp [Good]
theorem good_cons {s t : Snapshot} {i : Nat} {xs : List Nat} (h : partOK s t i) (hs : Good s t xs) :
    Good s t (i::xs) := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact h
  · exact hs j tail
theorem good_append {s t : Snapshot} {a b : List Nat} (ha : Good s t a) (hb : Good s t b) :
    Good s t (a++b) := fun j h => (List.mem_append.mp h).elim (ha j) (hb j)

theorem all_parts {s t : Snapshot} (ids : List Nat) (all : Good s t ids)
    (complete : ids = List.range s.shardRows.size) : SemanticRoute.Carries s.lookup t.lookup := by
  rintro p w ⟨k,b,found,inside⟩
  exact all k.1 (complete ▸ List.mem_range.mpr (CloudMiddle.part_lt found)) k b rfl found p w inside
end FifthStrict.CloudAdaptive
