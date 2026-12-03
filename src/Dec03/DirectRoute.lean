import Dec03.EfficientHigh
import Dec03.SignedRegions
open MoserWorm WormCoverage WormCoverage.GlobalData
open WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.DirectRoute

inductive Plan where
  | area (r : FullHigh.Rule)
  | known (index : Nat)
  | land (key : Endpoint.Key)
  | split (axis : Nat) (l r : Plan)

def valid (ledger : Ledger) (known : List Box) : Plan → Box → Bool
  | .area rule,b => EfficientHigh.check rule b
  | .known j,b => decide (known[j]? = some b)
  | .land k,b => decide (ledger k = some b)
  | .split a l r,b =>
    let pair := closedChildren b a
    valid ledger known l pair.1 && valid ledger known r pair.2

theorem transfer (ledger : Ledger) (known : List Box) (signed : Endpoint.AllClear known)
    (t : Plan) (b : Box) (ok : valid ledger known t b = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ member (nativeCoord p) ledger := by
  induction t generalizing b with
  | area r =>
    exact .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq r b).symm.trans ok) hit)
  | known j =>
    have found : known[j]? = some b := of_decide_eq_true ok
    exact .inl (signed _ (List.mem_of_getElem? found) _ _ hit)
  | land k =>
    exact .inr ⟨k,b,of_decide_eq_true ok,hit⟩
  | split a l r il ir =>
    obtain ⟨lOK,rOK⟩ := Bool.and_eq_true_iff.mp ok
    rcases closedChildren_cover (nativeCoord p) b a hit with left|right
    · exact il _ lOK left
    · exact ir _ rOK right

def table (v : Snapshot) (part : Nat) : Endpoint.Table :=
  Endpoint.seedTable (atoms v) part (((v.shardRows[part]?).getD "").splitOn "|")

def shardLedger (v : Snapshot) (part : Nat) (k : Endpoint.Key) : Option Box :=
  if k.1 = part then Endpoint.lookup (table v part) k else none

theorem scoped_hit (v : Snapshot) (part : Nat) (k : Endpoint.Key) (b : Box)
    (h : shardLedger v part k = some b) : v.lookup k = some b := by
  by_cases own : k.1=part
  · subst part
    unfold shardLedger at h
    rw [if_pos rfl] at h
    unfold table at h
    rw [Endpoint.seedTable_lookup] at h
    unfold Snapshot.lookup
    convert h using 2
    funext txt
    cases e : rowIn (atoms v) k.1 txt with
    | none => rfl
    | some pair =>
      obtain ⟨j,z⟩ := pair
      by_cases equal : j = k <;> simp [equal]
  · simp [shardLedger,own] at h

theorem to_snapshot (v : Snapshot) (part : Nat) (known : List Box) (signed : Endpoint.AllClear known)
    (t : Plan) (b : Box) (ok : valid (shardLedger v part) known t b = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ v.has (nativeCoord p) := by
  rcases transfer _ _ signed t b ok p w hit with bad | ⟨k,c,h,m⟩
  · exact .inl bad
  · exact .inr ⟨k,c,scoped_hit v part k c h,m⟩

def RootPass (known : List Box) (v : Snapshot) (group slot : Nat) (b : Box) : Prop :=
  ∃ t : Plan, valid (shardLedger v (32*group+slot)) known t b = true

theorem roots_transport (v : Snapshot) (known : List Box) (signed : Endpoint.AllClear known)
    (proofs : ∀ g j row b, Partition.partGroups[g]? = some row → row.cuts[j]? = some b →
      RootPass known v g j b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Partition.inPart (nativeCoord p)) :
    U4 < normArea5 p w ∨ v.has (nativeCoord p) := by
  obtain ⟨row,listed,j,b,found,hit⟩ := inside
  obtain ⟨g,atGroup⟩ := List.getElem?_of_mem listed
  obtain ⟨t,ok⟩ := proofs g j row b atGroup found
  exact to_snapshot v _ known signed t b ok p w hit
#print axioms transfer
#print axioms roots_transport
end FifthStrict.DirectRoute
