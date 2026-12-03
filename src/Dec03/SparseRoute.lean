import Dec03.SemanticRoute
open MoserWorm WormCoverage WormCoverage.Historical.Later
namespace FifthStrict.SparseRoute
open SemanticRoute
abbrev Key := TerminalCutArea.Key

/-- Read the earlier box on a changed four-part key, otherwise inherit the later box. -/
def overlay (changed later : Ledger) : Ledger := fun k => (changed k).orElse fun _ => later k

theorem overlay_carries {changed later : Ledger} (h : Carries changed later) :
    Carries (overlay changed later) later := by
  rintro p w ⟨k,b,read,inside⟩
  cases found : changed k with
  | none => exact .inr ⟨k,b,by simpa [overlay,found] using read,inside⟩
  | some c =>
    have he : c=b := by simpa [overlay,found] using read
    subst c
    exact h p w ⟨k,b,found,inside⟩

/-- Keep both ledgers intact when identities have been renumbered between historical stages. -/
def tagged (extra : Bool) (k : Key) : Key := (2*k.1+(if extra then 1 else 0),k.2)
def untag (k : Key) : Key := (k.1/2,k.2)
def unionLedger (later added : Ledger) : Ledger := fun k =>
  if k.1%2=0 then later (untag k) else added (untag k)

theorem tag_lookup (later added : Ledger) (side : Bool) (k : Key) :
    unionLedger later added (tagged side k) = (if side then added k else later k) := by
  cases k with
  | mk p q =>
    cases side <;> simp [unionLedger,tagged,untag,Nat.mul_add_mod_self_left,Nat.add_div]
    all_goals congr 2 <;> omega

theorem union_member {later added : Ledger} (p : Placement) :
    member (nativeCoord p) (unionLedger later added) ↔
      member (nativeCoord p) later ∨ member (nativeCoord p) added := by
  constructor
  · rintro ⟨k,b,atK,hit⟩
    by_cases side : k.1%2=0
    · exact .inl ⟨untag k,b,by simpa [unionLedger,side] using atK,hit⟩
    · exact .inr ⟨untag k,b,by simpa [unionLedger,side] using atK,hit⟩
  · rintro (⟨k,b,atK,hit⟩ | ⟨k,b,atK,hit⟩)
    · exact ⟨tagged false k,b,by simpa [tag_lookup] using atK,hit⟩
    · exact ⟨tagged true k,b,by simpa [tag_lookup] using atK,hit⟩

theorem union_carries {added later : Ledger} (h : Carries added later) :
    Carries (unionLedger later added) later := by
  intro p w input
  rcases (union_member p).mp input with old|new
  · exact .inr old
  · exact h p w new

theorem rows_carry {read : Nat → Option WormCoverage.TerminalCuts.FrozenRow} {n : Nat}
    {later : Ledger} (each : ∀ i row, read i = some row → Enters later row.box) :
    Carries (TerminalCutArea.indexedLedger read n) later := by
  rintro p w ⟨k,b,found,inside⟩
  obtain ⟨i,row,hr,_,rfl⟩ := TerminalCutArea.exact_key found
  exact each i row hr p w inside

#print axioms overlay_carries
#print axioms union_carries
#print axioms rows_carry
end FifthStrict.SparseRoute
