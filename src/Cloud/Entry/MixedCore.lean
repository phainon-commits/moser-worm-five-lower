import Cloud.Entry.LandingKeys
import Std.Data.HashSet.Lemmas
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry

theorem checked (part : Nat) (b : Box) (d : DirectRoute.IntegerPacket)
    (ok : DirectRoute.integerCheck (reachableShard part)
      DirectRoute.actualPins d b = true) : SemanticRoute.Enters reachableHybrid b := by
  intro p w inside
  rcases DirectRoute.integer_sound _ _ DirectRoute.actualPins_ok d b ok p w inside with h | ⟨k,c,h,mem⟩
  · exact .inl h
  · exact .inr ⟨k,c,reachable_scoped h,mem⟩

theorem join (b l r : Box) (axis : Nat) (eq : closedChildren b axis = (l,r))
    (left : SemanticRoute.Enters reachableHybrid l)
    (right : SemanticRoute.Enters reachableHybrid r) : SemanticRoute.Enters reachableHybrid b := by
  intro p w h
  have openC := closedChildren_cover (nativeCoord p) b axis h
  rw [eq] at openC
  exact openC.elim (left p w) (right p w)

def fastReachableShard (part : Nat) : Ledger :=
  let m := DirectRoute.table hybridView part
  let ks := Std.HashSet.ofList (landKeys part)
  fun k => if k.1 = part && ks.contains k.2 then Endpoint.lookup m k else none

theorem fastReachable_scoped {part : Nat} {k : WormCoverage.Historical.Later.SourceId} {b : Box}
    (hit : fastReachableShard part k = some b) : reachableHybrid k = some b := by
  unfold fastReachableShard at hit
  split at hit
  next cond =>
    obtain ⟨hp, hk⟩ := Bool.and_eq_true_iff.mp cond
    have hp' : k.1 = part := of_decide_eq_true hp
    have hk' : k.2 ∈ landKeys k.1 := by
      rw [hp']
      simpa [Std.HashSet.contains_ofList] using hk
    have hshard : DirectRoute.shardLedger hybridView part k = some b := by
      unfold DirectRoute.shardLedger
      rw [if_pos hp']
      exact hit
    have hlook := DirectRoute.scoped_hit hybridView part k b hshard
    simp [reachableHybrid, hk', hlook]
  next => cases hit

def fastBatchCheck (part : Nat) (rows : List (Box × DirectRoute.IntegerPacket)) : Bool :=
  let ledger := fastReachableShard part
  rows.all fun r => DirectRoute.integerCheck ledger DirectRoute.actualPins r.2 r.1

theorem checked_of_batch {part : Nat} {rows : List (Box × DirectRoute.IntegerPacket)}
    (ok : fastBatchCheck part rows = true) (i : Nat)
    {b : Box} {d : DirectRoute.IntegerPacket} (hi : rows[i]? = some (b, d)) :
    SemanticRoute.Enters reachableHybrid b := by
  have h := (List.all_eq_true.mp ok) (b, d) (List.mem_of_getElem? hi)
  intro p w inside
  rcases DirectRoute.integer_sound _ _ DirectRoute.actualPins_ok d b h p w inside with hi' | ⟨k, c, hc, mem⟩
  · exact .inl hi'
  · exact .inr ⟨k, c, fastReachable_scoped hc, mem⟩
end FifthStrict.CloudEntry
