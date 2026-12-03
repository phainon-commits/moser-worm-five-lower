import Dec03.SemanticRoute
import Coverage.Historical.Snapshots.hybridView
import Cloud.Entry.Landing.Group00
import Cloud.Entry.Landing.Group01
import Cloud.Entry.Landing.Group02
import Cloud.Entry.Landing.Group03
import Cloud.Entry.Landing.Group04
import Cloud.Entry.Landing.Group05
import Cloud.Entry.Landing.Group06
import Cloud.Entry.Landing.Group07
import Cloud.Entry.Landing.Group08
import Cloud.Entry.Landing.Group09
import Cloud.Entry.Landing.Group10
import Cloud.Entry.Landing.Group11
import Cloud.Entry.Landing.Group12
import Cloud.Entry.Landing.Group13
import Cloud.Entry.Landing.Group14
import Cloud.Entry.Landing.Group15
import Cloud.Entry.Landing.Group16
import Cloud.Entry.Landing.Group17
import Cloud.Entry.Landing.Group18
import Cloud.Entry.Landing.Group19
import Cloud.Entry.Landing.Group20
import Cloud.Entry.Landing.Group21
import Cloud.Entry.Landing.Group22
import Cloud.Entry.Landing.Group23
import Cloud.Entry.Landing.Group24
import Cloud.Entry.Landing.Group25
import Cloud.Entry.Landing.Group26
import Cloud.Entry.Landing.Group27
import Cloud.Entry.Landing.Group28
import Cloud.Entry.Landing.Group29
import Cloud.Entry.Landing.Group30
import Cloud.Entry.Landing.Group31

open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry

def landKeys (part : Nat) : List (Nat × Nat × Nat) :=
  match part/32 with
  | 0 => landGroup00 (part%32)
  | 1 => landGroup01 (part%32)
  | 2 => landGroup02 (part%32)
  | 3 => landGroup03 (part%32)
  | 4 => landGroup04 (part%32)
  | 5 => landGroup05 (part%32)
  | 6 => landGroup06 (part%32)
  | 7 => landGroup07 (part%32)
  | 8 => landGroup08 (part%32)
  | 9 => landGroup09 (part%32)
  | 10 => landGroup10 (part%32)
  | 11 => landGroup11 (part%32)
  | 12 => landGroup12 (part%32)
  | 13 => landGroup13 (part%32)
  | 14 => landGroup14 (part%32)
  | 15 => landGroup15 (part%32)
  | 16 => landGroup16 (part%32)
  | 17 => landGroup17 (part%32)
  | 18 => landGroup18 (part%32)
  | 19 => landGroup19 (part%32)
  | 20 => landGroup20 (part%32)
  | 21 => landGroup21 (part%32)
  | 22 => landGroup22 (part%32)
  | 23 => landGroup23 (part%32)
  | 24 => landGroup24 (part%32)
  | 25 => landGroup25 (part%32)
  | 26 => landGroup26 (part%32)
  | 27 => landGroup27 (part%32)
  | 28 => landGroup28 (part%32)
  | 29 => landGroup29 (part%32)
  | 30 => landGroup30 (part%32)
  | 31 => landGroup31 (part%32)
  | _ => []

def reachableHybrid (k : WormCoverage.Historical.Later.SourceId) : Option Box :=
  if k.2 ∈ landKeys k.1 then hybridView.lookup k else none

theorem reachableHybrid_lookup {k : WormCoverage.Historical.Later.SourceId} {b : Box}
    (hit : reachableHybrid k = some b) : k.2 ∈ landKeys k.1 ∧ hybridView.lookup k = some b := by
  by_cases listed : k.2 ∈ landKeys k.1
  · exact ⟨listed, by simpa [reachableHybrid, listed] using hit⟩
  · simp [reachableHybrid, listed] at hit

def reachableShard (part : Nat) (k : WormCoverage.Historical.Later.SourceId) : Option Box :=
  if k.2 ∈ landKeys k.1 then DirectRoute.shardLedger hybridView part k else none

theorem reachable_scoped {part : Nat} {k : WormCoverage.Historical.Later.SourceId} {b : Box}
    (hit : reachableShard part k = some b) : reachableHybrid k = some b := by
  by_cases listed : k.2 ∈ landKeys k.1
  · have inShard : DirectRoute.shardLedger hybridView part k = some b := by
      simpa [reachableShard, listed] using hit
    simpa [reachableHybrid, listed] using DirectRoute.scoped_hit hybridView part k b inShard
  · simp [reachableShard, listed] at hit

end FifthStrict.CloudEntry
