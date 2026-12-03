import Cloud.Middle.SnapshotCoverage
import Dec03.SemanticRoute
import Coverage.Historical.Snapshots.stationaryView
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0

abbrev Reaches := SemanticRoute.Enters frozen

abbrev decode (part : Nat) : List (WormCoverage.Historical.Later.SourceId × Box) :=
  CloudMiddle.decodedPart stationaryView part

theorem decoded {k : WormCoverage.Historical.Later.SourceId} {b : Box} (h : stationaryView.lookup k = some b) :
    (k,b) ∈ decode k.1 := CloudMiddle.source_mem h

theorem part_bound {k : WormCoverage.Historical.Later.SourceId} {b : Box} (h : stationaryView.lookup k = some b) :
    k.1 < 1024 := by
  have complete : stationaryView.shardRows.size = 1024 := by decide +kernel
  simpa only [complete] using CloudMiddle.part_lt h

def Good (xs : List (WormCoverage.Historical.Later.SourceId × Box)) : Prop :=
  ∀ row ∈ xs, Reaches row.2

theorem goodNil : Good [] := by simp [Good]
theorem goodCons (row : WormCoverage.Historical.Later.SourceId × Box) (rows : List (WormCoverage.Historical.Later.SourceId × Box))
    (h : Reaches row.2) (tail : Good rows) : Good (row :: rows) := by
  intro a found
  rcases List.mem_cons.mp found with eq | next
  · subst a
    exact h
  · exact tail a next

theorem goodAppend {xs ys : List (WormCoverage.Historical.Later.SourceId × Box)} (a : Good xs) (b : Good ys) :
    Good (xs ++ ys) := by
  intro row h
  rcases List.mem_append.mp h with l | r
  · exact a row l
  · exact b row r

theorem land (a b : Box) (k : WormCoverage.Historical.Later.SourceId) (target : frozen k = some b)
    (includes : contained a b = true) : Reaches a := by
  intro p w inside
  exact .inr ⟨k,b,target,DirectRoute.widen includes inside⟩

theorem geometry (r : FullHigh.Rule) (b : Box) (ok : EfficientHigh.check r b = true) :
    Reaches b :=
  SemanticRoute.closed_root (fun _ _ hit => FullHigh.rule_strict _ _ _ _
    ((EfficientHigh.check_eq r b).symm.trans ok) hit)

theorem fork (a b c : Box) (axis : Nat) (m : Int) (s : split a axis m = some (b,c))
    (l : Reaches b) (r : Reaches c) : Reaches a := by
  intro p w inside
  exact (split_sound nativeReal (nativeCoord p) le_total 0 a axis m b c s inside).elim
    (l p w) (r p w)
end FifthStrict.CloudLate
