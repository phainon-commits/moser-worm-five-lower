import Dec03.SemanticRoute
import Cloud.Geometry.Group00
import Cloud.Geometry.Group01
import Cloud.Geometry.Group02
import Cloud.Geometry.Group03
import Cloud.Geometry.Group04
import Cloud.Geometry.Group05
import Cloud.Geometry.Group06
import Cloud.Geometry.Group07
import Cloud.Geometry.Group08
import Cloud.Geometry.Group09
import Cloud.Geometry.Group10
import Cloud.Geometry.Group11
import Cloud.Geometry.Group12
import Cloud.Geometry.Group13
import Cloud.Geometry.Group14
import Cloud.Geometry.Group15
import Cloud.Geometry.Group16
import Cloud.Geometry.Group17
import Cloud.Geometry.Group18
import Cloud.Geometry.Group19
import Cloud.Geometry.Group20
import Cloud.Geometry.Group21
import Cloud.Geometry.Group22
import Cloud.Geometry.Group23
import Cloud.Geometry.Group24
import Cloud.Geometry.Group25
import Cloud.Geometry.Group26
import Cloud.Geometry.Group27
import Cloud.Geometry.Group28
import Cloud.Geometry.Group29
import Cloud.Geometry.Group30
import Cloud.Geometry.Group31
import Cloud.Geometry.Group32
import Cloud.Geometry.Group33
import Cloud.Geometry.Group34
import Cloud.Geometry.Group35
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.GlobalData WormCoverage.Historical.Later
namespace FifthStrict.CloudGeometry
theorem geometry (h : OpenCuts) : TerminalCutArea.Registry.RemainingGeometry := by
  apply remaining_of_good
  change Good (Group00.group ++ (Group01.group ++ (Group02.group ++ (Group03.group ++ (Group04.group ++ (Group05.group ++ (Group06.group ++ (Group07.group ++ (Group08.group ++ (Group09.group ++ (Group10.group ++ (Group11.group ++ (Group12.group ++ (Group13.group ++ (Group14.group ++ (Group15.group ++ (Group16.group ++ (Group17.group ++ (Group18.group ++ (Group19.group ++ (Group20.group ++ (Group21.group ++ (Group22.group ++ (Group23.group ++ (Group24.group ++ (Group25.group ++ (Group26.group ++ (Group27.group ++ (Group28.group ++ (Group29.group ++ (Group30.group ++ (Group31.group ++ (Group32.group ++ (Group33.group ++ (Group34.group ++ (Group35.group ++ ([])))))))))))))))))))))))))))))))))))))
  exact (join_blocks (Group00.ok h) (join_blocks (Group01.ok h) (join_blocks (Group02.ok h) (join_blocks (Group03.ok h) (join_blocks (Group04.ok h) (join_blocks (Group05.ok h) (join_blocks (Group06.ok h) (join_blocks (Group07.ok h) (join_blocks (Group08.ok h) (join_blocks (Group09.ok h) (join_blocks (Group10.ok h) (join_blocks (Group11.ok h) (join_blocks (Group12.ok h) (join_blocks (Group13.ok h) (join_blocks (Group14.ok h) (join_blocks (Group15.ok h) (join_blocks (Group16.ok h) (join_blocks (Group17.ok h) (join_blocks (Group18.ok h) (join_blocks (Group19.ok h) (join_blocks (Group20.ok h) (join_blocks (Group21.ok h) (join_blocks (Group22.ok h) (join_blocks (Group23.ok h) (join_blocks (Group24.ok h) (join_blocks (Group25.ok h) (join_blocks (Group26.ok h) (join_blocks (Group27.ok h) (join_blocks (Group28.ok h) (join_blocks (Group29.ok h) (join_blocks (Group30.ok h) (join_blocks (Group31.ok h) (join_blocks (Group32.ok h) (join_blocks (Group33.ok h) (join_blocks (Group34.ok h) (join_blocks (Group35.ok h) no_blocks))))))))))))))))))))))))))))))))))))

theorem gap (start : Ledger)
    (roots : ∀ (g j : Nat) (row : Row) (b : Box), Partition.partGroups[g]? = some row →
      row.cuts[j]? = some b → ¬SemanticRoute.Known b → SemanticRoute.Enters start b)
    (chain : SemanticRoute.Carries start TerminalCutArea.Registry.frozen) (h : OpenCuts) :
    U4 - Tight.tight ≤ mu5 - mu4 :=
  SemanticRoute.global_gap start roots chain (geometry h)
#print axioms gap

theorem closed_geometry : TerminalCutArea.Registry.RemainingGeometry := geometry ⟨⟩

theorem gap_of_routes (start : Ledger)
    (roots : ∀ (g j : Nat) (row : Row) (b : Box), Partition.partGroups[g]? = some row →
      row.cuts[j]? = some b → ¬SemanticRoute.Known b → SemanticRoute.Enters start b)
    (chain : SemanticRoute.Carries start TerminalCutArea.Registry.frozen) :
    U4 - Tight.tight ≤ mu5 - mu4 :=
  SemanticRoute.global_gap start roots chain closed_geometry
#print axioms closed_geometry
#print axioms gap_of_routes
end FifthStrict.CloudGeometry
