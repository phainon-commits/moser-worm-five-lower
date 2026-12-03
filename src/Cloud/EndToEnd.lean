import Cloud.Adaptive.FirstRoute
import Cloud.Adaptive.TailRoute
import Cloud.Entry.Roots
import Cloud.Geometry.Gap
import Cloud.LateUnion.Remainder
import Cloud.Middle.HybridToNativeAll
import Cloud.Middle.NativeToFifthAll
import Cloud.Middle.TailToMixedAll
import Cloud.Route.Crop.HashHistoricalAll
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudEndToEnd
open SemanticRoute

theorem toStationary : Carries CloudEntry.reachableHybrid stationaryView.lookup :=
  compose CloudMiddle.HybridToNativeAll.carries
    (compose CloudMiddle.NativeToFifthAll.carries
      (compose CloudAdaptive.FirstRoute.sound
        (compose CloudAdaptive.TailRoute.sound
          (compose CloudMiddle.TailToMixedAll.carries CloudRoute.Crop.HashHistoricalAll.carries))))

theorem gap : U4 - Tight.tight ≤ mu5 - mu4 :=
  CloudGeometry.gap_of_routes CloudEntry.reachableHybrid CloudEntry.actualRootsRestricted
    (compose toStationary CloudLateUnion.route)

end FifthStrict.CloudEndToEnd
