import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0602
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := []
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 602) (commonBoxes (DirectRoute.table tailAdaptiveView 602) 602 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 602 :=
  signed_part checked (nil_sound tailAdaptiveView)
end FifthStrict.CloudAdaptive.TailP0602
