import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0122
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := []
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 122) (commonBoxes (DirectRoute.table tailAdaptiveView 122) 122 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 122 :=
  signed_part checked (nil_sound tailAdaptiveView)
end FifthStrict.CloudAdaptive.TailP0122
