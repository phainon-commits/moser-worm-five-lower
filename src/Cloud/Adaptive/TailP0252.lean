import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0252
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := []
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 252) (commonBoxes (DirectRoute.table tailAdaptiveView 252) 252 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 252 :=
  signed_part checked (nil_sound tailAdaptiveView)
end FifthStrict.CloudAdaptive.TailP0252
