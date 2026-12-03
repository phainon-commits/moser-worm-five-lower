import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0112B000

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0112
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0112B000.rows ++ []
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 112) (commonBoxes (DirectRoute.table tailAdaptiveView 112) 112 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 112 :=
  signed_part checked (append_sound (TailP0112B000.sound) (nil_sound tailAdaptiveView))
end FifthStrict.CloudAdaptive.TailP0112
