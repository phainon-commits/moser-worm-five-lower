import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0227B000

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0227
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0227B000.rows ++ []
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 227) (commonBoxes (DirectRoute.table tailAdaptiveView 227) 227 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 227 :=
  signed_part checked (append_sound (TailP0227B000.sound) (nil_sound tailAdaptiveView))
end FifthStrict.CloudAdaptive.TailP0227
