import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0390B000

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0390
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0390B000.rows ++ []
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 390) (commonBoxes (DirectRoute.table tailAdaptiveView 390) 390 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 390 :=
  signed_part checked (append_sound (TailP0390B000.sound) (nil_sound tailAdaptiveView))
end FifthStrict.CloudAdaptive.TailP0390
