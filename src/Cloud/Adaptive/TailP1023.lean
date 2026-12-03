import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP1023B000

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP1023
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP1023B000.rows ++ []
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 1023) (commonBoxes (DirectRoute.table tailAdaptiveView 1023) 1023 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 1023 :=
  signed_part checked (append_sound (TailP1023B000.sound) (nil_sound tailAdaptiveView))
end FifthStrict.CloudAdaptive.TailP1023
