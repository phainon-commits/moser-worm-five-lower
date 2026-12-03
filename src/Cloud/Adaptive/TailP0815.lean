import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0815B000

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0815
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0815B000.rows ++ []
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 815) (commonBoxes (DirectRoute.table tailAdaptiveView 815) 815 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 815 :=
  signed_part checked (append_sound (TailP0815B000.sound) (nil_sound tailAdaptiveView))
end FifthStrict.CloudAdaptive.TailP0815
