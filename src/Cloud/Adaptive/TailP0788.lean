import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0788B000

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0788
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0788B000.rows ++ []
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 788) (commonBoxes (DirectRoute.table tailAdaptiveView 788) 788 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 788 :=
  signed_part checked (append_sound (TailP0788B000.sound) (nil_sound tailAdaptiveView))
end FifthStrict.CloudAdaptive.TailP0788
