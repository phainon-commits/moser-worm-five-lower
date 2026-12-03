import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0926B000

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0926
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0926B000.rows ++ []
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 926) (commonBoxes (DirectRoute.table tailAdaptiveView 926) 926 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 926 :=
  signed_part checked (append_sound (TailP0926B000.sound) (nil_sound tailAdaptiveView))
end FifthStrict.CloudAdaptive.TailP0926
