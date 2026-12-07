import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0671B000
import Cloud.Adaptive.TailP0671B001
import Cloud.Adaptive.TailP0671B002

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0671
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0671B000.rows ++ (inputs TailP0671B001.rows ++ (inputs TailP0671B002.rows ++ ([])))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 671) (commonBoxes (DirectRoute.table tailAdaptiveView 671) 671 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 671 :=
  signed_part checked (append_sound (TailP0671B000.sound) (append_sound (TailP0671B001.sound) (append_sound (TailP0671B002.sound) (nil_sound tailAdaptiveView))))
end FifthStrict.CloudAdaptive.TailP0671
