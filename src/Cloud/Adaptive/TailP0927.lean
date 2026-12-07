import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0927B000
import Cloud.Adaptive.TailP0927B001
import Cloud.Adaptive.TailP0927B002
import Cloud.Adaptive.TailP0927B003

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0927
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0927B000.rows ++ (inputs TailP0927B001.rows ++ (inputs TailP0927B002.rows ++ (inputs TailP0927B003.rows ++ ([]))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 927) (commonBoxes (DirectRoute.table tailAdaptiveView 927) 927 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 927 :=
  signed_part checked (append_sound (TailP0927B000.sound) (append_sound (TailP0927B001.sound) (append_sound (TailP0927B002.sound) (append_sound (TailP0927B003.sound) (nil_sound tailAdaptiveView)))))
end FifthStrict.CloudAdaptive.TailP0927
