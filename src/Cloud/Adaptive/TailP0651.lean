import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0651B000
import Cloud.Adaptive.TailP0651B001
import Cloud.Adaptive.TailP0651B002
import Cloud.Adaptive.TailP0651B003

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0651
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0651B000.rows ++ (inputs TailP0651B001.rows ++ (inputs TailP0651B002.rows ++ (inputs TailP0651B003.rows ++ ([]))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 651) (commonBoxes (DirectRoute.table tailAdaptiveView 651) 651 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 651 :=
  signed_part checked (append_sound (TailP0651B000.sound) (append_sound (TailP0651B001.sound) (append_sound (TailP0651B002.sound) (append_sound (TailP0651B003.sound) (nil_sound tailAdaptiveView)))))
end FifthStrict.CloudAdaptive.TailP0651
