import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0143B000
import Cloud.Adaptive.TailP0143B001
import Cloud.Adaptive.TailP0143B002
import Cloud.Adaptive.TailP0143B003

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0143
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0143B000.rows ++ (inputs TailP0143B001.rows ++ (inputs TailP0143B002.rows ++ (inputs TailP0143B003.rows ++ ([]))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 143) (commonBoxes (DirectRoute.table tailAdaptiveView 143) 143 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 143 :=
  signed_part checked (append_sound (TailP0143B000.sound) (append_sound (TailP0143B001.sound) (append_sound (TailP0143B002.sound) (append_sound (TailP0143B003.sound) (nil_sound tailAdaptiveView)))))
end FifthStrict.CloudAdaptive.TailP0143
