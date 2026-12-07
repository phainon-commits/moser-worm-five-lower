import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0590B000
import Cloud.Adaptive.TailP0590B001
import Cloud.Adaptive.TailP0590B002
import Cloud.Adaptive.TailP0590B003
import Cloud.Adaptive.TailP0590B004
import Cloud.Adaptive.TailP0590B005

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0590
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0590B000.rows ++ (inputs TailP0590B001.rows ++ (inputs TailP0590B002.rows ++ (inputs TailP0590B003.rows ++ (inputs TailP0590B004.rows ++ (inputs TailP0590B005.rows ++ ([]))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 590) (commonBoxes (DirectRoute.table tailAdaptiveView 590) 590 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 590 :=
  signed_part checked (append_sound (TailP0590B000.sound) (append_sound (TailP0590B001.sound) (append_sound (TailP0590B002.sound) (append_sound (TailP0590B003.sound) (append_sound (TailP0590B004.sound) (append_sound (TailP0590B005.sound) (nil_sound tailAdaptiveView)))))))
end FifthStrict.CloudAdaptive.TailP0590
