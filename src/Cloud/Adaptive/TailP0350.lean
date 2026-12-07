import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0350B000
import Cloud.Adaptive.TailP0350B001
import Cloud.Adaptive.TailP0350B002
import Cloud.Adaptive.TailP0350B003
import Cloud.Adaptive.TailP0350B004
import Cloud.Adaptive.TailP0350B005

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0350
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0350B000.rows ++ (inputs TailP0350B001.rows ++ (inputs TailP0350B002.rows ++ (inputs TailP0350B003.rows ++ (inputs TailP0350B004.rows ++ (inputs TailP0350B005.rows ++ ([]))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 350) (commonBoxes (DirectRoute.table tailAdaptiveView 350) 350 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 350 :=
  signed_part checked (append_sound (TailP0350B000.sound) (append_sound (TailP0350B001.sound) (append_sound (TailP0350B002.sound) (append_sound (TailP0350B003.sound) (append_sound (TailP0350B004.sound) (append_sound (TailP0350B005.sound) (nil_sound tailAdaptiveView)))))))
end FifthStrict.CloudAdaptive.TailP0350
