import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0364B000
import Cloud.Adaptive.TailP0364B001
import Cloud.Adaptive.TailP0364B002
import Cloud.Adaptive.TailP0364B003
import Cloud.Adaptive.TailP0364B004
import Cloud.Adaptive.TailP0364B005

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0364
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0364B000.rows ++ (inputs TailP0364B001.rows ++ (inputs TailP0364B002.rows ++ (inputs TailP0364B003.rows ++ (inputs TailP0364B004.rows ++ (inputs TailP0364B005.rows ++ ([]))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 364) (commonBoxes (DirectRoute.table tailAdaptiveView 364) 364 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 364 :=
  signed_part checked (append_sound (TailP0364B000.sound) (append_sound (TailP0364B001.sound) (append_sound (TailP0364B002.sound) (append_sound (TailP0364B003.sound) (append_sound (TailP0364B004.sound) (append_sound (TailP0364B005.sound) (nil_sound tailAdaptiveView)))))))
end FifthStrict.CloudAdaptive.TailP0364
