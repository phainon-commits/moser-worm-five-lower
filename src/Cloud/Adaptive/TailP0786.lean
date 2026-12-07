import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0786B000
import Cloud.Adaptive.TailP0786B001
import Cloud.Adaptive.TailP0786B002
import Cloud.Adaptive.TailP0786B003
import Cloud.Adaptive.TailP0786B004
import Cloud.Adaptive.TailP0786B005

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0786
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0786B000.rows ++ (inputs TailP0786B001.rows ++ (inputs TailP0786B002.rows ++ (inputs TailP0786B003.rows ++ (inputs TailP0786B004.rows ++ (inputs TailP0786B005.rows ++ ([]))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 786) (commonBoxes (DirectRoute.table tailAdaptiveView 786) 786 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 786 :=
  signed_part checked (append_sound (TailP0786B000.sound) (append_sound (TailP0786B001.sound) (append_sound (TailP0786B002.sound) (append_sound (TailP0786B003.sound) (append_sound (TailP0786B004.sound) (append_sound (TailP0786B005.sound) (nil_sound tailAdaptiveView)))))))
end FifthStrict.CloudAdaptive.TailP0786
