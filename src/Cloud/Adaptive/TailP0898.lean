import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0898B000
import Cloud.Adaptive.TailP0898B001
import Cloud.Adaptive.TailP0898B002
import Cloud.Adaptive.TailP0898B003
import Cloud.Adaptive.TailP0898B004
import Cloud.Adaptive.TailP0898B005
import Cloud.Adaptive.TailP0898B006
import Cloud.Adaptive.TailP0898B007
import Cloud.Adaptive.TailP0898B008
import Cloud.Adaptive.TailP0898B009
import Cloud.Adaptive.TailP0898B010

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0898
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0898B000.rows ++ (inputs TailP0898B001.rows ++ (inputs TailP0898B002.rows ++ (inputs TailP0898B003.rows ++ (inputs TailP0898B004.rows ++ (inputs TailP0898B005.rows ++ (inputs TailP0898B006.rows ++ (inputs TailP0898B007.rows ++ (inputs TailP0898B008.rows ++ (inputs TailP0898B009.rows ++ (inputs TailP0898B010.rows ++ ([])))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 898) (commonBoxes (DirectRoute.table tailAdaptiveView 898) 898 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 898 :=
  signed_part checked (append_sound (TailP0898B000.sound) (append_sound (TailP0898B001.sound) (append_sound (TailP0898B002.sound) (append_sound (TailP0898B003.sound) (append_sound (TailP0898B004.sound) (append_sound (TailP0898B005.sound) (append_sound (TailP0898B006.sound) (append_sound (TailP0898B007.sound) (append_sound (TailP0898B008.sound) (append_sound (TailP0898B009.sound) (append_sound (TailP0898B010.sound) (nil_sound tailAdaptiveView))))))))))))
end FifthStrict.CloudAdaptive.TailP0898
