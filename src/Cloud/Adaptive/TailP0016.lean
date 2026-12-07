import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0016B000
import Cloud.Adaptive.TailP0016B001
import Cloud.Adaptive.TailP0016B002
import Cloud.Adaptive.TailP0016B003
import Cloud.Adaptive.TailP0016B004
import Cloud.Adaptive.TailP0016B005
import Cloud.Adaptive.TailP0016B006
import Cloud.Adaptive.TailP0016B007
import Cloud.Adaptive.TailP0016B008
import Cloud.Adaptive.TailP0016B009
import Cloud.Adaptive.TailP0016B010

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0016
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0016B000.rows ++ (inputs TailP0016B001.rows ++ (inputs TailP0016B002.rows ++ (inputs TailP0016B003.rows ++ (inputs TailP0016B004.rows ++ (inputs TailP0016B005.rows ++ (inputs TailP0016B006.rows ++ (inputs TailP0016B007.rows ++ (inputs TailP0016B008.rows ++ (inputs TailP0016B009.rows ++ (inputs TailP0016B010.rows ++ ([])))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 16) (commonBoxes (DirectRoute.table tailAdaptiveView 16) 16 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 16 :=
  signed_part checked (append_sound (TailP0016B000.sound) (append_sound (TailP0016B001.sound) (append_sound (TailP0016B002.sound) (append_sound (TailP0016B003.sound) (append_sound (TailP0016B004.sound) (append_sound (TailP0016B005.sound) (append_sound (TailP0016B006.sound) (append_sound (TailP0016B007.sound) (append_sound (TailP0016B008.sound) (append_sound (TailP0016B009.sound) (append_sound (TailP0016B010.sound) (nil_sound tailAdaptiveView))))))))))))
end FifthStrict.CloudAdaptive.TailP0016
