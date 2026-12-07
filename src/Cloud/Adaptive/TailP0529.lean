import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0529B000
import Cloud.Adaptive.TailP0529B001
import Cloud.Adaptive.TailP0529B002
import Cloud.Adaptive.TailP0529B003
import Cloud.Adaptive.TailP0529B004
import Cloud.Adaptive.TailP0529B005
import Cloud.Adaptive.TailP0529B006
import Cloud.Adaptive.TailP0529B007
import Cloud.Adaptive.TailP0529B008
import Cloud.Adaptive.TailP0529B009
import Cloud.Adaptive.TailP0529B010

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0529
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0529B000.rows ++ (inputs TailP0529B001.rows ++ (inputs TailP0529B002.rows ++ (inputs TailP0529B003.rows ++ (inputs TailP0529B004.rows ++ (inputs TailP0529B005.rows ++ (inputs TailP0529B006.rows ++ (inputs TailP0529B007.rows ++ (inputs TailP0529B008.rows ++ (inputs TailP0529B009.rows ++ (inputs TailP0529B010.rows ++ ([])))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 529) (commonBoxes (DirectRoute.table tailAdaptiveView 529) 529 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 529 :=
  signed_part checked (append_sound (TailP0529B000.sound) (append_sound (TailP0529B001.sound) (append_sound (TailP0529B002.sound) (append_sound (TailP0529B003.sound) (append_sound (TailP0529B004.sound) (append_sound (TailP0529B005.sound) (append_sound (TailP0529B006.sound) (append_sound (TailP0529B007.sound) (append_sound (TailP0529B008.sound) (append_sound (TailP0529B009.sound) (append_sound (TailP0529B010.sound) (nil_sound tailAdaptiveView))))))))))))
end FifthStrict.CloudAdaptive.TailP0529
