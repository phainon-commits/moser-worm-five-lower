import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0398B000
import Cloud.Adaptive.TailP0398B001
import Cloud.Adaptive.TailP0398B002
import Cloud.Adaptive.TailP0398B003
import Cloud.Adaptive.TailP0398B004
import Cloud.Adaptive.TailP0398B005
import Cloud.Adaptive.TailP0398B006
import Cloud.Adaptive.TailP0398B007
import Cloud.Adaptive.TailP0398B008
import Cloud.Adaptive.TailP0398B009
import Cloud.Adaptive.TailP0398B010

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0398
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0398B000.rows ++ (inputs TailP0398B001.rows ++ (inputs TailP0398B002.rows ++ (inputs TailP0398B003.rows ++ (inputs TailP0398B004.rows ++ (inputs TailP0398B005.rows ++ (inputs TailP0398B006.rows ++ (inputs TailP0398B007.rows ++ (inputs TailP0398B008.rows ++ (inputs TailP0398B009.rows ++ (inputs TailP0398B010.rows ++ ([])))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 398) (commonBoxes (DirectRoute.table tailAdaptiveView 398) 398 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 398 :=
  signed_part checked (append_sound (TailP0398B000.sound) (append_sound (TailP0398B001.sound) (append_sound (TailP0398B002.sound) (append_sound (TailP0398B003.sound) (append_sound (TailP0398B004.sound) (append_sound (TailP0398B005.sound) (append_sound (TailP0398B006.sound) (append_sound (TailP0398B007.sound) (append_sound (TailP0398B008.sound) (append_sound (TailP0398B009.sound) (append_sound (TailP0398B010.sound) (nil_sound tailAdaptiveView))))))))))))
end FifthStrict.CloudAdaptive.TailP0398
