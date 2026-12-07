import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0081B000
import Cloud.Adaptive.TailP0081B001
import Cloud.Adaptive.TailP0081B002
import Cloud.Adaptive.TailP0081B003
import Cloud.Adaptive.TailP0081B004
import Cloud.Adaptive.TailP0081B005
import Cloud.Adaptive.TailP0081B006
import Cloud.Adaptive.TailP0081B007
import Cloud.Adaptive.TailP0081B008
import Cloud.Adaptive.TailP0081B009

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0081
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0081B000.rows ++ (inputs TailP0081B001.rows ++ (inputs TailP0081B002.rows ++ (inputs TailP0081B003.rows ++ (inputs TailP0081B004.rows ++ (inputs TailP0081B005.rows ++ (inputs TailP0081B006.rows ++ (inputs TailP0081B007.rows ++ (inputs TailP0081B008.rows ++ (inputs TailP0081B009.rows ++ ([]))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 81) (commonBoxes (DirectRoute.table tailAdaptiveView 81) 81 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 81 :=
  signed_part checked (append_sound (TailP0081B000.sound) (append_sound (TailP0081B001.sound) (append_sound (TailP0081B002.sound) (append_sound (TailP0081B003.sound) (append_sound (TailP0081B004.sound) (append_sound (TailP0081B005.sound) (append_sound (TailP0081B006.sound) (append_sound (TailP0081B007.sound) (append_sound (TailP0081B008.sound) (append_sound (TailP0081B009.sound) (nil_sound tailAdaptiveView)))))))))))
end FifthStrict.CloudAdaptive.TailP0081
