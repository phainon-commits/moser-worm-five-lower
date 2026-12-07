import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0882B000
import Cloud.Adaptive.TailP0882B001
import Cloud.Adaptive.TailP0882B002
import Cloud.Adaptive.TailP0882B003
import Cloud.Adaptive.TailP0882B004
import Cloud.Adaptive.TailP0882B005
import Cloud.Adaptive.TailP0882B006
import Cloud.Adaptive.TailP0882B007
import Cloud.Adaptive.TailP0882B008
import Cloud.Adaptive.TailP0882B009

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0882
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0882B000.rows ++ (inputs TailP0882B001.rows ++ (inputs TailP0882B002.rows ++ (inputs TailP0882B003.rows ++ (inputs TailP0882B004.rows ++ (inputs TailP0882B005.rows ++ (inputs TailP0882B006.rows ++ (inputs TailP0882B007.rows ++ (inputs TailP0882B008.rows ++ (inputs TailP0882B009.rows ++ ([]))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 882) (commonBoxes (DirectRoute.table tailAdaptiveView 882) 882 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 882 :=
  signed_part checked (append_sound (TailP0882B000.sound) (append_sound (TailP0882B001.sound) (append_sound (TailP0882B002.sound) (append_sound (TailP0882B003.sound) (append_sound (TailP0882B004.sound) (append_sound (TailP0882B005.sound) (append_sound (TailP0882B006.sound) (append_sound (TailP0882B007.sound) (append_sound (TailP0882B008.sound) (append_sound (TailP0882B009.sound) (nil_sound tailAdaptiveView)))))))))))
end FifthStrict.CloudAdaptive.TailP0882
