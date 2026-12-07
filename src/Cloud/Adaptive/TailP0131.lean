import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0131B000
import Cloud.Adaptive.TailP0131B001
import Cloud.Adaptive.TailP0131B002
import Cloud.Adaptive.TailP0131B003
import Cloud.Adaptive.TailP0131B004
import Cloud.Adaptive.TailP0131B005

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0131
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0131B000.rows ++ (inputs TailP0131B001.rows ++ (inputs TailP0131B002.rows ++ (inputs TailP0131B003.rows ++ (inputs TailP0131B004.rows ++ (inputs TailP0131B005.rows ++ ([]))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 131) (commonBoxes (DirectRoute.table tailAdaptiveView 131) 131 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 131 :=
  signed_part checked (append_sound (TailP0131B000.sound) (append_sound (TailP0131B001.sound) (append_sound (TailP0131B002.sound) (append_sound (TailP0131B003.sound) (append_sound (TailP0131B004.sound) (append_sound (TailP0131B005.sound) (nil_sound tailAdaptiveView)))))))
end FifthStrict.CloudAdaptive.TailP0131
