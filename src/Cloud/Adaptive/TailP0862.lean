import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0862B000
import Cloud.Adaptive.TailP0862B001
import Cloud.Adaptive.TailP0862B002
import Cloud.Adaptive.TailP0862B003

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0862
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0862B000.rows ++ (inputs TailP0862B001.rows ++ (inputs TailP0862B002.rows ++ (inputs TailP0862B003.rows ++ ([]))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 862) (commonBoxes (DirectRoute.table tailAdaptiveView 862) 862 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 862 :=
  signed_part checked (append_sound (TailP0862B000.sound) (append_sound (TailP0862B001.sound) (append_sound (TailP0862B002.sound) (append_sound (TailP0862B003.sound) (nil_sound tailAdaptiveView)))))
end FifthStrict.CloudAdaptive.TailP0862
