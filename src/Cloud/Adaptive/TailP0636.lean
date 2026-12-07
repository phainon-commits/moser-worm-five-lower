import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0636B000
import Cloud.Adaptive.TailP0636B001
import Cloud.Adaptive.TailP0636B002

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0636
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0636B000.rows ++ (inputs TailP0636B001.rows ++ (inputs TailP0636B002.rows ++ ([])))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 636) (commonBoxes (DirectRoute.table tailAdaptiveView 636) 636 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 636 :=
  signed_part checked (append_sound (TailP0636B000.sound) (append_sound (TailP0636B001.sound) (append_sound (TailP0636B002.sound) (nil_sound tailAdaptiveView))))
end FifthStrict.CloudAdaptive.TailP0636
