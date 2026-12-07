import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0609B000
import Cloud.Adaptive.FirstP0609B001
import Cloud.Adaptive.FirstP0609B002
import Cloud.Adaptive.FirstP0609B003
import Cloud.Adaptive.FirstP0609B004

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0609
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0609B000.rows ++ (inputs FirstP0609B001.rows ++ (inputs FirstP0609B002.rows ++ (inputs FirstP0609B003.rows ++ (inputs FirstP0609B004.rows ++ ([])))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 609) (commonBoxes (DirectRoute.table firstAdaptiveView 609) 609 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 609 :=
  signed_part checked (append_sound (FirstP0609B000.sound) (append_sound (FirstP0609B001.sound) (append_sound (FirstP0609B002.sound) (append_sound (FirstP0609B003.sound) (append_sound (FirstP0609B004.sound) (nil_sound firstAdaptiveView))))))
end FifthStrict.CloudAdaptive.FirstP0609
