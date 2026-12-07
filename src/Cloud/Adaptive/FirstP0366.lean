import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0366B000
import Cloud.Adaptive.FirstP0366B001
import Cloud.Adaptive.FirstP0366B002
import Cloud.Adaptive.FirstP0366B003
import Cloud.Adaptive.FirstP0366B004
import Cloud.Adaptive.FirstP0366B005
import Cloud.Adaptive.FirstP0366B006
import Cloud.Adaptive.FirstP0366B007
import Cloud.Adaptive.FirstP0366B008

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0366
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0366B000.rows ++ (inputs FirstP0366B001.rows ++ (inputs FirstP0366B002.rows ++ (inputs FirstP0366B003.rows ++ (inputs FirstP0366B004.rows ++ (inputs FirstP0366B005.rows ++ (inputs FirstP0366B006.rows ++ (inputs FirstP0366B007.rows ++ (inputs FirstP0366B008.rows ++ ([])))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 366) (commonBoxes (DirectRoute.table firstAdaptiveView 366) 366 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 366 :=
  signed_part checked (append_sound (FirstP0366B000.sound) (append_sound (FirstP0366B001.sound) (append_sound (FirstP0366B002.sound) (append_sound (FirstP0366B003.sound) (append_sound (FirstP0366B004.sound) (append_sound (FirstP0366B005.sound) (append_sound (FirstP0366B006.sound) (append_sound (FirstP0366B007.sound) (append_sound (FirstP0366B008.sound) (nil_sound firstAdaptiveView))))))))))
end FifthStrict.CloudAdaptive.FirstP0366
