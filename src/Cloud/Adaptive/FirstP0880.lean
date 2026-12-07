import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0880B000
import Cloud.Adaptive.FirstP0880B001
import Cloud.Adaptive.FirstP0880B002
import Cloud.Adaptive.FirstP0880B003
import Cloud.Adaptive.FirstP0880B004
import Cloud.Adaptive.FirstP0880B005
import Cloud.Adaptive.FirstP0880B006
import Cloud.Adaptive.FirstP0880B007
import Cloud.Adaptive.FirstP0880B008
import Cloud.Adaptive.FirstP0880B009
import Cloud.Adaptive.FirstP0880B010
import Cloud.Adaptive.FirstP0880B011
import Cloud.Adaptive.FirstP0880B012
import Cloud.Adaptive.FirstP0880B013
import Cloud.Adaptive.FirstP0880B014
import Cloud.Adaptive.FirstP0880B015
import Cloud.Adaptive.FirstP0880B016
import Cloud.Adaptive.FirstP0880B017
import Cloud.Adaptive.FirstP0880B018
import Cloud.Adaptive.FirstP0880B019
import Cloud.Adaptive.FirstP0880B020
import Cloud.Adaptive.FirstP0880B021
import Cloud.Adaptive.FirstP0880B022

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0880
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0880B000.rows ++ (inputs FirstP0880B001.rows ++ (inputs FirstP0880B002.rows ++ (inputs FirstP0880B003.rows ++ (inputs FirstP0880B004.rows ++ (inputs FirstP0880B005.rows ++ (inputs FirstP0880B006.rows ++ (inputs FirstP0880B007.rows ++ (inputs FirstP0880B008.rows ++ (inputs FirstP0880B009.rows ++ (inputs FirstP0880B010.rows ++ (inputs FirstP0880B011.rows ++ (inputs FirstP0880B012.rows ++ (inputs FirstP0880B013.rows ++ (inputs FirstP0880B014.rows ++ (inputs FirstP0880B015.rows ++ (inputs FirstP0880B016.rows ++ (inputs FirstP0880B017.rows ++ (inputs FirstP0880B018.rows ++ (inputs FirstP0880B019.rows ++ (inputs FirstP0880B020.rows ++ (inputs FirstP0880B021.rows ++ (inputs FirstP0880B022.rows ++ ([])))))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 880) (commonBoxes (DirectRoute.table firstAdaptiveView 880) 880 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 880 :=
  signed_part checked (append_sound (FirstP0880B000.sound) (append_sound (FirstP0880B001.sound) (append_sound (FirstP0880B002.sound) (append_sound (FirstP0880B003.sound) (append_sound (FirstP0880B004.sound) (append_sound (FirstP0880B005.sound) (append_sound (FirstP0880B006.sound) (append_sound (FirstP0880B007.sound) (append_sound (FirstP0880B008.sound) (append_sound (FirstP0880B009.sound) (append_sound (FirstP0880B010.sound) (append_sound (FirstP0880B011.sound) (append_sound (FirstP0880B012.sound) (append_sound (FirstP0880B013.sound) (append_sound (FirstP0880B014.sound) (append_sound (FirstP0880B015.sound) (append_sound (FirstP0880B016.sound) (append_sound (FirstP0880B017.sound) (append_sound (FirstP0880B018.sound) (append_sound (FirstP0880B019.sound) (append_sound (FirstP0880B020.sound) (append_sound (FirstP0880B021.sound) (append_sound (FirstP0880B022.sound) (nil_sound firstAdaptiveView))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstP0880
