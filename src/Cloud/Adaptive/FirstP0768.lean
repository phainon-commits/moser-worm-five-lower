import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Cloud.Adaptive.FirstP0768B000
import Cloud.Adaptive.FirstP0768B001
import Cloud.Adaptive.FirstP0768B002
import Cloud.Adaptive.FirstP0768B003
import Cloud.Adaptive.FirstP0768B004
import Cloud.Adaptive.FirstP0768B005
import Cloud.Adaptive.FirstP0768B006
import Cloud.Adaptive.FirstP0768B007
import Cloud.Adaptive.FirstP0768B008
import Cloud.Adaptive.FirstP0768B009
import Cloud.Adaptive.FirstP0768B010
import Cloud.Adaptive.FirstP0768B011
import Cloud.Adaptive.FirstP0768B012
import Cloud.Adaptive.FirstP0768B013
import Cloud.Adaptive.FirstP0768B014
import Cloud.Adaptive.FirstP0768B015
import Cloud.Adaptive.FirstP0768B016
import Cloud.Adaptive.FirstP0768B017
import Cloud.Adaptive.FirstP0768B018
import Cloud.Adaptive.FirstP0768B019
import Cloud.Adaptive.FirstP0768B020
import Cloud.Adaptive.FirstP0768B021
import Cloud.Adaptive.FirstP0768B022
import Cloud.Adaptive.FirstP0768B023
import Cloud.Adaptive.FirstP0768B024
import Cloud.Adaptive.FirstP0768B025
import Cloud.Adaptive.FirstP0768B026
import Cloud.Adaptive.FirstP0768B027
import Cloud.Adaptive.FirstP0768B028
import Cloud.Adaptive.FirstP0768B029
import Cloud.Adaptive.FirstP0768B030
import Cloud.Adaptive.FirstP0768B031
import Cloud.Adaptive.FirstP0768B032
import Cloud.Adaptive.FirstP0768B033
import Cloud.Adaptive.FirstP0768B034
import Cloud.Adaptive.FirstP0768B035
import Cloud.Adaptive.FirstP0768B036
import Cloud.Adaptive.FirstP0768B037
import Cloud.Adaptive.FirstP0768B038

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0768
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs FirstP0768B000.rows ++ (inputs FirstP0768B001.rows ++ (inputs FirstP0768B002.rows ++ (inputs FirstP0768B003.rows ++ (inputs FirstP0768B004.rows ++ (inputs FirstP0768B005.rows ++ (inputs FirstP0768B006.rows ++ (inputs FirstP0768B007.rows ++ (inputs FirstP0768B008.rows ++ (inputs FirstP0768B009.rows ++ (inputs FirstP0768B010.rows ++ (inputs FirstP0768B011.rows ++ (inputs FirstP0768B012.rows ++ (inputs FirstP0768B013.rows ++ (inputs FirstP0768B014.rows ++ (inputs FirstP0768B015.rows ++ (inputs FirstP0768B016.rows ++ (inputs FirstP0768B017.rows ++ (inputs FirstP0768B018.rows ++ (inputs FirstP0768B019.rows ++ (inputs FirstP0768B020.rows ++ (inputs FirstP0768B021.rows ++ (inputs FirstP0768B022.rows ++ (inputs FirstP0768B023.rows ++ (inputs FirstP0768B024.rows ++ (inputs FirstP0768B025.rows ++ (inputs FirstP0768B026.rows ++ (inputs FirstP0768B027.rows ++ (inputs FirstP0768B028.rows ++ (inputs FirstP0768B029.rows ++ (inputs FirstP0768B030.rows ++ (inputs FirstP0768B031.rows ++ (inputs FirstP0768B032.rows ++ (inputs FirstP0768B033.rows ++ (inputs FirstP0768B034.rows ++ (inputs FirstP0768B035.rows ++ (inputs FirstP0768B036.rows ++ (inputs FirstP0768B037.rows ++ (inputs FirstP0768B038.rows ++ ([])))))))))))))))))))))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table fifth0View 768) (commonBoxes (DirectRoute.table firstAdaptiveView 768) 768 ++ extra) = true := by native_decide
theorem sound : partOK fifth0View firstAdaptiveView 768 :=
  signed_part checked (append_sound (FirstP0768B000.sound) (append_sound (FirstP0768B001.sound) (append_sound (FirstP0768B002.sound) (append_sound (FirstP0768B003.sound) (append_sound (FirstP0768B004.sound) (append_sound (FirstP0768B005.sound) (append_sound (FirstP0768B006.sound) (append_sound (FirstP0768B007.sound) (append_sound (FirstP0768B008.sound) (append_sound (FirstP0768B009.sound) (append_sound (FirstP0768B010.sound) (append_sound (FirstP0768B011.sound) (append_sound (FirstP0768B012.sound) (append_sound (FirstP0768B013.sound) (append_sound (FirstP0768B014.sound) (append_sound (FirstP0768B015.sound) (append_sound (FirstP0768B016.sound) (append_sound (FirstP0768B017.sound) (append_sound (FirstP0768B018.sound) (append_sound (FirstP0768B019.sound) (append_sound (FirstP0768B020.sound) (append_sound (FirstP0768B021.sound) (append_sound (FirstP0768B022.sound) (append_sound (FirstP0768B023.sound) (append_sound (FirstP0768B024.sound) (append_sound (FirstP0768B025.sound) (append_sound (FirstP0768B026.sound) (append_sound (FirstP0768B027.sound) (append_sound (FirstP0768B028.sound) (append_sound (FirstP0768B029.sound) (append_sound (FirstP0768B030.sound) (append_sound (FirstP0768B031.sound) (append_sound (FirstP0768B032.sound) (append_sound (FirstP0768B033.sound) (append_sound (FirstP0768B034.sound) (append_sound (FirstP0768B035.sound) (append_sound (FirstP0768B036.sound) (append_sound (FirstP0768B037.sound) (append_sound (FirstP0768B038.sound) (nil_sound firstAdaptiveView))))))))))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstP0768
