import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0515B000
import Cloud.Adaptive.TailP0515B001
import Cloud.Adaptive.TailP0515B002
import Cloud.Adaptive.TailP0515B003
import Cloud.Adaptive.TailP0515B004
import Cloud.Adaptive.TailP0515B005
import Cloud.Adaptive.TailP0515B006
import Cloud.Adaptive.TailP0515B007
import Cloud.Adaptive.TailP0515B008
import Cloud.Adaptive.TailP0515B009
import Cloud.Adaptive.TailP0515B010
import Cloud.Adaptive.TailP0515B011
import Cloud.Adaptive.TailP0515B012
import Cloud.Adaptive.TailP0515B013
import Cloud.Adaptive.TailP0515B014
import Cloud.Adaptive.TailP0515B015
import Cloud.Adaptive.TailP0515B016
import Cloud.Adaptive.TailP0515B017
import Cloud.Adaptive.TailP0515B018
import Cloud.Adaptive.TailP0515B019
import Cloud.Adaptive.TailP0515B020
import Cloud.Adaptive.TailP0515B021
import Cloud.Adaptive.TailP0515B022
import Cloud.Adaptive.TailP0515B023
import Cloud.Adaptive.TailP0515B024
import Cloud.Adaptive.TailP0515B025
import Cloud.Adaptive.TailP0515B026
import Cloud.Adaptive.TailP0515B027
import Cloud.Adaptive.TailP0515B028
import Cloud.Adaptive.TailP0515B029
import Cloud.Adaptive.TailP0515B030
import Cloud.Adaptive.TailP0515B031
import Cloud.Adaptive.TailP0515B032
import Cloud.Adaptive.TailP0515B033
import Cloud.Adaptive.TailP0515B034
import Cloud.Adaptive.TailP0515B035
import Cloud.Adaptive.TailP0515B036
import Cloud.Adaptive.TailP0515B037
import Cloud.Adaptive.TailP0515B038

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0515
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0515B000.rows ++ (inputs TailP0515B001.rows ++ (inputs TailP0515B002.rows ++ (inputs TailP0515B003.rows ++ (inputs TailP0515B004.rows ++ (inputs TailP0515B005.rows ++ (inputs TailP0515B006.rows ++ (inputs TailP0515B007.rows ++ (inputs TailP0515B008.rows ++ (inputs TailP0515B009.rows ++ (inputs TailP0515B010.rows ++ (inputs TailP0515B011.rows ++ (inputs TailP0515B012.rows ++ (inputs TailP0515B013.rows ++ (inputs TailP0515B014.rows ++ (inputs TailP0515B015.rows ++ (inputs TailP0515B016.rows ++ (inputs TailP0515B017.rows ++ (inputs TailP0515B018.rows ++ (inputs TailP0515B019.rows ++ (inputs TailP0515B020.rows ++ (inputs TailP0515B021.rows ++ (inputs TailP0515B022.rows ++ (inputs TailP0515B023.rows ++ (inputs TailP0515B024.rows ++ (inputs TailP0515B025.rows ++ (inputs TailP0515B026.rows ++ (inputs TailP0515B027.rows ++ (inputs TailP0515B028.rows ++ (inputs TailP0515B029.rows ++ (inputs TailP0515B030.rows ++ (inputs TailP0515B031.rows ++ (inputs TailP0515B032.rows ++ (inputs TailP0515B033.rows ++ (inputs TailP0515B034.rows ++ (inputs TailP0515B035.rows ++ (inputs TailP0515B036.rows ++ (inputs TailP0515B037.rows ++ (inputs TailP0515B038.rows ++ ([])))))))))))))))))))))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 515) (commonBoxes (DirectRoute.table tailAdaptiveView 515) 515 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 515 :=
  signed_part checked (append_sound (TailP0515B000.sound) (append_sound (TailP0515B001.sound) (append_sound (TailP0515B002.sound) (append_sound (TailP0515B003.sound) (append_sound (TailP0515B004.sound) (append_sound (TailP0515B005.sound) (append_sound (TailP0515B006.sound) (append_sound (TailP0515B007.sound) (append_sound (TailP0515B008.sound) (append_sound (TailP0515B009.sound) (append_sound (TailP0515B010.sound) (append_sound (TailP0515B011.sound) (append_sound (TailP0515B012.sound) (append_sound (TailP0515B013.sound) (append_sound (TailP0515B014.sound) (append_sound (TailP0515B015.sound) (append_sound (TailP0515B016.sound) (append_sound (TailP0515B017.sound) (append_sound (TailP0515B018.sound) (append_sound (TailP0515B019.sound) (append_sound (TailP0515B020.sound) (append_sound (TailP0515B021.sound) (append_sound (TailP0515B022.sound) (append_sound (TailP0515B023.sound) (append_sound (TailP0515B024.sound) (append_sound (TailP0515B025.sound) (append_sound (TailP0515B026.sound) (append_sound (TailP0515B027.sound) (append_sound (TailP0515B028.sound) (append_sound (TailP0515B029.sound) (append_sound (TailP0515B030.sound) (append_sound (TailP0515B031.sound) (append_sound (TailP0515B032.sound) (append_sound (TailP0515B033.sound) (append_sound (TailP0515B034.sound) (append_sound (TailP0515B035.sound) (append_sound (TailP0515B036.sound) (append_sound (TailP0515B037.sound) (append_sound (TailP0515B038.sound) (nil_sound tailAdaptiveView))))))))))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0515
