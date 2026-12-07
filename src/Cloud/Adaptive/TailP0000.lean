import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0000B000
import Cloud.Adaptive.TailP0000B001
import Cloud.Adaptive.TailP0000B002
import Cloud.Adaptive.TailP0000B003
import Cloud.Adaptive.TailP0000B004
import Cloud.Adaptive.TailP0000B005
import Cloud.Adaptive.TailP0000B006
import Cloud.Adaptive.TailP0000B007
import Cloud.Adaptive.TailP0000B008
import Cloud.Adaptive.TailP0000B009
import Cloud.Adaptive.TailP0000B010
import Cloud.Adaptive.TailP0000B011
import Cloud.Adaptive.TailP0000B012
import Cloud.Adaptive.TailP0000B013
import Cloud.Adaptive.TailP0000B014
import Cloud.Adaptive.TailP0000B015
import Cloud.Adaptive.TailP0000B016
import Cloud.Adaptive.TailP0000B017
import Cloud.Adaptive.TailP0000B018
import Cloud.Adaptive.TailP0000B019
import Cloud.Adaptive.TailP0000B020
import Cloud.Adaptive.TailP0000B021
import Cloud.Adaptive.TailP0000B022
import Cloud.Adaptive.TailP0000B023
import Cloud.Adaptive.TailP0000B024
import Cloud.Adaptive.TailP0000B025
import Cloud.Adaptive.TailP0000B026
import Cloud.Adaptive.TailP0000B027
import Cloud.Adaptive.TailP0000B028
import Cloud.Adaptive.TailP0000B029
import Cloud.Adaptive.TailP0000B030
import Cloud.Adaptive.TailP0000B031
import Cloud.Adaptive.TailP0000B032
import Cloud.Adaptive.TailP0000B033
import Cloud.Adaptive.TailP0000B034
import Cloud.Adaptive.TailP0000B035
import Cloud.Adaptive.TailP0000B036
import Cloud.Adaptive.TailP0000B037
import Cloud.Adaptive.TailP0000B038
import Cloud.Adaptive.TailP0000B039
import Cloud.Adaptive.TailP0000B040
import Cloud.Adaptive.TailP0000B041
import Cloud.Adaptive.TailP0000B042
import Cloud.Adaptive.TailP0000B043
import Cloud.Adaptive.TailP0000B044
import Cloud.Adaptive.TailP0000B045

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0000B000.rows ++ (inputs TailP0000B001.rows ++ (inputs TailP0000B002.rows ++ (inputs TailP0000B003.rows ++ (inputs TailP0000B004.rows ++ (inputs TailP0000B005.rows ++ (inputs TailP0000B006.rows ++ (inputs TailP0000B007.rows ++ (inputs TailP0000B008.rows ++ (inputs TailP0000B009.rows ++ (inputs TailP0000B010.rows ++ (inputs TailP0000B011.rows ++ (inputs TailP0000B012.rows ++ (inputs TailP0000B013.rows ++ (inputs TailP0000B014.rows ++ (inputs TailP0000B015.rows ++ (inputs TailP0000B016.rows ++ (inputs TailP0000B017.rows ++ (inputs TailP0000B018.rows ++ (inputs TailP0000B019.rows ++ (inputs TailP0000B020.rows ++ (inputs TailP0000B021.rows ++ (inputs TailP0000B022.rows ++ (inputs TailP0000B023.rows ++ (inputs TailP0000B024.rows ++ (inputs TailP0000B025.rows ++ (inputs TailP0000B026.rows ++ (inputs TailP0000B027.rows ++ (inputs TailP0000B028.rows ++ (inputs TailP0000B029.rows ++ (inputs TailP0000B030.rows ++ (inputs TailP0000B031.rows ++ (inputs TailP0000B032.rows ++ (inputs TailP0000B033.rows ++ (inputs TailP0000B034.rows ++ (inputs TailP0000B035.rows ++ (inputs TailP0000B036.rows ++ (inputs TailP0000B037.rows ++ (inputs TailP0000B038.rows ++ (inputs TailP0000B039.rows ++ (inputs TailP0000B040.rows ++ (inputs TailP0000B041.rows ++ (inputs TailP0000B042.rows ++ (inputs TailP0000B043.rows ++ (inputs TailP0000B044.rows ++ (inputs TailP0000B045.rows ++ ([]))))))))))))))))))))))))))))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 0) (commonBoxes (DirectRoute.table tailAdaptiveView 0) 0 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 0 :=
  signed_part checked (append_sound (TailP0000B000.sound) (append_sound (TailP0000B001.sound) (append_sound (TailP0000B002.sound) (append_sound (TailP0000B003.sound) (append_sound (TailP0000B004.sound) (append_sound (TailP0000B005.sound) (append_sound (TailP0000B006.sound) (append_sound (TailP0000B007.sound) (append_sound (TailP0000B008.sound) (append_sound (TailP0000B009.sound) (append_sound (TailP0000B010.sound) (append_sound (TailP0000B011.sound) (append_sound (TailP0000B012.sound) (append_sound (TailP0000B013.sound) (append_sound (TailP0000B014.sound) (append_sound (TailP0000B015.sound) (append_sound (TailP0000B016.sound) (append_sound (TailP0000B017.sound) (append_sound (TailP0000B018.sound) (append_sound (TailP0000B019.sound) (append_sound (TailP0000B020.sound) (append_sound (TailP0000B021.sound) (append_sound (TailP0000B022.sound) (append_sound (TailP0000B023.sound) (append_sound (TailP0000B024.sound) (append_sound (TailP0000B025.sound) (append_sound (TailP0000B026.sound) (append_sound (TailP0000B027.sound) (append_sound (TailP0000B028.sound) (append_sound (TailP0000B029.sound) (append_sound (TailP0000B030.sound) (append_sound (TailP0000B031.sound) (append_sound (TailP0000B032.sound) (append_sound (TailP0000B033.sound) (append_sound (TailP0000B034.sound) (append_sound (TailP0000B035.sound) (append_sound (TailP0000B036.sound) (append_sound (TailP0000B037.sound) (append_sound (TailP0000B038.sound) (append_sound (TailP0000B039.sound) (append_sound (TailP0000B040.sound) (append_sound (TailP0000B041.sound) (append_sound (TailP0000B042.sound) (append_sound (TailP0000B043.sound) (append_sound (TailP0000B044.sound) (append_sound (TailP0000B045.sound) (nil_sound tailAdaptiveView)))))))))))))))))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0000
