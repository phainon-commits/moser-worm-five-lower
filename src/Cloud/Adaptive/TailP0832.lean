import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0832B000
import Cloud.Adaptive.TailP0832B001
import Cloud.Adaptive.TailP0832B002
import Cloud.Adaptive.TailP0832B003
import Cloud.Adaptive.TailP0832B004
import Cloud.Adaptive.TailP0832B005
import Cloud.Adaptive.TailP0832B006
import Cloud.Adaptive.TailP0832B007
import Cloud.Adaptive.TailP0832B008
import Cloud.Adaptive.TailP0832B009
import Cloud.Adaptive.TailP0832B010
import Cloud.Adaptive.TailP0832B011
import Cloud.Adaptive.TailP0832B012
import Cloud.Adaptive.TailP0832B013
import Cloud.Adaptive.TailP0832B014
import Cloud.Adaptive.TailP0832B015
import Cloud.Adaptive.TailP0832B016
import Cloud.Adaptive.TailP0832B017
import Cloud.Adaptive.TailP0832B018
import Cloud.Adaptive.TailP0832B019
import Cloud.Adaptive.TailP0832B020
import Cloud.Adaptive.TailP0832B021
import Cloud.Adaptive.TailP0832B022
import Cloud.Adaptive.TailP0832B023
import Cloud.Adaptive.TailP0832B024
import Cloud.Adaptive.TailP0832B025
import Cloud.Adaptive.TailP0832B026
import Cloud.Adaptive.TailP0832B027
import Cloud.Adaptive.TailP0832B028
import Cloud.Adaptive.TailP0832B029
import Cloud.Adaptive.TailP0832B030
import Cloud.Adaptive.TailP0832B031
import Cloud.Adaptive.TailP0832B032
import Cloud.Adaptive.TailP0832B033
import Cloud.Adaptive.TailP0832B034
import Cloud.Adaptive.TailP0832B035
import Cloud.Adaptive.TailP0832B036
import Cloud.Adaptive.TailP0832B037
import Cloud.Adaptive.TailP0832B038
import Cloud.Adaptive.TailP0832B039
import Cloud.Adaptive.TailP0832B040
import Cloud.Adaptive.TailP0832B041
import Cloud.Adaptive.TailP0832B042
import Cloud.Adaptive.TailP0832B043
import Cloud.Adaptive.TailP0832B044
import Cloud.Adaptive.TailP0832B045

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0832
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0832B000.rows ++ (inputs TailP0832B001.rows ++ (inputs TailP0832B002.rows ++ (inputs TailP0832B003.rows ++ (inputs TailP0832B004.rows ++ (inputs TailP0832B005.rows ++ (inputs TailP0832B006.rows ++ (inputs TailP0832B007.rows ++ (inputs TailP0832B008.rows ++ (inputs TailP0832B009.rows ++ (inputs TailP0832B010.rows ++ (inputs TailP0832B011.rows ++ (inputs TailP0832B012.rows ++ (inputs TailP0832B013.rows ++ (inputs TailP0832B014.rows ++ (inputs TailP0832B015.rows ++ (inputs TailP0832B016.rows ++ (inputs TailP0832B017.rows ++ (inputs TailP0832B018.rows ++ (inputs TailP0832B019.rows ++ (inputs TailP0832B020.rows ++ (inputs TailP0832B021.rows ++ (inputs TailP0832B022.rows ++ (inputs TailP0832B023.rows ++ (inputs TailP0832B024.rows ++ (inputs TailP0832B025.rows ++ (inputs TailP0832B026.rows ++ (inputs TailP0832B027.rows ++ (inputs TailP0832B028.rows ++ (inputs TailP0832B029.rows ++ (inputs TailP0832B030.rows ++ (inputs TailP0832B031.rows ++ (inputs TailP0832B032.rows ++ (inputs TailP0832B033.rows ++ (inputs TailP0832B034.rows ++ (inputs TailP0832B035.rows ++ (inputs TailP0832B036.rows ++ (inputs TailP0832B037.rows ++ (inputs TailP0832B038.rows ++ (inputs TailP0832B039.rows ++ (inputs TailP0832B040.rows ++ (inputs TailP0832B041.rows ++ (inputs TailP0832B042.rows ++ (inputs TailP0832B043.rows ++ (inputs TailP0832B044.rows ++ (inputs TailP0832B045.rows ++ ([]))))))))))))))))))))))))))))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 832) (commonBoxes (DirectRoute.table tailAdaptiveView 832) 832 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 832 :=
  signed_part checked (append_sound (TailP0832B000.sound) (append_sound (TailP0832B001.sound) (append_sound (TailP0832B002.sound) (append_sound (TailP0832B003.sound) (append_sound (TailP0832B004.sound) (append_sound (TailP0832B005.sound) (append_sound (TailP0832B006.sound) (append_sound (TailP0832B007.sound) (append_sound (TailP0832B008.sound) (append_sound (TailP0832B009.sound) (append_sound (TailP0832B010.sound) (append_sound (TailP0832B011.sound) (append_sound (TailP0832B012.sound) (append_sound (TailP0832B013.sound) (append_sound (TailP0832B014.sound) (append_sound (TailP0832B015.sound) (append_sound (TailP0832B016.sound) (append_sound (TailP0832B017.sound) (append_sound (TailP0832B018.sound) (append_sound (TailP0832B019.sound) (append_sound (TailP0832B020.sound) (append_sound (TailP0832B021.sound) (append_sound (TailP0832B022.sound) (append_sound (TailP0832B023.sound) (append_sound (TailP0832B024.sound) (append_sound (TailP0832B025.sound) (append_sound (TailP0832B026.sound) (append_sound (TailP0832B027.sound) (append_sound (TailP0832B028.sound) (append_sound (TailP0832B029.sound) (append_sound (TailP0832B030.sound) (append_sound (TailP0832B031.sound) (append_sound (TailP0832B032.sound) (append_sound (TailP0832B033.sound) (append_sound (TailP0832B034.sound) (append_sound (TailP0832B035.sound) (append_sound (TailP0832B036.sound) (append_sound (TailP0832B037.sound) (append_sound (TailP0832B038.sound) (append_sound (TailP0832B039.sound) (append_sound (TailP0832B040.sound) (append_sound (TailP0832B041.sound) (append_sound (TailP0832B042.sound) (append_sound (TailP0832B043.sound) (append_sound (TailP0832B044.sound) (append_sound (TailP0832B045.sound) (nil_sound tailAdaptiveView)))))))))))))))))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0832
