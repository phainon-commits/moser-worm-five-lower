import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0527B000
import Cloud.Adaptive.TailP0527B001
import Cloud.Adaptive.TailP0527B002
import Cloud.Adaptive.TailP0527B003
import Cloud.Adaptive.TailP0527B004
import Cloud.Adaptive.TailP0527B005
import Cloud.Adaptive.TailP0527B006
import Cloud.Adaptive.TailP0527B007
import Cloud.Adaptive.TailP0527B008
import Cloud.Adaptive.TailP0527B009
import Cloud.Adaptive.TailP0527B010
import Cloud.Adaptive.TailP0527B011
import Cloud.Adaptive.TailP0527B012
import Cloud.Adaptive.TailP0527B013
import Cloud.Adaptive.TailP0527B014
import Cloud.Adaptive.TailP0527B015
import Cloud.Adaptive.TailP0527B016
import Cloud.Adaptive.TailP0527B017
import Cloud.Adaptive.TailP0527B018
import Cloud.Adaptive.TailP0527B019
import Cloud.Adaptive.TailP0527B020
import Cloud.Adaptive.TailP0527B021
import Cloud.Adaptive.TailP0527B022
import Cloud.Adaptive.TailP0527B023
import Cloud.Adaptive.TailP0527B024
import Cloud.Adaptive.TailP0527B025
import Cloud.Adaptive.TailP0527B026
import Cloud.Adaptive.TailP0527B027
import Cloud.Adaptive.TailP0527B028
import Cloud.Adaptive.TailP0527B029
import Cloud.Adaptive.TailP0527B030
import Cloud.Adaptive.TailP0527B031
import Cloud.Adaptive.TailP0527B032
import Cloud.Adaptive.TailP0527B033
import Cloud.Adaptive.TailP0527B034
import Cloud.Adaptive.TailP0527B035
import Cloud.Adaptive.TailP0527B036
import Cloud.Adaptive.TailP0527B037
import Cloud.Adaptive.TailP0527B038
import Cloud.Adaptive.TailP0527B039
import Cloud.Adaptive.TailP0527B040
import Cloud.Adaptive.TailP0527B041
import Cloud.Adaptive.TailP0527B042
import Cloud.Adaptive.TailP0527B043
import Cloud.Adaptive.TailP0527B044
import Cloud.Adaptive.TailP0527B045
import Cloud.Adaptive.TailP0527B046
import Cloud.Adaptive.TailP0527B047
import Cloud.Adaptive.TailP0527B048
import Cloud.Adaptive.TailP0527B049
import Cloud.Adaptive.TailP0527B050
import Cloud.Adaptive.TailP0527B051
import Cloud.Adaptive.TailP0527B052
import Cloud.Adaptive.TailP0527B053
import Cloud.Adaptive.TailP0527B054
import Cloud.Adaptive.TailP0527B055
import Cloud.Adaptive.TailP0527B056
import Cloud.Adaptive.TailP0527B057

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0527
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0527B000.rows ++ (inputs TailP0527B001.rows ++ (inputs TailP0527B002.rows ++ (inputs TailP0527B003.rows ++ (inputs TailP0527B004.rows ++ (inputs TailP0527B005.rows ++ (inputs TailP0527B006.rows ++ (inputs TailP0527B007.rows ++ (inputs TailP0527B008.rows ++ (inputs TailP0527B009.rows ++ (inputs TailP0527B010.rows ++ (inputs TailP0527B011.rows ++ (inputs TailP0527B012.rows ++ (inputs TailP0527B013.rows ++ (inputs TailP0527B014.rows ++ (inputs TailP0527B015.rows ++ (inputs TailP0527B016.rows ++ (inputs TailP0527B017.rows ++ (inputs TailP0527B018.rows ++ (inputs TailP0527B019.rows ++ (inputs TailP0527B020.rows ++ (inputs TailP0527B021.rows ++ (inputs TailP0527B022.rows ++ (inputs TailP0527B023.rows ++ (inputs TailP0527B024.rows ++ (inputs TailP0527B025.rows ++ (inputs TailP0527B026.rows ++ (inputs TailP0527B027.rows ++ (inputs TailP0527B028.rows ++ (inputs TailP0527B029.rows ++ (inputs TailP0527B030.rows ++ (inputs TailP0527B031.rows ++ (inputs TailP0527B032.rows ++ (inputs TailP0527B033.rows ++ (inputs TailP0527B034.rows ++ (inputs TailP0527B035.rows ++ (inputs TailP0527B036.rows ++ (inputs TailP0527B037.rows ++ (inputs TailP0527B038.rows ++ (inputs TailP0527B039.rows ++ (inputs TailP0527B040.rows ++ (inputs TailP0527B041.rows ++ (inputs TailP0527B042.rows ++ (inputs TailP0527B043.rows ++ (inputs TailP0527B044.rows ++ (inputs TailP0527B045.rows ++ (inputs TailP0527B046.rows ++ (inputs TailP0527B047.rows ++ (inputs TailP0527B048.rows ++ (inputs TailP0527B049.rows ++ (inputs TailP0527B050.rows ++ (inputs TailP0527B051.rows ++ (inputs TailP0527B052.rows ++ (inputs TailP0527B053.rows ++ (inputs TailP0527B054.rows ++ (inputs TailP0527B055.rows ++ (inputs TailP0527B056.rows ++ (inputs TailP0527B057.rows ++ ([]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 527) (commonBoxes (DirectRoute.table tailAdaptiveView 527) 527 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 527 :=
  signed_part checked (append_sound (TailP0527B000.sound) (append_sound (TailP0527B001.sound) (append_sound (TailP0527B002.sound) (append_sound (TailP0527B003.sound) (append_sound (TailP0527B004.sound) (append_sound (TailP0527B005.sound) (append_sound (TailP0527B006.sound) (append_sound (TailP0527B007.sound) (append_sound (TailP0527B008.sound) (append_sound (TailP0527B009.sound) (append_sound (TailP0527B010.sound) (append_sound (TailP0527B011.sound) (append_sound (TailP0527B012.sound) (append_sound (TailP0527B013.sound) (append_sound (TailP0527B014.sound) (append_sound (TailP0527B015.sound) (append_sound (TailP0527B016.sound) (append_sound (TailP0527B017.sound) (append_sound (TailP0527B018.sound) (append_sound (TailP0527B019.sound) (append_sound (TailP0527B020.sound) (append_sound (TailP0527B021.sound) (append_sound (TailP0527B022.sound) (append_sound (TailP0527B023.sound) (append_sound (TailP0527B024.sound) (append_sound (TailP0527B025.sound) (append_sound (TailP0527B026.sound) (append_sound (TailP0527B027.sound) (append_sound (TailP0527B028.sound) (append_sound (TailP0527B029.sound) (append_sound (TailP0527B030.sound) (append_sound (TailP0527B031.sound) (append_sound (TailP0527B032.sound) (append_sound (TailP0527B033.sound) (append_sound (TailP0527B034.sound) (append_sound (TailP0527B035.sound) (append_sound (TailP0527B036.sound) (append_sound (TailP0527B037.sound) (append_sound (TailP0527B038.sound) (append_sound (TailP0527B039.sound) (append_sound (TailP0527B040.sound) (append_sound (TailP0527B041.sound) (append_sound (TailP0527B042.sound) (append_sound (TailP0527B043.sound) (append_sound (TailP0527B044.sound) (append_sound (TailP0527B045.sound) (append_sound (TailP0527B046.sound) (append_sound (TailP0527B047.sound) (append_sound (TailP0527B048.sound) (append_sound (TailP0527B049.sound) (append_sound (TailP0527B050.sound) (append_sound (TailP0527B051.sound) (append_sound (TailP0527B052.sound) (append_sound (TailP0527B053.sound) (append_sound (TailP0527B054.sound) (append_sound (TailP0527B055.sound) (append_sound (TailP0527B056.sound) (append_sound (TailP0527B057.sound) (nil_sound tailAdaptiveView)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0527
