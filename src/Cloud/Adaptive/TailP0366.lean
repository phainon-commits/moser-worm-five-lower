import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0366B000
import Cloud.Adaptive.TailP0366B001
import Cloud.Adaptive.TailP0366B002
import Cloud.Adaptive.TailP0366B003
import Cloud.Adaptive.TailP0366B004
import Cloud.Adaptive.TailP0366B005
import Cloud.Adaptive.TailP0366B006
import Cloud.Adaptive.TailP0366B007
import Cloud.Adaptive.TailP0366B008
import Cloud.Adaptive.TailP0366B009
import Cloud.Adaptive.TailP0366B010
import Cloud.Adaptive.TailP0366B011
import Cloud.Adaptive.TailP0366B012
import Cloud.Adaptive.TailP0366B013
import Cloud.Adaptive.TailP0366B014
import Cloud.Adaptive.TailP0366B015
import Cloud.Adaptive.TailP0366B016
import Cloud.Adaptive.TailP0366B017
import Cloud.Adaptive.TailP0366B018
import Cloud.Adaptive.TailP0366B019
import Cloud.Adaptive.TailP0366B020
import Cloud.Adaptive.TailP0366B021
import Cloud.Adaptive.TailP0366B022
import Cloud.Adaptive.TailP0366B023
import Cloud.Adaptive.TailP0366B024
import Cloud.Adaptive.TailP0366B025
import Cloud.Adaptive.TailP0366B026
import Cloud.Adaptive.TailP0366B027
import Cloud.Adaptive.TailP0366B028
import Cloud.Adaptive.TailP0366B029
import Cloud.Adaptive.TailP0366B030
import Cloud.Adaptive.TailP0366B031
import Cloud.Adaptive.TailP0366B032
import Cloud.Adaptive.TailP0366B033
import Cloud.Adaptive.TailP0366B034
import Cloud.Adaptive.TailP0366B035
import Cloud.Adaptive.TailP0366B036
import Cloud.Adaptive.TailP0366B037
import Cloud.Adaptive.TailP0366B038
import Cloud.Adaptive.TailP0366B039
import Cloud.Adaptive.TailP0366B040
import Cloud.Adaptive.TailP0366B041
import Cloud.Adaptive.TailP0366B042
import Cloud.Adaptive.TailP0366B043
import Cloud.Adaptive.TailP0366B044
import Cloud.Adaptive.TailP0366B045
import Cloud.Adaptive.TailP0366B046
import Cloud.Adaptive.TailP0366B047
import Cloud.Adaptive.TailP0366B048
import Cloud.Adaptive.TailP0366B049
import Cloud.Adaptive.TailP0366B050
import Cloud.Adaptive.TailP0366B051
import Cloud.Adaptive.TailP0366B052
import Cloud.Adaptive.TailP0366B053
import Cloud.Adaptive.TailP0366B054
import Cloud.Adaptive.TailP0366B055
import Cloud.Adaptive.TailP0366B056
import Cloud.Adaptive.TailP0366B057
import Cloud.Adaptive.TailP0366B058
import Cloud.Adaptive.TailP0366B059
import Cloud.Adaptive.TailP0366B060
import Cloud.Adaptive.TailP0366B061

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0366
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0366B000.rows ++ (inputs TailP0366B001.rows ++ (inputs TailP0366B002.rows ++ (inputs TailP0366B003.rows ++ (inputs TailP0366B004.rows ++ (inputs TailP0366B005.rows ++ (inputs TailP0366B006.rows ++ (inputs TailP0366B007.rows ++ (inputs TailP0366B008.rows ++ (inputs TailP0366B009.rows ++ (inputs TailP0366B010.rows ++ (inputs TailP0366B011.rows ++ (inputs TailP0366B012.rows ++ (inputs TailP0366B013.rows ++ (inputs TailP0366B014.rows ++ (inputs TailP0366B015.rows ++ (inputs TailP0366B016.rows ++ (inputs TailP0366B017.rows ++ (inputs TailP0366B018.rows ++ (inputs TailP0366B019.rows ++ (inputs TailP0366B020.rows ++ (inputs TailP0366B021.rows ++ (inputs TailP0366B022.rows ++ (inputs TailP0366B023.rows ++ (inputs TailP0366B024.rows ++ (inputs TailP0366B025.rows ++ (inputs TailP0366B026.rows ++ (inputs TailP0366B027.rows ++ (inputs TailP0366B028.rows ++ (inputs TailP0366B029.rows ++ (inputs TailP0366B030.rows ++ (inputs TailP0366B031.rows ++ (inputs TailP0366B032.rows ++ (inputs TailP0366B033.rows ++ (inputs TailP0366B034.rows ++ (inputs TailP0366B035.rows ++ (inputs TailP0366B036.rows ++ (inputs TailP0366B037.rows ++ (inputs TailP0366B038.rows ++ (inputs TailP0366B039.rows ++ (inputs TailP0366B040.rows ++ (inputs TailP0366B041.rows ++ (inputs TailP0366B042.rows ++ (inputs TailP0366B043.rows ++ (inputs TailP0366B044.rows ++ (inputs TailP0366B045.rows ++ (inputs TailP0366B046.rows ++ (inputs TailP0366B047.rows ++ (inputs TailP0366B048.rows ++ (inputs TailP0366B049.rows ++ (inputs TailP0366B050.rows ++ (inputs TailP0366B051.rows ++ (inputs TailP0366B052.rows ++ (inputs TailP0366B053.rows ++ (inputs TailP0366B054.rows ++ (inputs TailP0366B055.rows ++ (inputs TailP0366B056.rows ++ (inputs TailP0366B057.rows ++ (inputs TailP0366B058.rows ++ (inputs TailP0366B059.rows ++ (inputs TailP0366B060.rows ++ (inputs TailP0366B061.rows ++ ([]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 366) (commonBoxes (DirectRoute.table tailAdaptiveView 366) 366 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 366 :=
  signed_part checked (append_sound (TailP0366B000.sound) (append_sound (TailP0366B001.sound) (append_sound (TailP0366B002.sound) (append_sound (TailP0366B003.sound) (append_sound (TailP0366B004.sound) (append_sound (TailP0366B005.sound) (append_sound (TailP0366B006.sound) (append_sound (TailP0366B007.sound) (append_sound (TailP0366B008.sound) (append_sound (TailP0366B009.sound) (append_sound (TailP0366B010.sound) (append_sound (TailP0366B011.sound) (append_sound (TailP0366B012.sound) (append_sound (TailP0366B013.sound) (append_sound (TailP0366B014.sound) (append_sound (TailP0366B015.sound) (append_sound (TailP0366B016.sound) (append_sound (TailP0366B017.sound) (append_sound (TailP0366B018.sound) (append_sound (TailP0366B019.sound) (append_sound (TailP0366B020.sound) (append_sound (TailP0366B021.sound) (append_sound (TailP0366B022.sound) (append_sound (TailP0366B023.sound) (append_sound (TailP0366B024.sound) (append_sound (TailP0366B025.sound) (append_sound (TailP0366B026.sound) (append_sound (TailP0366B027.sound) (append_sound (TailP0366B028.sound) (append_sound (TailP0366B029.sound) (append_sound (TailP0366B030.sound) (append_sound (TailP0366B031.sound) (append_sound (TailP0366B032.sound) (append_sound (TailP0366B033.sound) (append_sound (TailP0366B034.sound) (append_sound (TailP0366B035.sound) (append_sound (TailP0366B036.sound) (append_sound (TailP0366B037.sound) (append_sound (TailP0366B038.sound) (append_sound (TailP0366B039.sound) (append_sound (TailP0366B040.sound) (append_sound (TailP0366B041.sound) (append_sound (TailP0366B042.sound) (append_sound (TailP0366B043.sound) (append_sound (TailP0366B044.sound) (append_sound (TailP0366B045.sound) (append_sound (TailP0366B046.sound) (append_sound (TailP0366B047.sound) (append_sound (TailP0366B048.sound) (append_sound (TailP0366B049.sound) (append_sound (TailP0366B050.sound) (append_sound (TailP0366B051.sound) (append_sound (TailP0366B052.sound) (append_sound (TailP0366B053.sound) (append_sound (TailP0366B054.sound) (append_sound (TailP0366B055.sound) (append_sound (TailP0366B056.sound) (append_sound (TailP0366B057.sound) (append_sound (TailP0366B058.sound) (append_sound (TailP0366B059.sound) (append_sound (TailP0366B060.sound) (append_sound (TailP0366B061.sound) (nil_sound tailAdaptiveView)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0366
