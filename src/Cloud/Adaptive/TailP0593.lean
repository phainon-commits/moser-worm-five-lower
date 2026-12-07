import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0593B000
import Cloud.Adaptive.TailP0593B001
import Cloud.Adaptive.TailP0593B002
import Cloud.Adaptive.TailP0593B003
import Cloud.Adaptive.TailP0593B004
import Cloud.Adaptive.TailP0593B005
import Cloud.Adaptive.TailP0593B006
import Cloud.Adaptive.TailP0593B007
import Cloud.Adaptive.TailP0593B008
import Cloud.Adaptive.TailP0593B009
import Cloud.Adaptive.TailP0593B010
import Cloud.Adaptive.TailP0593B011
import Cloud.Adaptive.TailP0593B012
import Cloud.Adaptive.TailP0593B013
import Cloud.Adaptive.TailP0593B014
import Cloud.Adaptive.TailP0593B015
import Cloud.Adaptive.TailP0593B016
import Cloud.Adaptive.TailP0593B017
import Cloud.Adaptive.TailP0593B018
import Cloud.Adaptive.TailP0593B019
import Cloud.Adaptive.TailP0593B020
import Cloud.Adaptive.TailP0593B021
import Cloud.Adaptive.TailP0593B022
import Cloud.Adaptive.TailP0593B023
import Cloud.Adaptive.TailP0593B024
import Cloud.Adaptive.TailP0593B025
import Cloud.Adaptive.TailP0593B026
import Cloud.Adaptive.TailP0593B027
import Cloud.Adaptive.TailP0593B028
import Cloud.Adaptive.TailP0593B029
import Cloud.Adaptive.TailP0593B030
import Cloud.Adaptive.TailP0593B031
import Cloud.Adaptive.TailP0593B032
import Cloud.Adaptive.TailP0593B033
import Cloud.Adaptive.TailP0593B034
import Cloud.Adaptive.TailP0593B035
import Cloud.Adaptive.TailP0593B036
import Cloud.Adaptive.TailP0593B037
import Cloud.Adaptive.TailP0593B038
import Cloud.Adaptive.TailP0593B039
import Cloud.Adaptive.TailP0593B040
import Cloud.Adaptive.TailP0593B041
import Cloud.Adaptive.TailP0593B042
import Cloud.Adaptive.TailP0593B043
import Cloud.Adaptive.TailP0593B044
import Cloud.Adaptive.TailP0593B045
import Cloud.Adaptive.TailP0593B046
import Cloud.Adaptive.TailP0593B047
import Cloud.Adaptive.TailP0593B048
import Cloud.Adaptive.TailP0593B049
import Cloud.Adaptive.TailP0593B050
import Cloud.Adaptive.TailP0593B051
import Cloud.Adaptive.TailP0593B052
import Cloud.Adaptive.TailP0593B053
import Cloud.Adaptive.TailP0593B054
import Cloud.Adaptive.TailP0593B055
import Cloud.Adaptive.TailP0593B056
import Cloud.Adaptive.TailP0593B057
import Cloud.Adaptive.TailP0593B058
import Cloud.Adaptive.TailP0593B059
import Cloud.Adaptive.TailP0593B060
import Cloud.Adaptive.TailP0593B061
import Cloud.Adaptive.TailP0593B062
import Cloud.Adaptive.TailP0593B063
import Cloud.Adaptive.TailP0593B064

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0593
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0593B000.rows ++ (inputs TailP0593B001.rows ++ (inputs TailP0593B002.rows ++ (inputs TailP0593B003.rows ++ (inputs TailP0593B004.rows ++ (inputs TailP0593B005.rows ++ (inputs TailP0593B006.rows ++ (inputs TailP0593B007.rows ++ (inputs TailP0593B008.rows ++ (inputs TailP0593B009.rows ++ (inputs TailP0593B010.rows ++ (inputs TailP0593B011.rows ++ (inputs TailP0593B012.rows ++ (inputs TailP0593B013.rows ++ (inputs TailP0593B014.rows ++ (inputs TailP0593B015.rows ++ (inputs TailP0593B016.rows ++ (inputs TailP0593B017.rows ++ (inputs TailP0593B018.rows ++ (inputs TailP0593B019.rows ++ (inputs TailP0593B020.rows ++ (inputs TailP0593B021.rows ++ (inputs TailP0593B022.rows ++ (inputs TailP0593B023.rows ++ (inputs TailP0593B024.rows ++ (inputs TailP0593B025.rows ++ (inputs TailP0593B026.rows ++ (inputs TailP0593B027.rows ++ (inputs TailP0593B028.rows ++ (inputs TailP0593B029.rows ++ (inputs TailP0593B030.rows ++ (inputs TailP0593B031.rows ++ (inputs TailP0593B032.rows ++ (inputs TailP0593B033.rows ++ (inputs TailP0593B034.rows ++ (inputs TailP0593B035.rows ++ (inputs TailP0593B036.rows ++ (inputs TailP0593B037.rows ++ (inputs TailP0593B038.rows ++ (inputs TailP0593B039.rows ++ (inputs TailP0593B040.rows ++ (inputs TailP0593B041.rows ++ (inputs TailP0593B042.rows ++ (inputs TailP0593B043.rows ++ (inputs TailP0593B044.rows ++ (inputs TailP0593B045.rows ++ (inputs TailP0593B046.rows ++ (inputs TailP0593B047.rows ++ (inputs TailP0593B048.rows ++ (inputs TailP0593B049.rows ++ (inputs TailP0593B050.rows ++ (inputs TailP0593B051.rows ++ (inputs TailP0593B052.rows ++ (inputs TailP0593B053.rows ++ (inputs TailP0593B054.rows ++ (inputs TailP0593B055.rows ++ (inputs TailP0593B056.rows ++ (inputs TailP0593B057.rows ++ (inputs TailP0593B058.rows ++ (inputs TailP0593B059.rows ++ (inputs TailP0593B060.rows ++ (inputs TailP0593B061.rows ++ (inputs TailP0593B062.rows ++ (inputs TailP0593B063.rows ++ (inputs TailP0593B064.rows ++ ([])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 593) (commonBoxes (DirectRoute.table tailAdaptiveView 593) 593 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 593 :=
  signed_part checked (append_sound (TailP0593B000.sound) (append_sound (TailP0593B001.sound) (append_sound (TailP0593B002.sound) (append_sound (TailP0593B003.sound) (append_sound (TailP0593B004.sound) (append_sound (TailP0593B005.sound) (append_sound (TailP0593B006.sound) (append_sound (TailP0593B007.sound) (append_sound (TailP0593B008.sound) (append_sound (TailP0593B009.sound) (append_sound (TailP0593B010.sound) (append_sound (TailP0593B011.sound) (append_sound (TailP0593B012.sound) (append_sound (TailP0593B013.sound) (append_sound (TailP0593B014.sound) (append_sound (TailP0593B015.sound) (append_sound (TailP0593B016.sound) (append_sound (TailP0593B017.sound) (append_sound (TailP0593B018.sound) (append_sound (TailP0593B019.sound) (append_sound (TailP0593B020.sound) (append_sound (TailP0593B021.sound) (append_sound (TailP0593B022.sound) (append_sound (TailP0593B023.sound) (append_sound (TailP0593B024.sound) (append_sound (TailP0593B025.sound) (append_sound (TailP0593B026.sound) (append_sound (TailP0593B027.sound) (append_sound (TailP0593B028.sound) (append_sound (TailP0593B029.sound) (append_sound (TailP0593B030.sound) (append_sound (TailP0593B031.sound) (append_sound (TailP0593B032.sound) (append_sound (TailP0593B033.sound) (append_sound (TailP0593B034.sound) (append_sound (TailP0593B035.sound) (append_sound (TailP0593B036.sound) (append_sound (TailP0593B037.sound) (append_sound (TailP0593B038.sound) (append_sound (TailP0593B039.sound) (append_sound (TailP0593B040.sound) (append_sound (TailP0593B041.sound) (append_sound (TailP0593B042.sound) (append_sound (TailP0593B043.sound) (append_sound (TailP0593B044.sound) (append_sound (TailP0593B045.sound) (append_sound (TailP0593B046.sound) (append_sound (TailP0593B047.sound) (append_sound (TailP0593B048.sound) (append_sound (TailP0593B049.sound) (append_sound (TailP0593B050.sound) (append_sound (TailP0593B051.sound) (append_sound (TailP0593B052.sound) (append_sound (TailP0593B053.sound) (append_sound (TailP0593B054.sound) (append_sound (TailP0593B055.sound) (append_sound (TailP0593B056.sound) (append_sound (TailP0593B057.sound) (append_sound (TailP0593B058.sound) (append_sound (TailP0593B059.sound) (append_sound (TailP0593B060.sound) (append_sound (TailP0593B061.sound) (append_sound (TailP0593B062.sound) (append_sound (TailP0593B063.sound) (append_sound (TailP0593B064.sound) (nil_sound tailAdaptiveView))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0593
