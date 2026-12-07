import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Cloud.Adaptive.TailP0302B000
import Cloud.Adaptive.TailP0302B001
import Cloud.Adaptive.TailP0302B002
import Cloud.Adaptive.TailP0302B003
import Cloud.Adaptive.TailP0302B004
import Cloud.Adaptive.TailP0302B005
import Cloud.Adaptive.TailP0302B006
import Cloud.Adaptive.TailP0302B007
import Cloud.Adaptive.TailP0302B008
import Cloud.Adaptive.TailP0302B009
import Cloud.Adaptive.TailP0302B010
import Cloud.Adaptive.TailP0302B011
import Cloud.Adaptive.TailP0302B012
import Cloud.Adaptive.TailP0302B013
import Cloud.Adaptive.TailP0302B014
import Cloud.Adaptive.TailP0302B015
import Cloud.Adaptive.TailP0302B016
import Cloud.Adaptive.TailP0302B017
import Cloud.Adaptive.TailP0302B018
import Cloud.Adaptive.TailP0302B019
import Cloud.Adaptive.TailP0302B020
import Cloud.Adaptive.TailP0302B021
import Cloud.Adaptive.TailP0302B022
import Cloud.Adaptive.TailP0302B023
import Cloud.Adaptive.TailP0302B024
import Cloud.Adaptive.TailP0302B025
import Cloud.Adaptive.TailP0302B026
import Cloud.Adaptive.TailP0302B027
import Cloud.Adaptive.TailP0302B028
import Cloud.Adaptive.TailP0302B029
import Cloud.Adaptive.TailP0302B030
import Cloud.Adaptive.TailP0302B031
import Cloud.Adaptive.TailP0302B032
import Cloud.Adaptive.TailP0302B033
import Cloud.Adaptive.TailP0302B034

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0302
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def extra : List Box := inputs TailP0302B000.rows ++ (inputs TailP0302B001.rows ++ (inputs TailP0302B002.rows ++ (inputs TailP0302B003.rows ++ (inputs TailP0302B004.rows ++ (inputs TailP0302B005.rows ++ (inputs TailP0302B006.rows ++ (inputs TailP0302B007.rows ++ (inputs TailP0302B008.rows ++ (inputs TailP0302B009.rows ++ (inputs TailP0302B010.rows ++ (inputs TailP0302B011.rows ++ (inputs TailP0302B012.rows ++ (inputs TailP0302B013.rows ++ (inputs TailP0302B014.rows ++ (inputs TailP0302B015.rows ++ (inputs TailP0302B016.rows ++ (inputs TailP0302B017.rows ++ (inputs TailP0302B018.rows ++ (inputs TailP0302B019.rows ++ (inputs TailP0302B020.rows ++ (inputs TailP0302B021.rows ++ (inputs TailP0302B022.rows ++ (inputs TailP0302B023.rows ++ (inputs TailP0302B024.rows ++ (inputs TailP0302B025.rows ++ (inputs TailP0302B026.rows ++ (inputs TailP0302B027.rows ++ (inputs TailP0302B028.rows ++ (inputs TailP0302B029.rows ++ (inputs TailP0302B030.rows ++ (inputs TailP0302B031.rows ++ (inputs TailP0302B032.rows ++ (inputs TailP0302B033.rows ++ (inputs TailP0302B034.rows ++ ([])))))))))))))))))))))))))))))))))))
theorem checked : Endpoint.boxesCheck (DirectRoute.table firstAdaptiveView 302) (commonBoxes (DirectRoute.table tailAdaptiveView 302) 302 ++ extra) = true := by native_decide
theorem sound : partOK firstAdaptiveView tailAdaptiveView 302 :=
  signed_part checked (append_sound (TailP0302B000.sound) (append_sound (TailP0302B001.sound) (append_sound (TailP0302B002.sound) (append_sound (TailP0302B003.sound) (append_sound (TailP0302B004.sound) (append_sound (TailP0302B005.sound) (append_sound (TailP0302B006.sound) (append_sound (TailP0302B007.sound) (append_sound (TailP0302B008.sound) (append_sound (TailP0302B009.sound) (append_sound (TailP0302B010.sound) (append_sound (TailP0302B011.sound) (append_sound (TailP0302B012.sound) (append_sound (TailP0302B013.sound) (append_sound (TailP0302B014.sound) (append_sound (TailP0302B015.sound) (append_sound (TailP0302B016.sound) (append_sound (TailP0302B017.sound) (append_sound (TailP0302B018.sound) (append_sound (TailP0302B019.sound) (append_sound (TailP0302B020.sound) (append_sound (TailP0302B021.sound) (append_sound (TailP0302B022.sound) (append_sound (TailP0302B023.sound) (append_sound (TailP0302B024.sound) (append_sound (TailP0302B025.sound) (append_sound (TailP0302B026.sound) (append_sound (TailP0302B027.sound) (append_sound (TailP0302B028.sound) (append_sound (TailP0302B029.sound) (append_sound (TailP0302B030.sound) (append_sound (TailP0302B031.sound) (append_sound (TailP0302B032.sound) (append_sound (TailP0302B033.sound) (append_sound (TailP0302B034.sound) (nil_sound tailAdaptiveView))))))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailP0302
