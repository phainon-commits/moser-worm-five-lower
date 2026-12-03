import Cloud.Adaptive.TailP0000
import Cloud.Adaptive.TailP0001
import Cloud.Adaptive.TailP0002
import Cloud.Adaptive.TailP0003
import Cloud.Adaptive.TailP0004
import Cloud.Adaptive.TailP0005
import Cloud.Adaptive.TailP0006
import Cloud.Adaptive.TailP0007
import Cloud.Adaptive.TailP0008
import Cloud.Adaptive.TailP0009
import Cloud.Adaptive.TailP0010
import Cloud.Adaptive.TailP0011
import Cloud.Adaptive.TailP0012
import Cloud.Adaptive.TailP0013
import Cloud.Adaptive.TailP0014
import Cloud.Adaptive.TailP0015
import Cloud.Adaptive.TailP0016
import Cloud.Adaptive.TailP0017
import Cloud.Adaptive.TailP0018
import Cloud.Adaptive.TailP0019
import Cloud.Adaptive.TailP0020
import Cloud.Adaptive.TailP0021
import Cloud.Adaptive.TailP0022
import Cloud.Adaptive.TailP0023
import Cloud.Adaptive.TailP0024
import Cloud.Adaptive.TailP0025
import Cloud.Adaptive.TailP0026
import Cloud.Adaptive.TailP0027
import Cloud.Adaptive.TailP0028
import Cloud.Adaptive.TailP0029
import Cloud.Adaptive.TailP0030
import Cloud.Adaptive.TailP0031

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG00
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0000.sound) (good_cons (TailP0001.sound) (good_cons (TailP0002.sound) (good_cons (TailP0003.sound) (good_cons (TailP0004.sound) (good_cons (TailP0005.sound) (good_cons (TailP0006.sound) (good_cons (TailP0007.sound) (good_cons (TailP0008.sound) (good_cons (TailP0009.sound) (good_cons (TailP0010.sound) (good_cons (TailP0011.sound) (good_cons (TailP0012.sound) (good_cons (TailP0013.sound) (good_cons (TailP0014.sound) (good_cons (TailP0015.sound) (good_cons (TailP0016.sound) (good_cons (TailP0017.sound) (good_cons (TailP0018.sound) (good_cons (TailP0019.sound) (good_cons (TailP0020.sound) (good_cons (TailP0021.sound) (good_cons (TailP0022.sound) (good_cons (TailP0023.sound) (good_cons (TailP0024.sound) (good_cons (TailP0025.sound) (good_cons (TailP0026.sound) (good_cons (TailP0027.sound) (good_cons (TailP0028.sound) (good_cons (TailP0029.sound) (good_cons (TailP0030.sound) (good_cons (TailP0031.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG00
