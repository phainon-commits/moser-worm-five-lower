import Cloud.Adaptive.TailP0992
import Cloud.Adaptive.TailP0993
import Cloud.Adaptive.TailP0994
import Cloud.Adaptive.TailP0995
import Cloud.Adaptive.TailP0996
import Cloud.Adaptive.TailP0997
import Cloud.Adaptive.TailP0998
import Cloud.Adaptive.TailP0999
import Cloud.Adaptive.TailP1000
import Cloud.Adaptive.TailP1001
import Cloud.Adaptive.TailP1002
import Cloud.Adaptive.TailP1003
import Cloud.Adaptive.TailP1004
import Cloud.Adaptive.TailP1005
import Cloud.Adaptive.TailP1006
import Cloud.Adaptive.TailP1007
import Cloud.Adaptive.TailP1008
import Cloud.Adaptive.TailP1009
import Cloud.Adaptive.TailP1010
import Cloud.Adaptive.TailP1011
import Cloud.Adaptive.TailP1012
import Cloud.Adaptive.TailP1013
import Cloud.Adaptive.TailP1014
import Cloud.Adaptive.TailP1015
import Cloud.Adaptive.TailP1016
import Cloud.Adaptive.TailP1017
import Cloud.Adaptive.TailP1018
import Cloud.Adaptive.TailP1019
import Cloud.Adaptive.TailP1020
import Cloud.Adaptive.TailP1021
import Cloud.Adaptive.TailP1022
import Cloud.Adaptive.TailP1023

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG31
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0992.sound) (good_cons (TailP0993.sound) (good_cons (TailP0994.sound) (good_cons (TailP0995.sound) (good_cons (TailP0996.sound) (good_cons (TailP0997.sound) (good_cons (TailP0998.sound) (good_cons (TailP0999.sound) (good_cons (TailP1000.sound) (good_cons (TailP1001.sound) (good_cons (TailP1002.sound) (good_cons (TailP1003.sound) (good_cons (TailP1004.sound) (good_cons (TailP1005.sound) (good_cons (TailP1006.sound) (good_cons (TailP1007.sound) (good_cons (TailP1008.sound) (good_cons (TailP1009.sound) (good_cons (TailP1010.sound) (good_cons (TailP1011.sound) (good_cons (TailP1012.sound) (good_cons (TailP1013.sound) (good_cons (TailP1014.sound) (good_cons (TailP1015.sound) (good_cons (TailP1016.sound) (good_cons (TailP1017.sound) (good_cons (TailP1018.sound) (good_cons (TailP1019.sound) (good_cons (TailP1020.sound) (good_cons (TailP1021.sound) (good_cons (TailP1022.sound) (good_cons (TailP1023.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG31
