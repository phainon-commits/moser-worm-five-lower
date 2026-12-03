import Cloud.Adaptive.TailP0928
import Cloud.Adaptive.TailP0929
import Cloud.Adaptive.TailP0930
import Cloud.Adaptive.TailP0931
import Cloud.Adaptive.TailP0932
import Cloud.Adaptive.TailP0933
import Cloud.Adaptive.TailP0934
import Cloud.Adaptive.TailP0935
import Cloud.Adaptive.TailP0936
import Cloud.Adaptive.TailP0937
import Cloud.Adaptive.TailP0938
import Cloud.Adaptive.TailP0939
import Cloud.Adaptive.TailP0940
import Cloud.Adaptive.TailP0941
import Cloud.Adaptive.TailP0942
import Cloud.Adaptive.TailP0943
import Cloud.Adaptive.TailP0944
import Cloud.Adaptive.TailP0945
import Cloud.Adaptive.TailP0946
import Cloud.Adaptive.TailP0947
import Cloud.Adaptive.TailP0948
import Cloud.Adaptive.TailP0949
import Cloud.Adaptive.TailP0950
import Cloud.Adaptive.TailP0951
import Cloud.Adaptive.TailP0952
import Cloud.Adaptive.TailP0953
import Cloud.Adaptive.TailP0954
import Cloud.Adaptive.TailP0955
import Cloud.Adaptive.TailP0956
import Cloud.Adaptive.TailP0957
import Cloud.Adaptive.TailP0958
import Cloud.Adaptive.TailP0959

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG29
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0928.sound) (good_cons (TailP0929.sound) (good_cons (TailP0930.sound) (good_cons (TailP0931.sound) (good_cons (TailP0932.sound) (good_cons (TailP0933.sound) (good_cons (TailP0934.sound) (good_cons (TailP0935.sound) (good_cons (TailP0936.sound) (good_cons (TailP0937.sound) (good_cons (TailP0938.sound) (good_cons (TailP0939.sound) (good_cons (TailP0940.sound) (good_cons (TailP0941.sound) (good_cons (TailP0942.sound) (good_cons (TailP0943.sound) (good_cons (TailP0944.sound) (good_cons (TailP0945.sound) (good_cons (TailP0946.sound) (good_cons (TailP0947.sound) (good_cons (TailP0948.sound) (good_cons (TailP0949.sound) (good_cons (TailP0950.sound) (good_cons (TailP0951.sound) (good_cons (TailP0952.sound) (good_cons (TailP0953.sound) (good_cons (TailP0954.sound) (good_cons (TailP0955.sound) (good_cons (TailP0956.sound) (good_cons (TailP0957.sound) (good_cons (TailP0958.sound) (good_cons (TailP0959.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG29
