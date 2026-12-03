import Cloud.Adaptive.FirstP0928
import Cloud.Adaptive.FirstP0929
import Cloud.Adaptive.FirstP0930
import Cloud.Adaptive.FirstP0931
import Cloud.Adaptive.FirstP0932
import Cloud.Adaptive.FirstP0933
import Cloud.Adaptive.FirstP0934
import Cloud.Adaptive.FirstP0935
import Cloud.Adaptive.FirstP0936
import Cloud.Adaptive.FirstP0937
import Cloud.Adaptive.FirstP0938
import Cloud.Adaptive.FirstP0939
import Cloud.Adaptive.FirstP0940
import Cloud.Adaptive.FirstP0941
import Cloud.Adaptive.FirstP0942
import Cloud.Adaptive.FirstP0943
import Cloud.Adaptive.FirstP0944
import Cloud.Adaptive.FirstP0945
import Cloud.Adaptive.FirstP0946
import Cloud.Adaptive.FirstP0947
import Cloud.Adaptive.FirstP0948
import Cloud.Adaptive.FirstP0949
import Cloud.Adaptive.FirstP0950
import Cloud.Adaptive.FirstP0951
import Cloud.Adaptive.FirstP0952
import Cloud.Adaptive.FirstP0953
import Cloud.Adaptive.FirstP0954
import Cloud.Adaptive.FirstP0955
import Cloud.Adaptive.FirstP0956
import Cloud.Adaptive.FirstP0957
import Cloud.Adaptive.FirstP0958
import Cloud.Adaptive.FirstP0959

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG29
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0928.sound) (good_cons (FirstP0929.sound) (good_cons (FirstP0930.sound) (good_cons (FirstP0931.sound) (good_cons (FirstP0932.sound) (good_cons (FirstP0933.sound) (good_cons (FirstP0934.sound) (good_cons (FirstP0935.sound) (good_cons (FirstP0936.sound) (good_cons (FirstP0937.sound) (good_cons (FirstP0938.sound) (good_cons (FirstP0939.sound) (good_cons (FirstP0940.sound) (good_cons (FirstP0941.sound) (good_cons (FirstP0942.sound) (good_cons (FirstP0943.sound) (good_cons (FirstP0944.sound) (good_cons (FirstP0945.sound) (good_cons (FirstP0946.sound) (good_cons (FirstP0947.sound) (good_cons (FirstP0948.sound) (good_cons (FirstP0949.sound) (good_cons (FirstP0950.sound) (good_cons (FirstP0951.sound) (good_cons (FirstP0952.sound) (good_cons (FirstP0953.sound) (good_cons (FirstP0954.sound) (good_cons (FirstP0955.sound) (good_cons (FirstP0956.sound) (good_cons (FirstP0957.sound) (good_cons (FirstP0958.sound) (good_cons (FirstP0959.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG29
