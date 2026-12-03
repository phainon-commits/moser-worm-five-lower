import Cloud.Adaptive.TailP0896
import Cloud.Adaptive.TailP0897
import Cloud.Adaptive.TailP0898
import Cloud.Adaptive.TailP0899
import Cloud.Adaptive.TailP0900
import Cloud.Adaptive.TailP0901
import Cloud.Adaptive.TailP0902
import Cloud.Adaptive.TailP0903
import Cloud.Adaptive.TailP0904
import Cloud.Adaptive.TailP0905
import Cloud.Adaptive.TailP0906
import Cloud.Adaptive.TailP0907
import Cloud.Adaptive.TailP0908
import Cloud.Adaptive.TailP0909
import Cloud.Adaptive.TailP0910
import Cloud.Adaptive.TailP0911
import Cloud.Adaptive.TailP0912
import Cloud.Adaptive.TailP0913
import Cloud.Adaptive.TailP0914
import Cloud.Adaptive.TailP0915
import Cloud.Adaptive.TailP0916
import Cloud.Adaptive.TailP0917
import Cloud.Adaptive.TailP0918
import Cloud.Adaptive.TailP0919
import Cloud.Adaptive.TailP0920
import Cloud.Adaptive.TailP0921
import Cloud.Adaptive.TailP0922
import Cloud.Adaptive.TailP0923
import Cloud.Adaptive.TailP0924
import Cloud.Adaptive.TailP0925
import Cloud.Adaptive.TailP0926
import Cloud.Adaptive.TailP0927

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG28
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0896.sound) (good_cons (TailP0897.sound) (good_cons (TailP0898.sound) (good_cons (TailP0899.sound) (good_cons (TailP0900.sound) (good_cons (TailP0901.sound) (good_cons (TailP0902.sound) (good_cons (TailP0903.sound) (good_cons (TailP0904.sound) (good_cons (TailP0905.sound) (good_cons (TailP0906.sound) (good_cons (TailP0907.sound) (good_cons (TailP0908.sound) (good_cons (TailP0909.sound) (good_cons (TailP0910.sound) (good_cons (TailP0911.sound) (good_cons (TailP0912.sound) (good_cons (TailP0913.sound) (good_cons (TailP0914.sound) (good_cons (TailP0915.sound) (good_cons (TailP0916.sound) (good_cons (TailP0917.sound) (good_cons (TailP0918.sound) (good_cons (TailP0919.sound) (good_cons (TailP0920.sound) (good_cons (TailP0921.sound) (good_cons (TailP0922.sound) (good_cons (TailP0923.sound) (good_cons (TailP0924.sound) (good_cons (TailP0925.sound) (good_cons (TailP0926.sound) (good_cons (TailP0927.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG28
