import Cloud.Adaptive.FirstP0896
import Cloud.Adaptive.FirstP0897
import Cloud.Adaptive.FirstP0898
import Cloud.Adaptive.FirstP0899
import Cloud.Adaptive.FirstP0900
import Cloud.Adaptive.FirstP0901
import Cloud.Adaptive.FirstP0902
import Cloud.Adaptive.FirstP0903
import Cloud.Adaptive.FirstP0904
import Cloud.Adaptive.FirstP0905
import Cloud.Adaptive.FirstP0906
import Cloud.Adaptive.FirstP0907
import Cloud.Adaptive.FirstP0908
import Cloud.Adaptive.FirstP0909
import Cloud.Adaptive.FirstP0910
import Cloud.Adaptive.FirstP0911
import Cloud.Adaptive.FirstP0912
import Cloud.Adaptive.FirstP0913
import Cloud.Adaptive.FirstP0914
import Cloud.Adaptive.FirstP0915
import Cloud.Adaptive.FirstP0916
import Cloud.Adaptive.FirstP0917
import Cloud.Adaptive.FirstP0918
import Cloud.Adaptive.FirstP0919
import Cloud.Adaptive.FirstP0920
import Cloud.Adaptive.FirstP0921
import Cloud.Adaptive.FirstP0922
import Cloud.Adaptive.FirstP0923
import Cloud.Adaptive.FirstP0924
import Cloud.Adaptive.FirstP0925
import Cloud.Adaptive.FirstP0926
import Cloud.Adaptive.FirstP0927

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG28
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0896.sound) (good_cons (FirstP0897.sound) (good_cons (FirstP0898.sound) (good_cons (FirstP0899.sound) (good_cons (FirstP0900.sound) (good_cons (FirstP0901.sound) (good_cons (FirstP0902.sound) (good_cons (FirstP0903.sound) (good_cons (FirstP0904.sound) (good_cons (FirstP0905.sound) (good_cons (FirstP0906.sound) (good_cons (FirstP0907.sound) (good_cons (FirstP0908.sound) (good_cons (FirstP0909.sound) (good_cons (FirstP0910.sound) (good_cons (FirstP0911.sound) (good_cons (FirstP0912.sound) (good_cons (FirstP0913.sound) (good_cons (FirstP0914.sound) (good_cons (FirstP0915.sound) (good_cons (FirstP0916.sound) (good_cons (FirstP0917.sound) (good_cons (FirstP0918.sound) (good_cons (FirstP0919.sound) (good_cons (FirstP0920.sound) (good_cons (FirstP0921.sound) (good_cons (FirstP0922.sound) (good_cons (FirstP0923.sound) (good_cons (FirstP0924.sound) (good_cons (FirstP0925.sound) (good_cons (FirstP0926.sound) (good_cons (FirstP0927.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG28
