import Cloud.Adaptive.FirstP0864
import Cloud.Adaptive.FirstP0865
import Cloud.Adaptive.FirstP0866
import Cloud.Adaptive.FirstP0867
import Cloud.Adaptive.FirstP0868
import Cloud.Adaptive.FirstP0869
import Cloud.Adaptive.FirstP0870
import Cloud.Adaptive.FirstP0871
import Cloud.Adaptive.FirstP0872
import Cloud.Adaptive.FirstP0873
import Cloud.Adaptive.FirstP0874
import Cloud.Adaptive.FirstP0875
import Cloud.Adaptive.FirstP0876
import Cloud.Adaptive.FirstP0877
import Cloud.Adaptive.FirstP0878
import Cloud.Adaptive.FirstP0879
import Cloud.Adaptive.FirstP0880
import Cloud.Adaptive.FirstP0881
import Cloud.Adaptive.FirstP0882
import Cloud.Adaptive.FirstP0883
import Cloud.Adaptive.FirstP0884
import Cloud.Adaptive.FirstP0885
import Cloud.Adaptive.FirstP0886
import Cloud.Adaptive.FirstP0887
import Cloud.Adaptive.FirstP0888
import Cloud.Adaptive.FirstP0889
import Cloud.Adaptive.FirstP0890
import Cloud.Adaptive.FirstP0891
import Cloud.Adaptive.FirstP0892
import Cloud.Adaptive.FirstP0893
import Cloud.Adaptive.FirstP0894
import Cloud.Adaptive.FirstP0895

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG27
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0864.sound) (good_cons (FirstP0865.sound) (good_cons (FirstP0866.sound) (good_cons (FirstP0867.sound) (good_cons (FirstP0868.sound) (good_cons (FirstP0869.sound) (good_cons (FirstP0870.sound) (good_cons (FirstP0871.sound) (good_cons (FirstP0872.sound) (good_cons (FirstP0873.sound) (good_cons (FirstP0874.sound) (good_cons (FirstP0875.sound) (good_cons (FirstP0876.sound) (good_cons (FirstP0877.sound) (good_cons (FirstP0878.sound) (good_cons (FirstP0879.sound) (good_cons (FirstP0880.sound) (good_cons (FirstP0881.sound) (good_cons (FirstP0882.sound) (good_cons (FirstP0883.sound) (good_cons (FirstP0884.sound) (good_cons (FirstP0885.sound) (good_cons (FirstP0886.sound) (good_cons (FirstP0887.sound) (good_cons (FirstP0888.sound) (good_cons (FirstP0889.sound) (good_cons (FirstP0890.sound) (good_cons (FirstP0891.sound) (good_cons (FirstP0892.sound) (good_cons (FirstP0893.sound) (good_cons (FirstP0894.sound) (good_cons (FirstP0895.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG27
