import Cloud.Adaptive.TailP0864
import Cloud.Adaptive.TailP0865
import Cloud.Adaptive.TailP0866
import Cloud.Adaptive.TailP0867
import Cloud.Adaptive.TailP0868
import Cloud.Adaptive.TailP0869
import Cloud.Adaptive.TailP0870
import Cloud.Adaptive.TailP0871
import Cloud.Adaptive.TailP0872
import Cloud.Adaptive.TailP0873
import Cloud.Adaptive.TailP0874
import Cloud.Adaptive.TailP0875
import Cloud.Adaptive.TailP0876
import Cloud.Adaptive.TailP0877
import Cloud.Adaptive.TailP0878
import Cloud.Adaptive.TailP0879
import Cloud.Adaptive.TailP0880
import Cloud.Adaptive.TailP0881
import Cloud.Adaptive.TailP0882
import Cloud.Adaptive.TailP0883
import Cloud.Adaptive.TailP0884
import Cloud.Adaptive.TailP0885
import Cloud.Adaptive.TailP0886
import Cloud.Adaptive.TailP0887
import Cloud.Adaptive.TailP0888
import Cloud.Adaptive.TailP0889
import Cloud.Adaptive.TailP0890
import Cloud.Adaptive.TailP0891
import Cloud.Adaptive.TailP0892
import Cloud.Adaptive.TailP0893
import Cloud.Adaptive.TailP0894
import Cloud.Adaptive.TailP0895

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG27
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0864.sound) (good_cons (TailP0865.sound) (good_cons (TailP0866.sound) (good_cons (TailP0867.sound) (good_cons (TailP0868.sound) (good_cons (TailP0869.sound) (good_cons (TailP0870.sound) (good_cons (TailP0871.sound) (good_cons (TailP0872.sound) (good_cons (TailP0873.sound) (good_cons (TailP0874.sound) (good_cons (TailP0875.sound) (good_cons (TailP0876.sound) (good_cons (TailP0877.sound) (good_cons (TailP0878.sound) (good_cons (TailP0879.sound) (good_cons (TailP0880.sound) (good_cons (TailP0881.sound) (good_cons (TailP0882.sound) (good_cons (TailP0883.sound) (good_cons (TailP0884.sound) (good_cons (TailP0885.sound) (good_cons (TailP0886.sound) (good_cons (TailP0887.sound) (good_cons (TailP0888.sound) (good_cons (TailP0889.sound) (good_cons (TailP0890.sound) (good_cons (TailP0891.sound) (good_cons (TailP0892.sound) (good_cons (TailP0893.sound) (good_cons (TailP0894.sound) (good_cons (TailP0895.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG27
