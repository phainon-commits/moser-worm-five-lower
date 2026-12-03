import Cloud.Adaptive.TailP0832
import Cloud.Adaptive.TailP0833
import Cloud.Adaptive.TailP0834
import Cloud.Adaptive.TailP0835
import Cloud.Adaptive.TailP0836
import Cloud.Adaptive.TailP0837
import Cloud.Adaptive.TailP0838
import Cloud.Adaptive.TailP0839
import Cloud.Adaptive.TailP0840
import Cloud.Adaptive.TailP0841
import Cloud.Adaptive.TailP0842
import Cloud.Adaptive.TailP0843
import Cloud.Adaptive.TailP0844
import Cloud.Adaptive.TailP0845
import Cloud.Adaptive.TailP0846
import Cloud.Adaptive.TailP0847
import Cloud.Adaptive.TailP0848
import Cloud.Adaptive.TailP0849
import Cloud.Adaptive.TailP0850
import Cloud.Adaptive.TailP0851
import Cloud.Adaptive.TailP0852
import Cloud.Adaptive.TailP0853
import Cloud.Adaptive.TailP0854
import Cloud.Adaptive.TailP0855
import Cloud.Adaptive.TailP0856
import Cloud.Adaptive.TailP0857
import Cloud.Adaptive.TailP0858
import Cloud.Adaptive.TailP0859
import Cloud.Adaptive.TailP0860
import Cloud.Adaptive.TailP0861
import Cloud.Adaptive.TailP0862
import Cloud.Adaptive.TailP0863

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG26
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0832.sound) (good_cons (TailP0833.sound) (good_cons (TailP0834.sound) (good_cons (TailP0835.sound) (good_cons (TailP0836.sound) (good_cons (TailP0837.sound) (good_cons (TailP0838.sound) (good_cons (TailP0839.sound) (good_cons (TailP0840.sound) (good_cons (TailP0841.sound) (good_cons (TailP0842.sound) (good_cons (TailP0843.sound) (good_cons (TailP0844.sound) (good_cons (TailP0845.sound) (good_cons (TailP0846.sound) (good_cons (TailP0847.sound) (good_cons (TailP0848.sound) (good_cons (TailP0849.sound) (good_cons (TailP0850.sound) (good_cons (TailP0851.sound) (good_cons (TailP0852.sound) (good_cons (TailP0853.sound) (good_cons (TailP0854.sound) (good_cons (TailP0855.sound) (good_cons (TailP0856.sound) (good_cons (TailP0857.sound) (good_cons (TailP0858.sound) (good_cons (TailP0859.sound) (good_cons (TailP0860.sound) (good_cons (TailP0861.sound) (good_cons (TailP0862.sound) (good_cons (TailP0863.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG26
