import Cloud.Adaptive.FirstP0352
import Cloud.Adaptive.FirstP0353
import Cloud.Adaptive.FirstP0354
import Cloud.Adaptive.FirstP0355
import Cloud.Adaptive.FirstP0356
import Cloud.Adaptive.FirstP0357
import Cloud.Adaptive.FirstP0358
import Cloud.Adaptive.FirstP0359
import Cloud.Adaptive.FirstP0360
import Cloud.Adaptive.FirstP0361
import Cloud.Adaptive.FirstP0362
import Cloud.Adaptive.FirstP0363
import Cloud.Adaptive.FirstP0364
import Cloud.Adaptive.FirstP0365
import Cloud.Adaptive.FirstP0366
import Cloud.Adaptive.FirstP0367
import Cloud.Adaptive.FirstP0368
import Cloud.Adaptive.FirstP0369
import Cloud.Adaptive.FirstP0370
import Cloud.Adaptive.FirstP0371
import Cloud.Adaptive.FirstP0372
import Cloud.Adaptive.FirstP0373
import Cloud.Adaptive.FirstP0374
import Cloud.Adaptive.FirstP0375
import Cloud.Adaptive.FirstP0376
import Cloud.Adaptive.FirstP0377
import Cloud.Adaptive.FirstP0378
import Cloud.Adaptive.FirstP0379
import Cloud.Adaptive.FirstP0380
import Cloud.Adaptive.FirstP0381
import Cloud.Adaptive.FirstP0382
import Cloud.Adaptive.FirstP0383

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG11
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0352.sound) (good_cons (FirstP0353.sound) (good_cons (FirstP0354.sound) (good_cons (FirstP0355.sound) (good_cons (FirstP0356.sound) (good_cons (FirstP0357.sound) (good_cons (FirstP0358.sound) (good_cons (FirstP0359.sound) (good_cons (FirstP0360.sound) (good_cons (FirstP0361.sound) (good_cons (FirstP0362.sound) (good_cons (FirstP0363.sound) (good_cons (FirstP0364.sound) (good_cons (FirstP0365.sound) (good_cons (FirstP0366.sound) (good_cons (FirstP0367.sound) (good_cons (FirstP0368.sound) (good_cons (FirstP0369.sound) (good_cons (FirstP0370.sound) (good_cons (FirstP0371.sound) (good_cons (FirstP0372.sound) (good_cons (FirstP0373.sound) (good_cons (FirstP0374.sound) (good_cons (FirstP0375.sound) (good_cons (FirstP0376.sound) (good_cons (FirstP0377.sound) (good_cons (FirstP0378.sound) (good_cons (FirstP0379.sound) (good_cons (FirstP0380.sound) (good_cons (FirstP0381.sound) (good_cons (FirstP0382.sound) (good_cons (FirstP0383.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG11
