import Cloud.Adaptive.TailP0416
import Cloud.Adaptive.TailP0417
import Cloud.Adaptive.TailP0418
import Cloud.Adaptive.TailP0419
import Cloud.Adaptive.TailP0420
import Cloud.Adaptive.TailP0421
import Cloud.Adaptive.TailP0422
import Cloud.Adaptive.TailP0423
import Cloud.Adaptive.TailP0424
import Cloud.Adaptive.TailP0425
import Cloud.Adaptive.TailP0426
import Cloud.Adaptive.TailP0427
import Cloud.Adaptive.TailP0428
import Cloud.Adaptive.TailP0429
import Cloud.Adaptive.TailP0430
import Cloud.Adaptive.TailP0431
import Cloud.Adaptive.TailP0432
import Cloud.Adaptive.TailP0433
import Cloud.Adaptive.TailP0434
import Cloud.Adaptive.TailP0435
import Cloud.Adaptive.TailP0436
import Cloud.Adaptive.TailP0437
import Cloud.Adaptive.TailP0438
import Cloud.Adaptive.TailP0439
import Cloud.Adaptive.TailP0440
import Cloud.Adaptive.TailP0441
import Cloud.Adaptive.TailP0442
import Cloud.Adaptive.TailP0443
import Cloud.Adaptive.TailP0444
import Cloud.Adaptive.TailP0445
import Cloud.Adaptive.TailP0446
import Cloud.Adaptive.TailP0447

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG13
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0416.sound) (good_cons (TailP0417.sound) (good_cons (TailP0418.sound) (good_cons (TailP0419.sound) (good_cons (TailP0420.sound) (good_cons (TailP0421.sound) (good_cons (TailP0422.sound) (good_cons (TailP0423.sound) (good_cons (TailP0424.sound) (good_cons (TailP0425.sound) (good_cons (TailP0426.sound) (good_cons (TailP0427.sound) (good_cons (TailP0428.sound) (good_cons (TailP0429.sound) (good_cons (TailP0430.sound) (good_cons (TailP0431.sound) (good_cons (TailP0432.sound) (good_cons (TailP0433.sound) (good_cons (TailP0434.sound) (good_cons (TailP0435.sound) (good_cons (TailP0436.sound) (good_cons (TailP0437.sound) (good_cons (TailP0438.sound) (good_cons (TailP0439.sound) (good_cons (TailP0440.sound) (good_cons (TailP0441.sound) (good_cons (TailP0442.sound) (good_cons (TailP0443.sound) (good_cons (TailP0444.sound) (good_cons (TailP0445.sound) (good_cons (TailP0446.sound) (good_cons (TailP0447.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG13
