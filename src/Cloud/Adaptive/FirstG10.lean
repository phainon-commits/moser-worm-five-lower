import Cloud.Adaptive.FirstP0320
import Cloud.Adaptive.FirstP0321
import Cloud.Adaptive.FirstP0322
import Cloud.Adaptive.FirstP0323
import Cloud.Adaptive.FirstP0324
import Cloud.Adaptive.FirstP0325
import Cloud.Adaptive.FirstP0326
import Cloud.Adaptive.FirstP0327
import Cloud.Adaptive.FirstP0328
import Cloud.Adaptive.FirstP0329
import Cloud.Adaptive.FirstP0330
import Cloud.Adaptive.FirstP0331
import Cloud.Adaptive.FirstP0332
import Cloud.Adaptive.FirstP0333
import Cloud.Adaptive.FirstP0334
import Cloud.Adaptive.FirstP0335
import Cloud.Adaptive.FirstP0336
import Cloud.Adaptive.FirstP0337
import Cloud.Adaptive.FirstP0338
import Cloud.Adaptive.FirstP0339
import Cloud.Adaptive.FirstP0340
import Cloud.Adaptive.FirstP0341
import Cloud.Adaptive.FirstP0342
import Cloud.Adaptive.FirstP0343
import Cloud.Adaptive.FirstP0344
import Cloud.Adaptive.FirstP0345
import Cloud.Adaptive.FirstP0346
import Cloud.Adaptive.FirstP0347
import Cloud.Adaptive.FirstP0348
import Cloud.Adaptive.FirstP0349
import Cloud.Adaptive.FirstP0350
import Cloud.Adaptive.FirstP0351

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG10
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0320.sound) (good_cons (FirstP0321.sound) (good_cons (FirstP0322.sound) (good_cons (FirstP0323.sound) (good_cons (FirstP0324.sound) (good_cons (FirstP0325.sound) (good_cons (FirstP0326.sound) (good_cons (FirstP0327.sound) (good_cons (FirstP0328.sound) (good_cons (FirstP0329.sound) (good_cons (FirstP0330.sound) (good_cons (FirstP0331.sound) (good_cons (FirstP0332.sound) (good_cons (FirstP0333.sound) (good_cons (FirstP0334.sound) (good_cons (FirstP0335.sound) (good_cons (FirstP0336.sound) (good_cons (FirstP0337.sound) (good_cons (FirstP0338.sound) (good_cons (FirstP0339.sound) (good_cons (FirstP0340.sound) (good_cons (FirstP0341.sound) (good_cons (FirstP0342.sound) (good_cons (FirstP0343.sound) (good_cons (FirstP0344.sound) (good_cons (FirstP0345.sound) (good_cons (FirstP0346.sound) (good_cons (FirstP0347.sound) (good_cons (FirstP0348.sound) (good_cons (FirstP0349.sound) (good_cons (FirstP0350.sound) (good_cons (FirstP0351.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG10
