import Cloud.Adaptive.TailP0320
import Cloud.Adaptive.TailP0321
import Cloud.Adaptive.TailP0322
import Cloud.Adaptive.TailP0323
import Cloud.Adaptive.TailP0324
import Cloud.Adaptive.TailP0325
import Cloud.Adaptive.TailP0326
import Cloud.Adaptive.TailP0327
import Cloud.Adaptive.TailP0328
import Cloud.Adaptive.TailP0329
import Cloud.Adaptive.TailP0330
import Cloud.Adaptive.TailP0331
import Cloud.Adaptive.TailP0332
import Cloud.Adaptive.TailP0333
import Cloud.Adaptive.TailP0334
import Cloud.Adaptive.TailP0335
import Cloud.Adaptive.TailP0336
import Cloud.Adaptive.TailP0337
import Cloud.Adaptive.TailP0338
import Cloud.Adaptive.TailP0339
import Cloud.Adaptive.TailP0340
import Cloud.Adaptive.TailP0341
import Cloud.Adaptive.TailP0342
import Cloud.Adaptive.TailP0343
import Cloud.Adaptive.TailP0344
import Cloud.Adaptive.TailP0345
import Cloud.Adaptive.TailP0346
import Cloud.Adaptive.TailP0347
import Cloud.Adaptive.TailP0348
import Cloud.Adaptive.TailP0349
import Cloud.Adaptive.TailP0350
import Cloud.Adaptive.TailP0351

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG10
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0320.sound) (good_cons (TailP0321.sound) (good_cons (TailP0322.sound) (good_cons (TailP0323.sound) (good_cons (TailP0324.sound) (good_cons (TailP0325.sound) (good_cons (TailP0326.sound) (good_cons (TailP0327.sound) (good_cons (TailP0328.sound) (good_cons (TailP0329.sound) (good_cons (TailP0330.sound) (good_cons (TailP0331.sound) (good_cons (TailP0332.sound) (good_cons (TailP0333.sound) (good_cons (TailP0334.sound) (good_cons (TailP0335.sound) (good_cons (TailP0336.sound) (good_cons (TailP0337.sound) (good_cons (TailP0338.sound) (good_cons (TailP0339.sound) (good_cons (TailP0340.sound) (good_cons (TailP0341.sound) (good_cons (TailP0342.sound) (good_cons (TailP0343.sound) (good_cons (TailP0344.sound) (good_cons (TailP0345.sound) (good_cons (TailP0346.sound) (good_cons (TailP0347.sound) (good_cons (TailP0348.sound) (good_cons (TailP0349.sound) (good_cons (TailP0350.sound) (good_cons (TailP0351.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG10
