import Cloud.Adaptive.FirstP0256
import Cloud.Adaptive.FirstP0257
import Cloud.Adaptive.FirstP0258
import Cloud.Adaptive.FirstP0259
import Cloud.Adaptive.FirstP0260
import Cloud.Adaptive.FirstP0261
import Cloud.Adaptive.FirstP0262
import Cloud.Adaptive.FirstP0263
import Cloud.Adaptive.FirstP0264
import Cloud.Adaptive.FirstP0265
import Cloud.Adaptive.FirstP0266
import Cloud.Adaptive.FirstP0267
import Cloud.Adaptive.FirstP0268
import Cloud.Adaptive.FirstP0269
import Cloud.Adaptive.FirstP0270
import Cloud.Adaptive.FirstP0271
import Cloud.Adaptive.FirstP0272
import Cloud.Adaptive.FirstP0273
import Cloud.Adaptive.FirstP0274
import Cloud.Adaptive.FirstP0275
import Cloud.Adaptive.FirstP0276
import Cloud.Adaptive.FirstP0277
import Cloud.Adaptive.FirstP0278
import Cloud.Adaptive.FirstP0279
import Cloud.Adaptive.FirstP0280
import Cloud.Adaptive.FirstP0281
import Cloud.Adaptive.FirstP0282
import Cloud.Adaptive.FirstP0283
import Cloud.Adaptive.FirstP0284
import Cloud.Adaptive.FirstP0285
import Cloud.Adaptive.FirstP0286
import Cloud.Adaptive.FirstP0287

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG08
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0256.sound) (good_cons (FirstP0257.sound) (good_cons (FirstP0258.sound) (good_cons (FirstP0259.sound) (good_cons (FirstP0260.sound) (good_cons (FirstP0261.sound) (good_cons (FirstP0262.sound) (good_cons (FirstP0263.sound) (good_cons (FirstP0264.sound) (good_cons (FirstP0265.sound) (good_cons (FirstP0266.sound) (good_cons (FirstP0267.sound) (good_cons (FirstP0268.sound) (good_cons (FirstP0269.sound) (good_cons (FirstP0270.sound) (good_cons (FirstP0271.sound) (good_cons (FirstP0272.sound) (good_cons (FirstP0273.sound) (good_cons (FirstP0274.sound) (good_cons (FirstP0275.sound) (good_cons (FirstP0276.sound) (good_cons (FirstP0277.sound) (good_cons (FirstP0278.sound) (good_cons (FirstP0279.sound) (good_cons (FirstP0280.sound) (good_cons (FirstP0281.sound) (good_cons (FirstP0282.sound) (good_cons (FirstP0283.sound) (good_cons (FirstP0284.sound) (good_cons (FirstP0285.sound) (good_cons (FirstP0286.sound) (good_cons (FirstP0287.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG08
