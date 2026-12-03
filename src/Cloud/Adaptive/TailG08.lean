import Cloud.Adaptive.TailP0256
import Cloud.Adaptive.TailP0257
import Cloud.Adaptive.TailP0258
import Cloud.Adaptive.TailP0259
import Cloud.Adaptive.TailP0260
import Cloud.Adaptive.TailP0261
import Cloud.Adaptive.TailP0262
import Cloud.Adaptive.TailP0263
import Cloud.Adaptive.TailP0264
import Cloud.Adaptive.TailP0265
import Cloud.Adaptive.TailP0266
import Cloud.Adaptive.TailP0267
import Cloud.Adaptive.TailP0268
import Cloud.Adaptive.TailP0269
import Cloud.Adaptive.TailP0270
import Cloud.Adaptive.TailP0271
import Cloud.Adaptive.TailP0272
import Cloud.Adaptive.TailP0273
import Cloud.Adaptive.TailP0274
import Cloud.Adaptive.TailP0275
import Cloud.Adaptive.TailP0276
import Cloud.Adaptive.TailP0277
import Cloud.Adaptive.TailP0278
import Cloud.Adaptive.TailP0279
import Cloud.Adaptive.TailP0280
import Cloud.Adaptive.TailP0281
import Cloud.Adaptive.TailP0282
import Cloud.Adaptive.TailP0283
import Cloud.Adaptive.TailP0284
import Cloud.Adaptive.TailP0285
import Cloud.Adaptive.TailP0286
import Cloud.Adaptive.TailP0287

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG08
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0256.sound) (good_cons (TailP0257.sound) (good_cons (TailP0258.sound) (good_cons (TailP0259.sound) (good_cons (TailP0260.sound) (good_cons (TailP0261.sound) (good_cons (TailP0262.sound) (good_cons (TailP0263.sound) (good_cons (TailP0264.sound) (good_cons (TailP0265.sound) (good_cons (TailP0266.sound) (good_cons (TailP0267.sound) (good_cons (TailP0268.sound) (good_cons (TailP0269.sound) (good_cons (TailP0270.sound) (good_cons (TailP0271.sound) (good_cons (TailP0272.sound) (good_cons (TailP0273.sound) (good_cons (TailP0274.sound) (good_cons (TailP0275.sound) (good_cons (TailP0276.sound) (good_cons (TailP0277.sound) (good_cons (TailP0278.sound) (good_cons (TailP0279.sound) (good_cons (TailP0280.sound) (good_cons (TailP0281.sound) (good_cons (TailP0282.sound) (good_cons (TailP0283.sound) (good_cons (TailP0284.sound) (good_cons (TailP0285.sound) (good_cons (TailP0286.sound) (good_cons (TailP0287.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG08
