import Cloud.Adaptive.FirstP0224
import Cloud.Adaptive.FirstP0225
import Cloud.Adaptive.FirstP0226
import Cloud.Adaptive.FirstP0227
import Cloud.Adaptive.FirstP0228
import Cloud.Adaptive.FirstP0229
import Cloud.Adaptive.FirstP0230
import Cloud.Adaptive.FirstP0231
import Cloud.Adaptive.FirstP0232
import Cloud.Adaptive.FirstP0233
import Cloud.Adaptive.FirstP0234
import Cloud.Adaptive.FirstP0235
import Cloud.Adaptive.FirstP0236
import Cloud.Adaptive.FirstP0237
import Cloud.Adaptive.FirstP0238
import Cloud.Adaptive.FirstP0239
import Cloud.Adaptive.FirstP0240
import Cloud.Adaptive.FirstP0241
import Cloud.Adaptive.FirstP0242
import Cloud.Adaptive.FirstP0243
import Cloud.Adaptive.FirstP0244
import Cloud.Adaptive.FirstP0245
import Cloud.Adaptive.FirstP0246
import Cloud.Adaptive.FirstP0247
import Cloud.Adaptive.FirstP0248
import Cloud.Adaptive.FirstP0249
import Cloud.Adaptive.FirstP0250
import Cloud.Adaptive.FirstP0251
import Cloud.Adaptive.FirstP0252
import Cloud.Adaptive.FirstP0253
import Cloud.Adaptive.FirstP0254
import Cloud.Adaptive.FirstP0255

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG07
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0224.sound) (good_cons (FirstP0225.sound) (good_cons (FirstP0226.sound) (good_cons (FirstP0227.sound) (good_cons (FirstP0228.sound) (good_cons (FirstP0229.sound) (good_cons (FirstP0230.sound) (good_cons (FirstP0231.sound) (good_cons (FirstP0232.sound) (good_cons (FirstP0233.sound) (good_cons (FirstP0234.sound) (good_cons (FirstP0235.sound) (good_cons (FirstP0236.sound) (good_cons (FirstP0237.sound) (good_cons (FirstP0238.sound) (good_cons (FirstP0239.sound) (good_cons (FirstP0240.sound) (good_cons (FirstP0241.sound) (good_cons (FirstP0242.sound) (good_cons (FirstP0243.sound) (good_cons (FirstP0244.sound) (good_cons (FirstP0245.sound) (good_cons (FirstP0246.sound) (good_cons (FirstP0247.sound) (good_cons (FirstP0248.sound) (good_cons (FirstP0249.sound) (good_cons (FirstP0250.sound) (good_cons (FirstP0251.sound) (good_cons (FirstP0252.sound) (good_cons (FirstP0253.sound) (good_cons (FirstP0254.sound) (good_cons (FirstP0255.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG07
