import Cloud.Adaptive.TailP0224
import Cloud.Adaptive.TailP0225
import Cloud.Adaptive.TailP0226
import Cloud.Adaptive.TailP0227
import Cloud.Adaptive.TailP0228
import Cloud.Adaptive.TailP0229
import Cloud.Adaptive.TailP0230
import Cloud.Adaptive.TailP0231
import Cloud.Adaptive.TailP0232
import Cloud.Adaptive.TailP0233
import Cloud.Adaptive.TailP0234
import Cloud.Adaptive.TailP0235
import Cloud.Adaptive.TailP0236
import Cloud.Adaptive.TailP0237
import Cloud.Adaptive.TailP0238
import Cloud.Adaptive.TailP0239
import Cloud.Adaptive.TailP0240
import Cloud.Adaptive.TailP0241
import Cloud.Adaptive.TailP0242
import Cloud.Adaptive.TailP0243
import Cloud.Adaptive.TailP0244
import Cloud.Adaptive.TailP0245
import Cloud.Adaptive.TailP0246
import Cloud.Adaptive.TailP0247
import Cloud.Adaptive.TailP0248
import Cloud.Adaptive.TailP0249
import Cloud.Adaptive.TailP0250
import Cloud.Adaptive.TailP0251
import Cloud.Adaptive.TailP0252
import Cloud.Adaptive.TailP0253
import Cloud.Adaptive.TailP0254
import Cloud.Adaptive.TailP0255

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG07
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0224.sound) (good_cons (TailP0225.sound) (good_cons (TailP0226.sound) (good_cons (TailP0227.sound) (good_cons (TailP0228.sound) (good_cons (TailP0229.sound) (good_cons (TailP0230.sound) (good_cons (TailP0231.sound) (good_cons (TailP0232.sound) (good_cons (TailP0233.sound) (good_cons (TailP0234.sound) (good_cons (TailP0235.sound) (good_cons (TailP0236.sound) (good_cons (TailP0237.sound) (good_cons (TailP0238.sound) (good_cons (TailP0239.sound) (good_cons (TailP0240.sound) (good_cons (TailP0241.sound) (good_cons (TailP0242.sound) (good_cons (TailP0243.sound) (good_cons (TailP0244.sound) (good_cons (TailP0245.sound) (good_cons (TailP0246.sound) (good_cons (TailP0247.sound) (good_cons (TailP0248.sound) (good_cons (TailP0249.sound) (good_cons (TailP0250.sound) (good_cons (TailP0251.sound) (good_cons (TailP0252.sound) (good_cons (TailP0253.sound) (good_cons (TailP0254.sound) (good_cons (TailP0255.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG07
