import Cloud.Adaptive.TailP0128
import Cloud.Adaptive.TailP0129
import Cloud.Adaptive.TailP0130
import Cloud.Adaptive.TailP0131
import Cloud.Adaptive.TailP0132
import Cloud.Adaptive.TailP0133
import Cloud.Adaptive.TailP0134
import Cloud.Adaptive.TailP0135
import Cloud.Adaptive.TailP0136
import Cloud.Adaptive.TailP0137
import Cloud.Adaptive.TailP0138
import Cloud.Adaptive.TailP0139
import Cloud.Adaptive.TailP0140
import Cloud.Adaptive.TailP0141
import Cloud.Adaptive.TailP0142
import Cloud.Adaptive.TailP0143
import Cloud.Adaptive.TailP0144
import Cloud.Adaptive.TailP0145
import Cloud.Adaptive.TailP0146
import Cloud.Adaptive.TailP0147
import Cloud.Adaptive.TailP0148
import Cloud.Adaptive.TailP0149
import Cloud.Adaptive.TailP0150
import Cloud.Adaptive.TailP0151
import Cloud.Adaptive.TailP0152
import Cloud.Adaptive.TailP0153
import Cloud.Adaptive.TailP0154
import Cloud.Adaptive.TailP0155
import Cloud.Adaptive.TailP0156
import Cloud.Adaptive.TailP0157
import Cloud.Adaptive.TailP0158
import Cloud.Adaptive.TailP0159

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG04
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0128.sound) (good_cons (TailP0129.sound) (good_cons (TailP0130.sound) (good_cons (TailP0131.sound) (good_cons (TailP0132.sound) (good_cons (TailP0133.sound) (good_cons (TailP0134.sound) (good_cons (TailP0135.sound) (good_cons (TailP0136.sound) (good_cons (TailP0137.sound) (good_cons (TailP0138.sound) (good_cons (TailP0139.sound) (good_cons (TailP0140.sound) (good_cons (TailP0141.sound) (good_cons (TailP0142.sound) (good_cons (TailP0143.sound) (good_cons (TailP0144.sound) (good_cons (TailP0145.sound) (good_cons (TailP0146.sound) (good_cons (TailP0147.sound) (good_cons (TailP0148.sound) (good_cons (TailP0149.sound) (good_cons (TailP0150.sound) (good_cons (TailP0151.sound) (good_cons (TailP0152.sound) (good_cons (TailP0153.sound) (good_cons (TailP0154.sound) (good_cons (TailP0155.sound) (good_cons (TailP0156.sound) (good_cons (TailP0157.sound) (good_cons (TailP0158.sound) (good_cons (TailP0159.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG04
