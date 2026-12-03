import Cloud.Adaptive.FirstP0128
import Cloud.Adaptive.FirstP0129
import Cloud.Adaptive.FirstP0130
import Cloud.Adaptive.FirstP0131
import Cloud.Adaptive.FirstP0132
import Cloud.Adaptive.FirstP0133
import Cloud.Adaptive.FirstP0134
import Cloud.Adaptive.FirstP0135
import Cloud.Adaptive.FirstP0136
import Cloud.Adaptive.FirstP0137
import Cloud.Adaptive.FirstP0138
import Cloud.Adaptive.FirstP0139
import Cloud.Adaptive.FirstP0140
import Cloud.Adaptive.FirstP0141
import Cloud.Adaptive.FirstP0142
import Cloud.Adaptive.FirstP0143
import Cloud.Adaptive.FirstP0144
import Cloud.Adaptive.FirstP0145
import Cloud.Adaptive.FirstP0146
import Cloud.Adaptive.FirstP0147
import Cloud.Adaptive.FirstP0148
import Cloud.Adaptive.FirstP0149
import Cloud.Adaptive.FirstP0150
import Cloud.Adaptive.FirstP0151
import Cloud.Adaptive.FirstP0152
import Cloud.Adaptive.FirstP0153
import Cloud.Adaptive.FirstP0154
import Cloud.Adaptive.FirstP0155
import Cloud.Adaptive.FirstP0156
import Cloud.Adaptive.FirstP0157
import Cloud.Adaptive.FirstP0158
import Cloud.Adaptive.FirstP0159

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG04
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0128.sound) (good_cons (FirstP0129.sound) (good_cons (FirstP0130.sound) (good_cons (FirstP0131.sound) (good_cons (FirstP0132.sound) (good_cons (FirstP0133.sound) (good_cons (FirstP0134.sound) (good_cons (FirstP0135.sound) (good_cons (FirstP0136.sound) (good_cons (FirstP0137.sound) (good_cons (FirstP0138.sound) (good_cons (FirstP0139.sound) (good_cons (FirstP0140.sound) (good_cons (FirstP0141.sound) (good_cons (FirstP0142.sound) (good_cons (FirstP0143.sound) (good_cons (FirstP0144.sound) (good_cons (FirstP0145.sound) (good_cons (FirstP0146.sound) (good_cons (FirstP0147.sound) (good_cons (FirstP0148.sound) (good_cons (FirstP0149.sound) (good_cons (FirstP0150.sound) (good_cons (FirstP0151.sound) (good_cons (FirstP0152.sound) (good_cons (FirstP0153.sound) (good_cons (FirstP0154.sound) (good_cons (FirstP0155.sound) (good_cons (FirstP0156.sound) (good_cons (FirstP0157.sound) (good_cons (FirstP0158.sound) (good_cons (FirstP0159.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG04
