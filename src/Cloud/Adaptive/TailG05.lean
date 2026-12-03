import Cloud.Adaptive.TailP0160
import Cloud.Adaptive.TailP0161
import Cloud.Adaptive.TailP0162
import Cloud.Adaptive.TailP0163
import Cloud.Adaptive.TailP0164
import Cloud.Adaptive.TailP0165
import Cloud.Adaptive.TailP0166
import Cloud.Adaptive.TailP0167
import Cloud.Adaptive.TailP0168
import Cloud.Adaptive.TailP0169
import Cloud.Adaptive.TailP0170
import Cloud.Adaptive.TailP0171
import Cloud.Adaptive.TailP0172
import Cloud.Adaptive.TailP0173
import Cloud.Adaptive.TailP0174
import Cloud.Adaptive.TailP0175
import Cloud.Adaptive.TailP0176
import Cloud.Adaptive.TailP0177
import Cloud.Adaptive.TailP0178
import Cloud.Adaptive.TailP0179
import Cloud.Adaptive.TailP0180
import Cloud.Adaptive.TailP0181
import Cloud.Adaptive.TailP0182
import Cloud.Adaptive.TailP0183
import Cloud.Adaptive.TailP0184
import Cloud.Adaptive.TailP0185
import Cloud.Adaptive.TailP0186
import Cloud.Adaptive.TailP0187
import Cloud.Adaptive.TailP0188
import Cloud.Adaptive.TailP0189
import Cloud.Adaptive.TailP0190
import Cloud.Adaptive.TailP0191

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG05
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0160.sound) (good_cons (TailP0161.sound) (good_cons (TailP0162.sound) (good_cons (TailP0163.sound) (good_cons (TailP0164.sound) (good_cons (TailP0165.sound) (good_cons (TailP0166.sound) (good_cons (TailP0167.sound) (good_cons (TailP0168.sound) (good_cons (TailP0169.sound) (good_cons (TailP0170.sound) (good_cons (TailP0171.sound) (good_cons (TailP0172.sound) (good_cons (TailP0173.sound) (good_cons (TailP0174.sound) (good_cons (TailP0175.sound) (good_cons (TailP0176.sound) (good_cons (TailP0177.sound) (good_cons (TailP0178.sound) (good_cons (TailP0179.sound) (good_cons (TailP0180.sound) (good_cons (TailP0181.sound) (good_cons (TailP0182.sound) (good_cons (TailP0183.sound) (good_cons (TailP0184.sound) (good_cons (TailP0185.sound) (good_cons (TailP0186.sound) (good_cons (TailP0187.sound) (good_cons (TailP0188.sound) (good_cons (TailP0189.sound) (good_cons (TailP0190.sound) (good_cons (TailP0191.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG05
