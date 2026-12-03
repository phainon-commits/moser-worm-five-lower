import Cloud.Adaptive.TailP0192
import Cloud.Adaptive.TailP0193
import Cloud.Adaptive.TailP0194
import Cloud.Adaptive.TailP0195
import Cloud.Adaptive.TailP0196
import Cloud.Adaptive.TailP0197
import Cloud.Adaptive.TailP0198
import Cloud.Adaptive.TailP0199
import Cloud.Adaptive.TailP0200
import Cloud.Adaptive.TailP0201
import Cloud.Adaptive.TailP0202
import Cloud.Adaptive.TailP0203
import Cloud.Adaptive.TailP0204
import Cloud.Adaptive.TailP0205
import Cloud.Adaptive.TailP0206
import Cloud.Adaptive.TailP0207
import Cloud.Adaptive.TailP0208
import Cloud.Adaptive.TailP0209
import Cloud.Adaptive.TailP0210
import Cloud.Adaptive.TailP0211
import Cloud.Adaptive.TailP0212
import Cloud.Adaptive.TailP0213
import Cloud.Adaptive.TailP0214
import Cloud.Adaptive.TailP0215
import Cloud.Adaptive.TailP0216
import Cloud.Adaptive.TailP0217
import Cloud.Adaptive.TailP0218
import Cloud.Adaptive.TailP0219
import Cloud.Adaptive.TailP0220
import Cloud.Adaptive.TailP0221
import Cloud.Adaptive.TailP0222
import Cloud.Adaptive.TailP0223

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG06
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0192.sound) (good_cons (TailP0193.sound) (good_cons (TailP0194.sound) (good_cons (TailP0195.sound) (good_cons (TailP0196.sound) (good_cons (TailP0197.sound) (good_cons (TailP0198.sound) (good_cons (TailP0199.sound) (good_cons (TailP0200.sound) (good_cons (TailP0201.sound) (good_cons (TailP0202.sound) (good_cons (TailP0203.sound) (good_cons (TailP0204.sound) (good_cons (TailP0205.sound) (good_cons (TailP0206.sound) (good_cons (TailP0207.sound) (good_cons (TailP0208.sound) (good_cons (TailP0209.sound) (good_cons (TailP0210.sound) (good_cons (TailP0211.sound) (good_cons (TailP0212.sound) (good_cons (TailP0213.sound) (good_cons (TailP0214.sound) (good_cons (TailP0215.sound) (good_cons (TailP0216.sound) (good_cons (TailP0217.sound) (good_cons (TailP0218.sound) (good_cons (TailP0219.sound) (good_cons (TailP0220.sound) (good_cons (TailP0221.sound) (good_cons (TailP0222.sound) (good_cons (TailP0223.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG06
