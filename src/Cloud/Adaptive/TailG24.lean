import Cloud.Adaptive.TailP0768
import Cloud.Adaptive.TailP0769
import Cloud.Adaptive.TailP0770
import Cloud.Adaptive.TailP0771
import Cloud.Adaptive.TailP0772
import Cloud.Adaptive.TailP0773
import Cloud.Adaptive.TailP0774
import Cloud.Adaptive.TailP0775
import Cloud.Adaptive.TailP0776
import Cloud.Adaptive.TailP0777
import Cloud.Adaptive.TailP0778
import Cloud.Adaptive.TailP0779
import Cloud.Adaptive.TailP0780
import Cloud.Adaptive.TailP0781
import Cloud.Adaptive.TailP0782
import Cloud.Adaptive.TailP0783
import Cloud.Adaptive.TailP0784
import Cloud.Adaptive.TailP0785
import Cloud.Adaptive.TailP0786
import Cloud.Adaptive.TailP0787
import Cloud.Adaptive.TailP0788
import Cloud.Adaptive.TailP0789
import Cloud.Adaptive.TailP0790
import Cloud.Adaptive.TailP0791
import Cloud.Adaptive.TailP0792
import Cloud.Adaptive.TailP0793
import Cloud.Adaptive.TailP0794
import Cloud.Adaptive.TailP0795
import Cloud.Adaptive.TailP0796
import Cloud.Adaptive.TailP0797
import Cloud.Adaptive.TailP0798
import Cloud.Adaptive.TailP0799

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG24
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0768.sound) (good_cons (TailP0769.sound) (good_cons (TailP0770.sound) (good_cons (TailP0771.sound) (good_cons (TailP0772.sound) (good_cons (TailP0773.sound) (good_cons (TailP0774.sound) (good_cons (TailP0775.sound) (good_cons (TailP0776.sound) (good_cons (TailP0777.sound) (good_cons (TailP0778.sound) (good_cons (TailP0779.sound) (good_cons (TailP0780.sound) (good_cons (TailP0781.sound) (good_cons (TailP0782.sound) (good_cons (TailP0783.sound) (good_cons (TailP0784.sound) (good_cons (TailP0785.sound) (good_cons (TailP0786.sound) (good_cons (TailP0787.sound) (good_cons (TailP0788.sound) (good_cons (TailP0789.sound) (good_cons (TailP0790.sound) (good_cons (TailP0791.sound) (good_cons (TailP0792.sound) (good_cons (TailP0793.sound) (good_cons (TailP0794.sound) (good_cons (TailP0795.sound) (good_cons (TailP0796.sound) (good_cons (TailP0797.sound) (good_cons (TailP0798.sound) (good_cons (TailP0799.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG24
