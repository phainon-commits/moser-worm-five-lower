import Cloud.Adaptive.FirstP0768
import Cloud.Adaptive.FirstP0769
import Cloud.Adaptive.FirstP0770
import Cloud.Adaptive.FirstP0771
import Cloud.Adaptive.FirstP0772
import Cloud.Adaptive.FirstP0773
import Cloud.Adaptive.FirstP0774
import Cloud.Adaptive.FirstP0775
import Cloud.Adaptive.FirstP0776
import Cloud.Adaptive.FirstP0777
import Cloud.Adaptive.FirstP0778
import Cloud.Adaptive.FirstP0779
import Cloud.Adaptive.FirstP0780
import Cloud.Adaptive.FirstP0781
import Cloud.Adaptive.FirstP0782
import Cloud.Adaptive.FirstP0783
import Cloud.Adaptive.FirstP0784
import Cloud.Adaptive.FirstP0785
import Cloud.Adaptive.FirstP0786
import Cloud.Adaptive.FirstP0787
import Cloud.Adaptive.FirstP0788
import Cloud.Adaptive.FirstP0789
import Cloud.Adaptive.FirstP0790
import Cloud.Adaptive.FirstP0791
import Cloud.Adaptive.FirstP0792
import Cloud.Adaptive.FirstP0793
import Cloud.Adaptive.FirstP0794
import Cloud.Adaptive.FirstP0795
import Cloud.Adaptive.FirstP0796
import Cloud.Adaptive.FirstP0797
import Cloud.Adaptive.FirstP0798
import Cloud.Adaptive.FirstP0799

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG24
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0768.sound) (good_cons (FirstP0769.sound) (good_cons (FirstP0770.sound) (good_cons (FirstP0771.sound) (good_cons (FirstP0772.sound) (good_cons (FirstP0773.sound) (good_cons (FirstP0774.sound) (good_cons (FirstP0775.sound) (good_cons (FirstP0776.sound) (good_cons (FirstP0777.sound) (good_cons (FirstP0778.sound) (good_cons (FirstP0779.sound) (good_cons (FirstP0780.sound) (good_cons (FirstP0781.sound) (good_cons (FirstP0782.sound) (good_cons (FirstP0783.sound) (good_cons (FirstP0784.sound) (good_cons (FirstP0785.sound) (good_cons (FirstP0786.sound) (good_cons (FirstP0787.sound) (good_cons (FirstP0788.sound) (good_cons (FirstP0789.sound) (good_cons (FirstP0790.sound) (good_cons (FirstP0791.sound) (good_cons (FirstP0792.sound) (good_cons (FirstP0793.sound) (good_cons (FirstP0794.sound) (good_cons (FirstP0795.sound) (good_cons (FirstP0796.sound) (good_cons (FirstP0797.sound) (good_cons (FirstP0798.sound) (good_cons (FirstP0799.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG24
