import Cloud.Adaptive.FirstP0736
import Cloud.Adaptive.FirstP0737
import Cloud.Adaptive.FirstP0738
import Cloud.Adaptive.FirstP0739
import Cloud.Adaptive.FirstP0740
import Cloud.Adaptive.FirstP0741
import Cloud.Adaptive.FirstP0742
import Cloud.Adaptive.FirstP0743
import Cloud.Adaptive.FirstP0744
import Cloud.Adaptive.FirstP0745
import Cloud.Adaptive.FirstP0746
import Cloud.Adaptive.FirstP0747
import Cloud.Adaptive.FirstP0748
import Cloud.Adaptive.FirstP0749
import Cloud.Adaptive.FirstP0750
import Cloud.Adaptive.FirstP0751
import Cloud.Adaptive.FirstP0752
import Cloud.Adaptive.FirstP0753
import Cloud.Adaptive.FirstP0754
import Cloud.Adaptive.FirstP0755
import Cloud.Adaptive.FirstP0756
import Cloud.Adaptive.FirstP0757
import Cloud.Adaptive.FirstP0758
import Cloud.Adaptive.FirstP0759
import Cloud.Adaptive.FirstP0760
import Cloud.Adaptive.FirstP0761
import Cloud.Adaptive.FirstP0762
import Cloud.Adaptive.FirstP0763
import Cloud.Adaptive.FirstP0764
import Cloud.Adaptive.FirstP0765
import Cloud.Adaptive.FirstP0766
import Cloud.Adaptive.FirstP0767

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG23
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0736.sound) (good_cons (FirstP0737.sound) (good_cons (FirstP0738.sound) (good_cons (FirstP0739.sound) (good_cons (FirstP0740.sound) (good_cons (FirstP0741.sound) (good_cons (FirstP0742.sound) (good_cons (FirstP0743.sound) (good_cons (FirstP0744.sound) (good_cons (FirstP0745.sound) (good_cons (FirstP0746.sound) (good_cons (FirstP0747.sound) (good_cons (FirstP0748.sound) (good_cons (FirstP0749.sound) (good_cons (FirstP0750.sound) (good_cons (FirstP0751.sound) (good_cons (FirstP0752.sound) (good_cons (FirstP0753.sound) (good_cons (FirstP0754.sound) (good_cons (FirstP0755.sound) (good_cons (FirstP0756.sound) (good_cons (FirstP0757.sound) (good_cons (FirstP0758.sound) (good_cons (FirstP0759.sound) (good_cons (FirstP0760.sound) (good_cons (FirstP0761.sound) (good_cons (FirstP0762.sound) (good_cons (FirstP0763.sound) (good_cons (FirstP0764.sound) (good_cons (FirstP0765.sound) (good_cons (FirstP0766.sound) (good_cons (FirstP0767.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG23
