import Cloud.Adaptive.TailP0736
import Cloud.Adaptive.TailP0737
import Cloud.Adaptive.TailP0738
import Cloud.Adaptive.TailP0739
import Cloud.Adaptive.TailP0740
import Cloud.Adaptive.TailP0741
import Cloud.Adaptive.TailP0742
import Cloud.Adaptive.TailP0743
import Cloud.Adaptive.TailP0744
import Cloud.Adaptive.TailP0745
import Cloud.Adaptive.TailP0746
import Cloud.Adaptive.TailP0747
import Cloud.Adaptive.TailP0748
import Cloud.Adaptive.TailP0749
import Cloud.Adaptive.TailP0750
import Cloud.Adaptive.TailP0751
import Cloud.Adaptive.TailP0752
import Cloud.Adaptive.TailP0753
import Cloud.Adaptive.TailP0754
import Cloud.Adaptive.TailP0755
import Cloud.Adaptive.TailP0756
import Cloud.Adaptive.TailP0757
import Cloud.Adaptive.TailP0758
import Cloud.Adaptive.TailP0759
import Cloud.Adaptive.TailP0760
import Cloud.Adaptive.TailP0761
import Cloud.Adaptive.TailP0762
import Cloud.Adaptive.TailP0763
import Cloud.Adaptive.TailP0764
import Cloud.Adaptive.TailP0765
import Cloud.Adaptive.TailP0766
import Cloud.Adaptive.TailP0767

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG23
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0736.sound) (good_cons (TailP0737.sound) (good_cons (TailP0738.sound) (good_cons (TailP0739.sound) (good_cons (TailP0740.sound) (good_cons (TailP0741.sound) (good_cons (TailP0742.sound) (good_cons (TailP0743.sound) (good_cons (TailP0744.sound) (good_cons (TailP0745.sound) (good_cons (TailP0746.sound) (good_cons (TailP0747.sound) (good_cons (TailP0748.sound) (good_cons (TailP0749.sound) (good_cons (TailP0750.sound) (good_cons (TailP0751.sound) (good_cons (TailP0752.sound) (good_cons (TailP0753.sound) (good_cons (TailP0754.sound) (good_cons (TailP0755.sound) (good_cons (TailP0756.sound) (good_cons (TailP0757.sound) (good_cons (TailP0758.sound) (good_cons (TailP0759.sound) (good_cons (TailP0760.sound) (good_cons (TailP0761.sound) (good_cons (TailP0762.sound) (good_cons (TailP0763.sound) (good_cons (TailP0764.sound) (good_cons (TailP0765.sound) (good_cons (TailP0766.sound) (good_cons (TailP0767.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG23
