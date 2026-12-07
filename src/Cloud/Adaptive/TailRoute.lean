import Cloud.Adaptive.TailG00
import Cloud.Adaptive.TailG01
import Cloud.Adaptive.TailG02
import Cloud.Adaptive.TailG03
import Cloud.Adaptive.TailG04
import Cloud.Adaptive.TailG05
import Cloud.Adaptive.TailG06
import Cloud.Adaptive.TailG07
import Cloud.Adaptive.TailG08
import Cloud.Adaptive.TailG09
import Cloud.Adaptive.TailG10
import Cloud.Adaptive.TailG11
import Cloud.Adaptive.TailG12
import Cloud.Adaptive.TailG13
import Cloud.Adaptive.TailG14
import Cloud.Adaptive.TailG15
import Cloud.Adaptive.TailG16
import Cloud.Adaptive.TailG17
import Cloud.Adaptive.TailG18
import Cloud.Adaptive.TailG19
import Cloud.Adaptive.TailG20
import Cloud.Adaptive.TailG21
import Cloud.Adaptive.TailG22
import Cloud.Adaptive.TailG23
import Cloud.Adaptive.TailG24
import Cloud.Adaptive.TailG25
import Cloud.Adaptive.TailG26
import Cloud.Adaptive.TailG27
import Cloud.Adaptive.TailG28
import Cloud.Adaptive.TailG29
import Cloud.Adaptive.TailG30
import Cloud.Adaptive.TailG31

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := TailG00.ids ++ (TailG01.ids ++ (TailG02.ids ++ (TailG03.ids ++ (TailG04.ids ++ (TailG05.ids ++ (TailG06.ids ++ (TailG07.ids ++ (TailG08.ids ++ (TailG09.ids ++ (TailG10.ids ++ (TailG11.ids ++ (TailG12.ids ++ (TailG13.ids ++ (TailG14.ids ++ (TailG15.ids ++ (TailG16.ids ++ (TailG17.ids ++ (TailG18.ids ++ (TailG19.ids ++ (TailG20.ids ++ (TailG21.ids ++ (TailG22.ids ++ (TailG23.ids ++ (TailG24.ids ++ (TailG25.ids ++ (TailG26.ids ++ (TailG27.ids ++ (TailG28.ids ++ (TailG29.ids ++ (TailG30.ids ++ (TailG31.ids ++ ([]))))))))))))))))))))))))))))))))
theorem sound : SemanticRoute.Carries firstAdaptiveView.lookup tailAdaptiveView.lookup :=
  all_parts ids (good_append (TailG00.sound) (good_append (TailG01.sound) (good_append (TailG02.sound) (good_append (TailG03.sound) (good_append (TailG04.sound) (good_append (TailG05.sound) (good_append (TailG06.sound) (good_append (TailG07.sound) (good_append (TailG08.sound) (good_append (TailG09.sound) (good_append (TailG10.sound) (good_append (TailG11.sound) (good_append (TailG12.sound) (good_append (TailG13.sound) (good_append (TailG14.sound) (good_append (TailG15.sound) (good_append (TailG16.sound) (good_append (TailG17.sound) (good_append (TailG18.sound) (good_append (TailG19.sound) (good_append (TailG20.sound) (good_append (TailG21.sound) (good_append (TailG22.sound) (good_append (TailG23.sound) (good_append (TailG24.sound) (good_append (TailG25.sound) (good_append (TailG26.sound) (good_append (TailG27.sound) (good_append (TailG28.sound) (good_append (TailG29.sound) (good_append (TailG30.sound) (good_append (TailG31.sound) (good_nil firstAdaptiveView tailAdaptiveView))))))))))))))))))))))))))))))))) (by native_decide)
#print axioms sound
end FifthStrict.CloudAdaptive.TailRoute
