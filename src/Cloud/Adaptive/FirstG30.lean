import Cloud.Adaptive.FirstP0960
import Cloud.Adaptive.FirstP0961
import Cloud.Adaptive.FirstP0962
import Cloud.Adaptive.FirstP0963
import Cloud.Adaptive.FirstP0964
import Cloud.Adaptive.FirstP0965
import Cloud.Adaptive.FirstP0966
import Cloud.Adaptive.FirstP0967
import Cloud.Adaptive.FirstP0968
import Cloud.Adaptive.FirstP0969
import Cloud.Adaptive.FirstP0970
import Cloud.Adaptive.FirstP0971
import Cloud.Adaptive.FirstP0972
import Cloud.Adaptive.FirstP0973
import Cloud.Adaptive.FirstP0974
import Cloud.Adaptive.FirstP0975
import Cloud.Adaptive.FirstP0976
import Cloud.Adaptive.FirstP0977
import Cloud.Adaptive.FirstP0978
import Cloud.Adaptive.FirstP0979
import Cloud.Adaptive.FirstP0980
import Cloud.Adaptive.FirstP0981
import Cloud.Adaptive.FirstP0982
import Cloud.Adaptive.FirstP0983
import Cloud.Adaptive.FirstP0984
import Cloud.Adaptive.FirstP0985
import Cloud.Adaptive.FirstP0986
import Cloud.Adaptive.FirstP0987
import Cloud.Adaptive.FirstP0988
import Cloud.Adaptive.FirstP0989
import Cloud.Adaptive.FirstP0990
import Cloud.Adaptive.FirstP0991

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstG30
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975,976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991]
theorem sound : Good fifth0View firstAdaptiveView ids :=
  (good_cons (FirstP0960.sound) (good_cons (FirstP0961.sound) (good_cons (FirstP0962.sound) (good_cons (FirstP0963.sound) (good_cons (FirstP0964.sound) (good_cons (FirstP0965.sound) (good_cons (FirstP0966.sound) (good_cons (FirstP0967.sound) (good_cons (FirstP0968.sound) (good_cons (FirstP0969.sound) (good_cons (FirstP0970.sound) (good_cons (FirstP0971.sound) (good_cons (FirstP0972.sound) (good_cons (FirstP0973.sound) (good_cons (FirstP0974.sound) (good_cons (FirstP0975.sound) (good_cons (FirstP0976.sound) (good_cons (FirstP0977.sound) (good_cons (FirstP0978.sound) (good_cons (FirstP0979.sound) (good_cons (FirstP0980.sound) (good_cons (FirstP0981.sound) (good_cons (FirstP0982.sound) (good_cons (FirstP0983.sound) (good_cons (FirstP0984.sound) (good_cons (FirstP0985.sound) (good_cons (FirstP0986.sound) (good_cons (FirstP0987.sound) (good_cons (FirstP0988.sound) (good_cons (FirstP0989.sound) (good_cons (FirstP0990.sound) (good_cons (FirstP0991.sound) (good_nil fifth0View firstAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.FirstG30
