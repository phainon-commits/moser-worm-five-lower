import Cloud.Adaptive.TailP0960
import Cloud.Adaptive.TailP0961
import Cloud.Adaptive.TailP0962
import Cloud.Adaptive.TailP0963
import Cloud.Adaptive.TailP0964
import Cloud.Adaptive.TailP0965
import Cloud.Adaptive.TailP0966
import Cloud.Adaptive.TailP0967
import Cloud.Adaptive.TailP0968
import Cloud.Adaptive.TailP0969
import Cloud.Adaptive.TailP0970
import Cloud.Adaptive.TailP0971
import Cloud.Adaptive.TailP0972
import Cloud.Adaptive.TailP0973
import Cloud.Adaptive.TailP0974
import Cloud.Adaptive.TailP0975
import Cloud.Adaptive.TailP0976
import Cloud.Adaptive.TailP0977
import Cloud.Adaptive.TailP0978
import Cloud.Adaptive.TailP0979
import Cloud.Adaptive.TailP0980
import Cloud.Adaptive.TailP0981
import Cloud.Adaptive.TailP0982
import Cloud.Adaptive.TailP0983
import Cloud.Adaptive.TailP0984
import Cloud.Adaptive.TailP0985
import Cloud.Adaptive.TailP0986
import Cloud.Adaptive.TailP0987
import Cloud.Adaptive.TailP0988
import Cloud.Adaptive.TailP0989
import Cloud.Adaptive.TailP0990
import Cloud.Adaptive.TailP0991

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailG30
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def ids : List Nat := [960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975,976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991]
theorem sound : Good firstAdaptiveView tailAdaptiveView ids :=
  (good_cons (TailP0960.sound) (good_cons (TailP0961.sound) (good_cons (TailP0962.sound) (good_cons (TailP0963.sound) (good_cons (TailP0964.sound) (good_cons (TailP0965.sound) (good_cons (TailP0966.sound) (good_cons (TailP0967.sound) (good_cons (TailP0968.sound) (good_cons (TailP0969.sound) (good_cons (TailP0970.sound) (good_cons (TailP0971.sound) (good_cons (TailP0972.sound) (good_cons (TailP0973.sound) (good_cons (TailP0974.sound) (good_cons (TailP0975.sound) (good_cons (TailP0976.sound) (good_cons (TailP0977.sound) (good_cons (TailP0978.sound) (good_cons (TailP0979.sound) (good_cons (TailP0980.sound) (good_cons (TailP0981.sound) (good_cons (TailP0982.sound) (good_cons (TailP0983.sound) (good_cons (TailP0984.sound) (good_cons (TailP0985.sound) (good_cons (TailP0986.sound) (good_cons (TailP0987.sound) (good_cons (TailP0988.sound) (good_cons (TailP0989.sound) (good_cons (TailP0990.sound) (good_cons (TailP0991.sound) (good_nil firstAdaptiveView tailAdaptiveView)))))))))))))))))))))))))))))))))
end FifthStrict.CloudAdaptive.TailG30
