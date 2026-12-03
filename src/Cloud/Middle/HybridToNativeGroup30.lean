import Cloud.Middle.HybridToNative0960
import Cloud.Middle.HybridToNative0961
import Cloud.Middle.HybridToNative0962
import Cloud.Middle.HybridToNative0963
import Cloud.Middle.HybridToNative0964
import Cloud.Middle.HybridToNative0965
import Cloud.Middle.HybridToNative0966
import Cloud.Middle.HybridToNative0967
import Cloud.Middle.HybridToNative0968
import Cloud.Middle.HybridToNative0969
import Cloud.Middle.HybridToNative0970
import Cloud.Middle.HybridToNative0971
import Cloud.Middle.HybridToNative0972
import Cloud.Middle.HybridToNative0973
import Cloud.Middle.HybridToNative0974
import Cloud.Middle.HybridToNative0975
import Cloud.Middle.HybridToNative0976
import Cloud.Middle.HybridToNative0977
import Cloud.Middle.HybridToNative0978
import Cloud.Middle.HybridToNative0979
import Cloud.Middle.HybridToNative0980
import Cloud.Middle.HybridToNative0981
import Cloud.Middle.HybridToNative0982
import Cloud.Middle.HybridToNative0983
import Cloud.Middle.HybridToNative0984
import Cloud.Middle.HybridToNative0985
import Cloud.Middle.HybridToNative0986
import Cloud.Middle.HybridToNative0987
import Cloud.Middle.HybridToNative0988
import Cloud.Middle.HybridToNative0989
import Cloud.Middle.HybridToNative0990
import Cloud.Middle.HybridToNative0991
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup30
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 960 ≤ n) (hi : n < 992)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0960.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0961.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0962.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0963.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0964.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0965.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0966.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0967.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0968.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0969.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0970.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0971.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0972.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0973.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0974.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0975.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0976.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0977.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0978.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0979.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0980.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0981.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0982.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0983.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0984.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0985.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0986.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0987.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0988.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0989.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0990.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0991.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup30
