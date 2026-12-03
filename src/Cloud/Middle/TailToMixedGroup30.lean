import Cloud.Middle.TailToMixed0960
import Cloud.Middle.TailToMixed0961
import Cloud.Middle.TailToMixed0962
import Cloud.Middle.TailToMixed0963
import Cloud.Middle.TailToMixed0964
import Cloud.Middle.TailToMixed0965
import Cloud.Middle.TailToMixed0966
import Cloud.Middle.TailToMixed0967
import Cloud.Middle.TailToMixed0968
import Cloud.Middle.TailToMixed0969
import Cloud.Middle.TailToMixed0970
import Cloud.Middle.TailToMixed0971
import Cloud.Middle.TailToMixed0972
import Cloud.Middle.TailToMixed0973
import Cloud.Middle.TailToMixed0974
import Cloud.Middle.TailToMixed0975
import Cloud.Middle.TailToMixed0976
import Cloud.Middle.TailToMixed0977
import Cloud.Middle.TailToMixed0978
import Cloud.Middle.TailToMixed0979
import Cloud.Middle.TailToMixed0980
import Cloud.Middle.TailToMixed0981
import Cloud.Middle.TailToMixed0982
import Cloud.Middle.TailToMixed0983
import Cloud.Middle.TailToMixed0984
import Cloud.Middle.TailToMixed0985
import Cloud.Middle.TailToMixed0986
import Cloud.Middle.TailToMixed0987
import Cloud.Middle.TailToMixed0988
import Cloud.Middle.TailToMixed0989
import Cloud.Middle.TailToMixed0990
import Cloud.Middle.TailToMixed0991
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup30
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 960 ≤ n) (hi : n < 992)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0960.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0961.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0962.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0963.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0964.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0965.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0966.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0967.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0968.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0969.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0970.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0971.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0972.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0973.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0974.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0975.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0976.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0977.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0978.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0979.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0980.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0981.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0982.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0983.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0984.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0985.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0986.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0987.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0988.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0989.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0990.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0991.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup30
