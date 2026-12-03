import Cloud.Middle.NativeToFifth0960
import Cloud.Middle.NativeToFifth0961
import Cloud.Middle.NativeToFifth0962
import Cloud.Middle.NativeToFifth0963
import Cloud.Middle.NativeToFifth0964
import Cloud.Middle.NativeToFifth0965
import Cloud.Middle.NativeToFifth0966
import Cloud.Middle.NativeToFifth0967
import Cloud.Middle.NativeToFifth0968
import Cloud.Middle.NativeToFifth0969
import Cloud.Middle.NativeToFifth0970
import Cloud.Middle.NativeToFifth0971
import Cloud.Middle.NativeToFifth0972
import Cloud.Middle.NativeToFifth0973
import Cloud.Middle.NativeToFifth0974
import Cloud.Middle.NativeToFifth0975
import Cloud.Middle.NativeToFifth0976
import Cloud.Middle.NativeToFifth0977
import Cloud.Middle.NativeToFifth0978
import Cloud.Middle.NativeToFifth0979
import Cloud.Middle.NativeToFifth0980
import Cloud.Middle.NativeToFifth0981
import Cloud.Middle.NativeToFifth0982
import Cloud.Middle.NativeToFifth0983
import Cloud.Middle.NativeToFifth0984
import Cloud.Middle.NativeToFifth0985
import Cloud.Middle.NativeToFifth0986
import Cloud.Middle.NativeToFifth0987
import Cloud.Middle.NativeToFifth0988
import Cloud.Middle.NativeToFifth0989
import Cloud.Middle.NativeToFifth0990
import Cloud.Middle.NativeToFifth0991
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup30
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 960 ≤ n) (hi : n < 992)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0960.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0961.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0962.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0963.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0964.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0965.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0966.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0967.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0968.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0969.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0970.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0971.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0972.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0973.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0974.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0975.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0976.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0977.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0978.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0979.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0980.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0981.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0982.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0983.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0984.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0985.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0986.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0987.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0988.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0989.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0990.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0991.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup30
