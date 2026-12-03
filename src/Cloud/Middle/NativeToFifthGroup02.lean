import Cloud.Middle.NativeToFifth0064
import Cloud.Middle.NativeToFifth0065
import Cloud.Middle.NativeToFifth0066
import Cloud.Middle.NativeToFifth0067
import Cloud.Middle.NativeToFifth0068
import Cloud.Middle.NativeToFifth0069
import Cloud.Middle.NativeToFifth0070
import Cloud.Middle.NativeToFifth0071
import Cloud.Middle.NativeToFifth0072
import Cloud.Middle.NativeToFifth0073
import Cloud.Middle.NativeToFifth0074
import Cloud.Middle.NativeToFifth0075
import Cloud.Middle.NativeToFifth0076
import Cloud.Middle.NativeToFifth0077
import Cloud.Middle.NativeToFifth0078
import Cloud.Middle.NativeToFifth0079
import Cloud.Middle.NativeToFifth0080
import Cloud.Middle.NativeToFifth0081
import Cloud.Middle.NativeToFifth0082
import Cloud.Middle.NativeToFifth0083
import Cloud.Middle.NativeToFifth0084
import Cloud.Middle.NativeToFifth0085
import Cloud.Middle.NativeToFifth0086
import Cloud.Middle.NativeToFifth0087
import Cloud.Middle.NativeToFifth0088
import Cloud.Middle.NativeToFifth0089
import Cloud.Middle.NativeToFifth0090
import Cloud.Middle.NativeToFifth0091
import Cloud.Middle.NativeToFifth0092
import Cloud.Middle.NativeToFifth0093
import Cloud.Middle.NativeToFifth0094
import Cloud.Middle.NativeToFifth0095
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup02
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 64 ≤ n) (hi : n < 96)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0064.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0065.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0066.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0067.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0068.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0069.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0070.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0071.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0072.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0073.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0074.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0075.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0076.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0077.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0078.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0079.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0080.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0081.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0082.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0083.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0084.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0085.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0086.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0087.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0088.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0089.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0090.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0091.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0092.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0093.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0094.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0095.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup02
