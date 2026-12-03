import Cloud.Middle.TailToMixed0064
import Cloud.Middle.TailToMixed0065
import Cloud.Middle.TailToMixed0066
import Cloud.Middle.TailToMixed0067
import Cloud.Middle.TailToMixed0068
import Cloud.Middle.TailToMixed0069
import Cloud.Middle.TailToMixed0070
import Cloud.Middle.TailToMixed0071
import Cloud.Middle.TailToMixed0072
import Cloud.Middle.TailToMixed0073
import Cloud.Middle.TailToMixed0074
import Cloud.Middle.TailToMixed0075
import Cloud.Middle.TailToMixed0076
import Cloud.Middle.TailToMixed0077
import Cloud.Middle.TailToMixed0078
import Cloud.Middle.TailToMixed0079
import Cloud.Middle.TailToMixed0080
import Cloud.Middle.TailToMixed0081
import Cloud.Middle.TailToMixed0082
import Cloud.Middle.TailToMixed0083
import Cloud.Middle.TailToMixed0084
import Cloud.Middle.TailToMixed0085
import Cloud.Middle.TailToMixed0086
import Cloud.Middle.TailToMixed0087
import Cloud.Middle.TailToMixed0088
import Cloud.Middle.TailToMixed0089
import Cloud.Middle.TailToMixed0090
import Cloud.Middle.TailToMixed0091
import Cloud.Middle.TailToMixed0092
import Cloud.Middle.TailToMixed0093
import Cloud.Middle.TailToMixed0094
import Cloud.Middle.TailToMixed0095
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup02
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 64 ≤ n) (hi : n < 96)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0064.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0065.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0066.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0067.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0068.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0069.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0070.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0071.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0072.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0073.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0074.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0075.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0076.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0077.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0078.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0079.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0080.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0081.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0082.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0083.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0084.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0085.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0086.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0087.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0088.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0089.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0090.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0091.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0092.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0093.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0094.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0095.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup02
