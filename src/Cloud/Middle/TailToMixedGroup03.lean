import Cloud.Middle.TailToMixed0096
import Cloud.Middle.TailToMixed0097
import Cloud.Middle.TailToMixed0098
import Cloud.Middle.TailToMixed0099
import Cloud.Middle.TailToMixed0100
import Cloud.Middle.TailToMixed0101
import Cloud.Middle.TailToMixed0102
import Cloud.Middle.TailToMixed0103
import Cloud.Middle.TailToMixed0104
import Cloud.Middle.TailToMixed0105
import Cloud.Middle.TailToMixed0106
import Cloud.Middle.TailToMixed0107
import Cloud.Middle.TailToMixed0108
import Cloud.Middle.TailToMixed0109
import Cloud.Middle.TailToMixed0110
import Cloud.Middle.TailToMixed0111
import Cloud.Middle.TailToMixed0112
import Cloud.Middle.TailToMixed0113
import Cloud.Middle.TailToMixed0114
import Cloud.Middle.TailToMixed0115
import Cloud.Middle.TailToMixed0116
import Cloud.Middle.TailToMixed0117
import Cloud.Middle.TailToMixed0118
import Cloud.Middle.TailToMixed0119
import Cloud.Middle.TailToMixed0120
import Cloud.Middle.TailToMixed0121
import Cloud.Middle.TailToMixed0122
import Cloud.Middle.TailToMixed0123
import Cloud.Middle.TailToMixed0124
import Cloud.Middle.TailToMixed0125
import Cloud.Middle.TailToMixed0126
import Cloud.Middle.TailToMixed0127
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup03
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 96 ≤ n) (hi : n < 128)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0096.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0097.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0098.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0099.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0100.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0101.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0102.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0103.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0104.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0105.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0106.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0107.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0108.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0109.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0110.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0111.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0112.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0113.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0114.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0115.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0116.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0117.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0118.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0119.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0120.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0121.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0122.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0123.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0124.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0125.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0126.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0127.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup03
