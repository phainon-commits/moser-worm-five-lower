import Cloud.Middle.NativeToFifth0096
import Cloud.Middle.NativeToFifth0097
import Cloud.Middle.NativeToFifth0098
import Cloud.Middle.NativeToFifth0099
import Cloud.Middle.NativeToFifth0100
import Cloud.Middle.NativeToFifth0101
import Cloud.Middle.NativeToFifth0102
import Cloud.Middle.NativeToFifth0103
import Cloud.Middle.NativeToFifth0104
import Cloud.Middle.NativeToFifth0105
import Cloud.Middle.NativeToFifth0106
import Cloud.Middle.NativeToFifth0107
import Cloud.Middle.NativeToFifth0108
import Cloud.Middle.NativeToFifth0109
import Cloud.Middle.NativeToFifth0110
import Cloud.Middle.NativeToFifth0111
import Cloud.Middle.NativeToFifth0112
import Cloud.Middle.NativeToFifth0113
import Cloud.Middle.NativeToFifth0114
import Cloud.Middle.NativeToFifth0115
import Cloud.Middle.NativeToFifth0116
import Cloud.Middle.NativeToFifth0117
import Cloud.Middle.NativeToFifth0118
import Cloud.Middle.NativeToFifth0119
import Cloud.Middle.NativeToFifth0120
import Cloud.Middle.NativeToFifth0121
import Cloud.Middle.NativeToFifth0122
import Cloud.Middle.NativeToFifth0123
import Cloud.Middle.NativeToFifth0124
import Cloud.Middle.NativeToFifth0125
import Cloud.Middle.NativeToFifth0126
import Cloud.Middle.NativeToFifth0127
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup03
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 96 ≤ n) (hi : n < 128)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0096.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0097.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0098.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0099.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0100.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0101.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0102.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0103.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0104.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0105.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0106.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0107.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0108.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0109.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0110.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0111.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0112.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0113.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0114.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0115.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0116.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0117.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0118.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0119.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0120.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0121.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0122.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0123.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0124.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0125.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0126.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0127.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup03
