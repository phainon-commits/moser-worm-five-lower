import Cloud.Middle.NativeToFifth0128
import Cloud.Middle.NativeToFifth0129
import Cloud.Middle.NativeToFifth0130
import Cloud.Middle.NativeToFifth0131
import Cloud.Middle.NativeToFifth0132
import Cloud.Middle.NativeToFifth0133
import Cloud.Middle.NativeToFifth0134
import Cloud.Middle.NativeToFifth0135
import Cloud.Middle.NativeToFifth0136
import Cloud.Middle.NativeToFifth0137
import Cloud.Middle.NativeToFifth0138
import Cloud.Middle.NativeToFifth0139
import Cloud.Middle.NativeToFifth0140
import Cloud.Middle.NativeToFifth0141
import Cloud.Middle.NativeToFifth0142
import Cloud.Middle.NativeToFifth0143
import Cloud.Middle.NativeToFifth0144
import Cloud.Middle.NativeToFifth0145
import Cloud.Middle.NativeToFifth0146
import Cloud.Middle.NativeToFifth0147
import Cloud.Middle.NativeToFifth0148
import Cloud.Middle.NativeToFifth0149
import Cloud.Middle.NativeToFifth0150
import Cloud.Middle.NativeToFifth0151
import Cloud.Middle.NativeToFifth0152
import Cloud.Middle.NativeToFifth0153
import Cloud.Middle.NativeToFifth0154
import Cloud.Middle.NativeToFifth0155
import Cloud.Middle.NativeToFifth0156
import Cloud.Middle.NativeToFifth0157
import Cloud.Middle.NativeToFifth0158
import Cloud.Middle.NativeToFifth0159
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup04
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 128 ≤ n) (hi : n < 160)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0128.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0129.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0130.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0131.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0132.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0133.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0134.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0135.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0136.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0137.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0138.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0139.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0140.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0141.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0142.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0143.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0144.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0145.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0146.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0147.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0148.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0149.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0150.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0151.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0152.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0153.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0154.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0155.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0156.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0157.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0158.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0159.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup04
