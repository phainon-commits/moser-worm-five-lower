import Cloud.Middle.TailToMixed0128
import Cloud.Middle.TailToMixed0129
import Cloud.Middle.TailToMixed0130
import Cloud.Middle.TailToMixed0131
import Cloud.Middle.TailToMixed0132
import Cloud.Middle.TailToMixed0133
import Cloud.Middle.TailToMixed0134
import Cloud.Middle.TailToMixed0135
import Cloud.Middle.TailToMixed0136
import Cloud.Middle.TailToMixed0137
import Cloud.Middle.TailToMixed0138
import Cloud.Middle.TailToMixed0139
import Cloud.Middle.TailToMixed0140
import Cloud.Middle.TailToMixed0141
import Cloud.Middle.TailToMixed0142
import Cloud.Middle.TailToMixed0143
import Cloud.Middle.TailToMixed0144
import Cloud.Middle.TailToMixed0145
import Cloud.Middle.TailToMixed0146
import Cloud.Middle.TailToMixed0147
import Cloud.Middle.TailToMixed0148
import Cloud.Middle.TailToMixed0149
import Cloud.Middle.TailToMixed0150
import Cloud.Middle.TailToMixed0151
import Cloud.Middle.TailToMixed0152
import Cloud.Middle.TailToMixed0153
import Cloud.Middle.TailToMixed0154
import Cloud.Middle.TailToMixed0155
import Cloud.Middle.TailToMixed0156
import Cloud.Middle.TailToMixed0157
import Cloud.Middle.TailToMixed0158
import Cloud.Middle.TailToMixed0159
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup04
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 128 ≤ n) (hi : n < 160)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0128.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0129.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0130.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0131.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0132.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0133.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0134.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0135.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0136.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0137.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0138.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0139.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0140.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0141.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0142.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0143.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0144.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0145.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0146.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0147.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0148.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0149.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0150.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0151.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0152.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0153.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0154.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0155.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0156.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0157.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0158.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0159.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup04
