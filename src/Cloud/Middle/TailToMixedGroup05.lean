import Cloud.Middle.TailToMixed0160
import Cloud.Middle.TailToMixed0161
import Cloud.Middle.TailToMixed0162
import Cloud.Middle.TailToMixed0163
import Cloud.Middle.TailToMixed0164
import Cloud.Middle.TailToMixed0165
import Cloud.Middle.TailToMixed0166
import Cloud.Middle.TailToMixed0167
import Cloud.Middle.TailToMixed0168
import Cloud.Middle.TailToMixed0169
import Cloud.Middle.TailToMixed0170
import Cloud.Middle.TailToMixed0171
import Cloud.Middle.TailToMixed0172
import Cloud.Middle.TailToMixed0173
import Cloud.Middle.TailToMixed0174
import Cloud.Middle.TailToMixed0175
import Cloud.Middle.TailToMixed0176
import Cloud.Middle.TailToMixed0177
import Cloud.Middle.TailToMixed0178
import Cloud.Middle.TailToMixed0179
import Cloud.Middle.TailToMixed0180
import Cloud.Middle.TailToMixed0181
import Cloud.Middle.TailToMixed0182
import Cloud.Middle.TailToMixed0183
import Cloud.Middle.TailToMixed0184
import Cloud.Middle.TailToMixed0185
import Cloud.Middle.TailToMixed0186
import Cloud.Middle.TailToMixed0187
import Cloud.Middle.TailToMixed0188
import Cloud.Middle.TailToMixed0189
import Cloud.Middle.TailToMixed0190
import Cloud.Middle.TailToMixed0191
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup05
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 160 ≤ n) (hi : n < 192)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0160.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0161.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0162.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0163.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0164.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0165.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0166.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0167.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0168.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0169.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0170.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0171.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0172.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0173.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0174.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0175.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0176.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0177.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0178.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0179.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0180.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0181.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0182.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0183.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0184.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0185.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0186.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0187.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0188.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0189.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0190.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0191.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup05
