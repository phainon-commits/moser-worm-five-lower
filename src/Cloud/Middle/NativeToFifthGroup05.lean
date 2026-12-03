import Cloud.Middle.NativeToFifth0160
import Cloud.Middle.NativeToFifth0161
import Cloud.Middle.NativeToFifth0162
import Cloud.Middle.NativeToFifth0163
import Cloud.Middle.NativeToFifth0164
import Cloud.Middle.NativeToFifth0165
import Cloud.Middle.NativeToFifth0166
import Cloud.Middle.NativeToFifth0167
import Cloud.Middle.NativeToFifth0168
import Cloud.Middle.NativeToFifth0169
import Cloud.Middle.NativeToFifth0170
import Cloud.Middle.NativeToFifth0171
import Cloud.Middle.NativeToFifth0172
import Cloud.Middle.NativeToFifth0173
import Cloud.Middle.NativeToFifth0174
import Cloud.Middle.NativeToFifth0175
import Cloud.Middle.NativeToFifth0176
import Cloud.Middle.NativeToFifth0177
import Cloud.Middle.NativeToFifth0178
import Cloud.Middle.NativeToFifth0179
import Cloud.Middle.NativeToFifth0180
import Cloud.Middle.NativeToFifth0181
import Cloud.Middle.NativeToFifth0182
import Cloud.Middle.NativeToFifth0183
import Cloud.Middle.NativeToFifth0184
import Cloud.Middle.NativeToFifth0185
import Cloud.Middle.NativeToFifth0186
import Cloud.Middle.NativeToFifth0187
import Cloud.Middle.NativeToFifth0188
import Cloud.Middle.NativeToFifth0189
import Cloud.Middle.NativeToFifth0190
import Cloud.Middle.NativeToFifth0191
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup05
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 160 ≤ n) (hi : n < 192)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0160.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0161.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0162.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0163.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0164.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0165.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0166.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0167.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0168.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0169.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0170.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0171.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0172.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0173.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0174.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0175.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0176.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0177.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0178.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0179.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0180.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0181.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0182.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0183.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0184.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0185.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0186.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0187.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0188.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0189.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0190.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0191.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup05
