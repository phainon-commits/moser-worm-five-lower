import Cloud.Middle.NativeToFifth0192
import Cloud.Middle.NativeToFifth0193
import Cloud.Middle.NativeToFifth0194
import Cloud.Middle.NativeToFifth0195
import Cloud.Middle.NativeToFifth0196
import Cloud.Middle.NativeToFifth0197
import Cloud.Middle.NativeToFifth0198
import Cloud.Middle.NativeToFifth0199
import Cloud.Middle.NativeToFifth0200
import Cloud.Middle.NativeToFifth0201
import Cloud.Middle.NativeToFifth0202
import Cloud.Middle.NativeToFifth0203
import Cloud.Middle.NativeToFifth0204
import Cloud.Middle.NativeToFifth0205
import Cloud.Middle.NativeToFifth0206
import Cloud.Middle.NativeToFifth0207
import Cloud.Middle.NativeToFifth0208
import Cloud.Middle.NativeToFifth0209
import Cloud.Middle.NativeToFifth0210
import Cloud.Middle.NativeToFifth0211
import Cloud.Middle.NativeToFifth0212
import Cloud.Middle.NativeToFifth0213
import Cloud.Middle.NativeToFifth0214
import Cloud.Middle.NativeToFifth0215
import Cloud.Middle.NativeToFifth0216
import Cloud.Middle.NativeToFifth0217
import Cloud.Middle.NativeToFifth0218
import Cloud.Middle.NativeToFifth0219
import Cloud.Middle.NativeToFifth0220
import Cloud.Middle.NativeToFifth0221
import Cloud.Middle.NativeToFifth0222
import Cloud.Middle.NativeToFifth0223
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup06
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 192 ≤ n) (hi : n < 224)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0192.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0193.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0194.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0195.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0196.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0197.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0198.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0199.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0200.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0201.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0202.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0203.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0204.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0205.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0206.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0207.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0208.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0209.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0210.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0211.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0212.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0213.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0214.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0215.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0216.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0217.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0218.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0219.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0220.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0221.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0222.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0223.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup06
