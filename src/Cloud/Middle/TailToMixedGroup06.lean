import Cloud.Middle.TailToMixed0192
import Cloud.Middle.TailToMixed0193
import Cloud.Middle.TailToMixed0194
import Cloud.Middle.TailToMixed0195
import Cloud.Middle.TailToMixed0196
import Cloud.Middle.TailToMixed0197
import Cloud.Middle.TailToMixed0198
import Cloud.Middle.TailToMixed0199
import Cloud.Middle.TailToMixed0200
import Cloud.Middle.TailToMixed0201
import Cloud.Middle.TailToMixed0202
import Cloud.Middle.TailToMixed0203
import Cloud.Middle.TailToMixed0204
import Cloud.Middle.TailToMixed0205
import Cloud.Middle.TailToMixed0206
import Cloud.Middle.TailToMixed0207
import Cloud.Middle.TailToMixed0208
import Cloud.Middle.TailToMixed0209
import Cloud.Middle.TailToMixed0210
import Cloud.Middle.TailToMixed0211
import Cloud.Middle.TailToMixed0212
import Cloud.Middle.TailToMixed0213
import Cloud.Middle.TailToMixed0214
import Cloud.Middle.TailToMixed0215
import Cloud.Middle.TailToMixed0216
import Cloud.Middle.TailToMixed0217
import Cloud.Middle.TailToMixed0218
import Cloud.Middle.TailToMixed0219
import Cloud.Middle.TailToMixed0220
import Cloud.Middle.TailToMixed0221
import Cloud.Middle.TailToMixed0222
import Cloud.Middle.TailToMixed0223
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup06
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 192 ≤ n) (hi : n < 224)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0192.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0193.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0194.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0195.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0196.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0197.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0198.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0199.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0200.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0201.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0202.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0203.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0204.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0205.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0206.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0207.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0208.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0209.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0210.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0211.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0212.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0213.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0214.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0215.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0216.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0217.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0218.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0219.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0220.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0221.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0222.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0223.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup06
