import Cloud.Middle.NativeToFifth0288
import Cloud.Middle.NativeToFifth0289
import Cloud.Middle.NativeToFifth0290
import Cloud.Middle.NativeToFifth0291
import Cloud.Middle.NativeToFifth0292
import Cloud.Middle.NativeToFifth0293
import Cloud.Middle.NativeToFifth0294
import Cloud.Middle.NativeToFifth0295
import Cloud.Middle.NativeToFifth0296
import Cloud.Middle.NativeToFifth0297
import Cloud.Middle.NativeToFifth0298
import Cloud.Middle.NativeToFifth0299
import Cloud.Middle.NativeToFifth0300
import Cloud.Middle.NativeToFifth0301
import Cloud.Middle.NativeToFifth0302
import Cloud.Middle.NativeToFifth0303
import Cloud.Middle.NativeToFifth0304
import Cloud.Middle.NativeToFifth0305
import Cloud.Middle.NativeToFifth0306
import Cloud.Middle.NativeToFifth0307
import Cloud.Middle.NativeToFifth0308
import Cloud.Middle.NativeToFifth0309
import Cloud.Middle.NativeToFifth0310
import Cloud.Middle.NativeToFifth0311
import Cloud.Middle.NativeToFifth0312
import Cloud.Middle.NativeToFifth0313
import Cloud.Middle.NativeToFifth0314
import Cloud.Middle.NativeToFifth0315
import Cloud.Middle.NativeToFifth0316
import Cloud.Middle.NativeToFifth0317
import Cloud.Middle.NativeToFifth0318
import Cloud.Middle.NativeToFifth0319
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup09
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 288 ≤ n) (hi : n < 320)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0288.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0289.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0290.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0291.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0292.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0293.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0294.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0295.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0296.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0297.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0298.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0299.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0300.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0301.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0302.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0303.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0304.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0305.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0306.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0307.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0308.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0309.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0310.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0311.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0312.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0313.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0314.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0315.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0316.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0317.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0318.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0319.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup09
