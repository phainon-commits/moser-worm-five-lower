import Cloud.Middle.TailToMixed0288
import Cloud.Middle.TailToMixed0289
import Cloud.Middle.TailToMixed0290
import Cloud.Middle.TailToMixed0291
import Cloud.Middle.TailToMixed0292
import Cloud.Middle.TailToMixed0293
import Cloud.Middle.TailToMixed0294
import Cloud.Middle.TailToMixed0295
import Cloud.Middle.TailToMixed0296
import Cloud.Middle.TailToMixed0297
import Cloud.Middle.TailToMixed0298
import Cloud.Middle.TailToMixed0299
import Cloud.Middle.TailToMixed0300
import Cloud.Middle.TailToMixed0301
import Cloud.Middle.TailToMixed0302
import Cloud.Middle.TailToMixed0303
import Cloud.Middle.TailToMixed0304
import Cloud.Middle.TailToMixed0305
import Cloud.Middle.TailToMixed0306
import Cloud.Middle.TailToMixed0307
import Cloud.Middle.TailToMixed0308
import Cloud.Middle.TailToMixed0309
import Cloud.Middle.TailToMixed0310
import Cloud.Middle.TailToMixed0311
import Cloud.Middle.TailToMixed0312
import Cloud.Middle.TailToMixed0313
import Cloud.Middle.TailToMixed0314
import Cloud.Middle.TailToMixed0315
import Cloud.Middle.TailToMixed0316
import Cloud.Middle.TailToMixed0317
import Cloud.Middle.TailToMixed0318
import Cloud.Middle.TailToMixed0319
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup09
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 288 ≤ n) (hi : n < 320)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0288.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0289.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0290.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0291.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0292.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0293.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0294.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0295.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0296.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0297.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0298.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0299.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0300.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0301.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0302.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0303.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0304.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0305.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0306.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0307.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0308.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0309.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0310.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0311.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0312.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0313.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0314.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0315.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0316.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0317.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0318.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0319.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup09
