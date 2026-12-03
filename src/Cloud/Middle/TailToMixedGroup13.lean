import Cloud.Middle.TailToMixed0416
import Cloud.Middle.TailToMixed0417
import Cloud.Middle.TailToMixed0418
import Cloud.Middle.TailToMixed0419
import Cloud.Middle.TailToMixed0420
import Cloud.Middle.TailToMixed0421
import Cloud.Middle.TailToMixed0422
import Cloud.Middle.TailToMixed0423
import Cloud.Middle.TailToMixed0424
import Cloud.Middle.TailToMixed0425
import Cloud.Middle.TailToMixed0426
import Cloud.Middle.TailToMixed0427
import Cloud.Middle.TailToMixed0428
import Cloud.Middle.TailToMixed0429
import Cloud.Middle.TailToMixed0430
import Cloud.Middle.TailToMixed0431
import Cloud.Middle.TailToMixed0432
import Cloud.Middle.TailToMixed0433
import Cloud.Middle.TailToMixed0434
import Cloud.Middle.TailToMixed0435
import Cloud.Middle.TailToMixed0436
import Cloud.Middle.TailToMixed0437
import Cloud.Middle.TailToMixed0438
import Cloud.Middle.TailToMixed0439
import Cloud.Middle.TailToMixed0440
import Cloud.Middle.TailToMixed0441
import Cloud.Middle.TailToMixed0442
import Cloud.Middle.TailToMixed0443
import Cloud.Middle.TailToMixed0444
import Cloud.Middle.TailToMixed0445
import Cloud.Middle.TailToMixed0446
import Cloud.Middle.TailToMixed0447
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup13
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 416 ≤ n) (hi : n < 448)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0416.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0417.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0418.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0419.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0420.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0421.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0422.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0423.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0424.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0425.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0426.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0427.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0428.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0429.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0430.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0431.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0432.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0433.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0434.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0435.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0436.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0437.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0438.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0439.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0440.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0441.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0442.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0443.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0444.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0445.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0446.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0447.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup13
