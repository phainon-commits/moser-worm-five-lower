import Cloud.Middle.NativeToFifth0416
import Cloud.Middle.NativeToFifth0417
import Cloud.Middle.NativeToFifth0418
import Cloud.Middle.NativeToFifth0419
import Cloud.Middle.NativeToFifth0420
import Cloud.Middle.NativeToFifth0421
import Cloud.Middle.NativeToFifth0422
import Cloud.Middle.NativeToFifth0423
import Cloud.Middle.NativeToFifth0424
import Cloud.Middle.NativeToFifth0425
import Cloud.Middle.NativeToFifth0426
import Cloud.Middle.NativeToFifth0427
import Cloud.Middle.NativeToFifth0428
import Cloud.Middle.NativeToFifth0429
import Cloud.Middle.NativeToFifth0430
import Cloud.Middle.NativeToFifth0431
import Cloud.Middle.NativeToFifth0432
import Cloud.Middle.NativeToFifth0433
import Cloud.Middle.NativeToFifth0434
import Cloud.Middle.NativeToFifth0435
import Cloud.Middle.NativeToFifth0436
import Cloud.Middle.NativeToFifth0437
import Cloud.Middle.NativeToFifth0438
import Cloud.Middle.NativeToFifth0439
import Cloud.Middle.NativeToFifth0440
import Cloud.Middle.NativeToFifth0441
import Cloud.Middle.NativeToFifth0442
import Cloud.Middle.NativeToFifth0443
import Cloud.Middle.NativeToFifth0444
import Cloud.Middle.NativeToFifth0445
import Cloud.Middle.NativeToFifth0446
import Cloud.Middle.NativeToFifth0447
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup13
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 416 ≤ n) (hi : n < 448)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0416.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0417.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0418.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0419.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0420.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0421.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0422.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0423.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0424.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0425.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0426.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0427.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0428.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0429.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0430.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0431.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0432.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0433.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0434.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0435.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0436.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0437.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0438.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0439.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0440.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0441.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0442.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0443.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0444.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0445.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0446.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0447.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup13
