import Cloud.Middle.TailToMixed0448
import Cloud.Middle.TailToMixed0449
import Cloud.Middle.TailToMixed0450
import Cloud.Middle.TailToMixed0451
import Cloud.Middle.TailToMixed0452
import Cloud.Middle.TailToMixed0453
import Cloud.Middle.TailToMixed0454
import Cloud.Middle.TailToMixed0455
import Cloud.Middle.TailToMixed0456
import Cloud.Middle.TailToMixed0457
import Cloud.Middle.TailToMixed0458
import Cloud.Middle.TailToMixed0459
import Cloud.Middle.TailToMixed0460
import Cloud.Middle.TailToMixed0461
import Cloud.Middle.TailToMixed0462
import Cloud.Middle.TailToMixed0463
import Cloud.Middle.TailToMixed0464
import Cloud.Middle.TailToMixed0465
import Cloud.Middle.TailToMixed0466
import Cloud.Middle.TailToMixed0467
import Cloud.Middle.TailToMixed0468
import Cloud.Middle.TailToMixed0469
import Cloud.Middle.TailToMixed0470
import Cloud.Middle.TailToMixed0471
import Cloud.Middle.TailToMixed0472
import Cloud.Middle.TailToMixed0473
import Cloud.Middle.TailToMixed0474
import Cloud.Middle.TailToMixed0475
import Cloud.Middle.TailToMixed0476
import Cloud.Middle.TailToMixed0477
import Cloud.Middle.TailToMixed0478
import Cloud.Middle.TailToMixed0479
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup14
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 448 ≤ n) (hi : n < 480)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0448.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0449.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0450.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0451.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0452.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0453.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0454.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0455.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0456.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0457.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0458.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0459.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0460.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0461.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0462.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0463.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0464.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0465.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0466.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0467.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0468.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0469.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0470.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0471.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0472.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0473.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0474.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0475.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0476.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0477.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0478.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0479.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup14
