import Cloud.Middle.NativeToFifth0448
import Cloud.Middle.NativeToFifth0449
import Cloud.Middle.NativeToFifth0450
import Cloud.Middle.NativeToFifth0451
import Cloud.Middle.NativeToFifth0452
import Cloud.Middle.NativeToFifth0453
import Cloud.Middle.NativeToFifth0454
import Cloud.Middle.NativeToFifth0455
import Cloud.Middle.NativeToFifth0456
import Cloud.Middle.NativeToFifth0457
import Cloud.Middle.NativeToFifth0458
import Cloud.Middle.NativeToFifth0459
import Cloud.Middle.NativeToFifth0460
import Cloud.Middle.NativeToFifth0461
import Cloud.Middle.NativeToFifth0462
import Cloud.Middle.NativeToFifth0463
import Cloud.Middle.NativeToFifth0464
import Cloud.Middle.NativeToFifth0465
import Cloud.Middle.NativeToFifth0466
import Cloud.Middle.NativeToFifth0467
import Cloud.Middle.NativeToFifth0468
import Cloud.Middle.NativeToFifth0469
import Cloud.Middle.NativeToFifth0470
import Cloud.Middle.NativeToFifth0471
import Cloud.Middle.NativeToFifth0472
import Cloud.Middle.NativeToFifth0473
import Cloud.Middle.NativeToFifth0474
import Cloud.Middle.NativeToFifth0475
import Cloud.Middle.NativeToFifth0476
import Cloud.Middle.NativeToFifth0477
import Cloud.Middle.NativeToFifth0478
import Cloud.Middle.NativeToFifth0479
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup14
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 448 ≤ n) (hi : n < 480)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0448.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0449.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0450.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0451.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0452.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0453.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0454.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0455.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0456.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0457.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0458.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0459.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0460.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0461.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0462.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0463.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0464.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0465.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0466.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0467.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0468.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0469.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0470.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0471.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0472.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0473.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0474.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0475.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0476.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0477.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0478.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0479.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup14
