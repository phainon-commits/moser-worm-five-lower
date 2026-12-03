import Cloud.Middle.HybridToNative0448
import Cloud.Middle.HybridToNative0449
import Cloud.Middle.HybridToNative0450
import Cloud.Middle.HybridToNative0451
import Cloud.Middle.HybridToNative0452
import Cloud.Middle.HybridToNative0453
import Cloud.Middle.HybridToNative0454
import Cloud.Middle.HybridToNative0455
import Cloud.Middle.HybridToNative0456
import Cloud.Middle.HybridToNative0457
import Cloud.Middle.HybridToNative0458
import Cloud.Middle.HybridToNative0459
import Cloud.Middle.HybridToNative0460
import Cloud.Middle.HybridToNative0461
import Cloud.Middle.HybridToNative0462
import Cloud.Middle.HybridToNative0463
import Cloud.Middle.HybridToNative0464
import Cloud.Middle.HybridToNative0465
import Cloud.Middle.HybridToNative0466
import Cloud.Middle.HybridToNative0467
import Cloud.Middle.HybridToNative0468
import Cloud.Middle.HybridToNative0469
import Cloud.Middle.HybridToNative0470
import Cloud.Middle.HybridToNative0471
import Cloud.Middle.HybridToNative0472
import Cloud.Middle.HybridToNative0473
import Cloud.Middle.HybridToNative0474
import Cloud.Middle.HybridToNative0475
import Cloud.Middle.HybridToNative0476
import Cloud.Middle.HybridToNative0477
import Cloud.Middle.HybridToNative0478
import Cloud.Middle.HybridToNative0479
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup14
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 448 ≤ n) (hi : n < 480)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0448.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0449.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0450.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0451.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0452.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0453.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0454.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0455.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0456.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0457.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0458.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0459.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0460.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0461.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0462.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0463.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0464.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0465.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0466.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0467.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0468.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0469.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0470.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0471.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0472.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0473.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0474.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0475.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0476.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0477.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0478.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0479.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup14
