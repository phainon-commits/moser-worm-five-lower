import Cloud.Middle.HybridToNative0512
import Cloud.Middle.HybridToNative0513
import Cloud.Middle.HybridToNative0514
import Cloud.Middle.HybridToNative0515
import Cloud.Middle.HybridToNative0516
import Cloud.Middle.HybridToNative0517
import Cloud.Middle.HybridToNative0518
import Cloud.Middle.HybridToNative0519
import Cloud.Middle.HybridToNative0520
import Cloud.Middle.HybridToNative0521
import Cloud.Middle.HybridToNative0522
import Cloud.Middle.HybridToNative0523
import Cloud.Middle.HybridToNative0524
import Cloud.Middle.HybridToNative0525
import Cloud.Middle.HybridToNative0526
import Cloud.Middle.HybridToNative0527
import Cloud.Middle.HybridToNative0528
import Cloud.Middle.HybridToNative0529
import Cloud.Middle.HybridToNative0530
import Cloud.Middle.HybridToNative0531
import Cloud.Middle.HybridToNative0532
import Cloud.Middle.HybridToNative0533
import Cloud.Middle.HybridToNative0534
import Cloud.Middle.HybridToNative0535
import Cloud.Middle.HybridToNative0536
import Cloud.Middle.HybridToNative0537
import Cloud.Middle.HybridToNative0538
import Cloud.Middle.HybridToNative0539
import Cloud.Middle.HybridToNative0540
import Cloud.Middle.HybridToNative0541
import Cloud.Middle.HybridToNative0542
import Cloud.Middle.HybridToNative0543
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup16
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 512 ≤ n) (hi : n < 544)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0512.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0513.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0514.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0515.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0516.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0517.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0518.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0519.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0520.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0521.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0522.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0523.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0524.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0525.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0526.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0527.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0528.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0529.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0530.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0531.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0532.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0533.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0534.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0535.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0536.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0537.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0538.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0539.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0540.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0541.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0542.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0543.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup16
