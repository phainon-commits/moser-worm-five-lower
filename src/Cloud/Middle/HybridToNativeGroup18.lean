import Cloud.Middle.HybridToNative0576
import Cloud.Middle.HybridToNative0577
import Cloud.Middle.HybridToNative0578
import Cloud.Middle.HybridToNative0579
import Cloud.Middle.HybridToNative0580
import Cloud.Middle.HybridToNative0581
import Cloud.Middle.HybridToNative0582
import Cloud.Middle.HybridToNative0583
import Cloud.Middle.HybridToNative0584
import Cloud.Middle.HybridToNative0585
import Cloud.Middle.HybridToNative0586
import Cloud.Middle.HybridToNative0587
import Cloud.Middle.HybridToNative0588
import Cloud.Middle.HybridToNative0589
import Cloud.Middle.HybridToNative0590
import Cloud.Middle.HybridToNative0591
import Cloud.Middle.HybridToNative0592
import Cloud.Middle.HybridToNative0593
import Cloud.Middle.HybridToNative0594
import Cloud.Middle.HybridToNative0595
import Cloud.Middle.HybridToNative0596
import Cloud.Middle.HybridToNative0597
import Cloud.Middle.HybridToNative0598
import Cloud.Middle.HybridToNative0599
import Cloud.Middle.HybridToNative0600
import Cloud.Middle.HybridToNative0601
import Cloud.Middle.HybridToNative0602
import Cloud.Middle.HybridToNative0603
import Cloud.Middle.HybridToNative0604
import Cloud.Middle.HybridToNative0605
import Cloud.Middle.HybridToNative0606
import Cloud.Middle.HybridToNative0607
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup18
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 576 ≤ n) (hi : n < 608)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0576.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0577.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0578.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0579.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0580.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0581.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0582.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0583.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0584.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0585.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0586.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0587.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0588.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0589.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0590.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0591.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0592.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0593.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0594.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0595.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0596.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0597.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0598.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0599.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0600.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0601.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0602.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0603.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0604.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0605.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0606.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0607.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup18
