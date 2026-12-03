import Cloud.Middle.HybridToNative0608
import Cloud.Middle.HybridToNative0609
import Cloud.Middle.HybridToNative0610
import Cloud.Middle.HybridToNative0611
import Cloud.Middle.HybridToNative0612
import Cloud.Middle.HybridToNative0613
import Cloud.Middle.HybridToNative0614
import Cloud.Middle.HybridToNative0615
import Cloud.Middle.HybridToNative0616
import Cloud.Middle.HybridToNative0617
import Cloud.Middle.HybridToNative0618
import Cloud.Middle.HybridToNative0619
import Cloud.Middle.HybridToNative0620
import Cloud.Middle.HybridToNative0621
import Cloud.Middle.HybridToNative0622
import Cloud.Middle.HybridToNative0623
import Cloud.Middle.HybridToNative0624
import Cloud.Middle.HybridToNative0625
import Cloud.Middle.HybridToNative0626
import Cloud.Middle.HybridToNative0627
import Cloud.Middle.HybridToNative0628
import Cloud.Middle.HybridToNative0629
import Cloud.Middle.HybridToNative0630
import Cloud.Middle.HybridToNative0631
import Cloud.Middle.HybridToNative0632
import Cloud.Middle.HybridToNative0633
import Cloud.Middle.HybridToNative0634
import Cloud.Middle.HybridToNative0635
import Cloud.Middle.HybridToNative0636
import Cloud.Middle.HybridToNative0637
import Cloud.Middle.HybridToNative0638
import Cloud.Middle.HybridToNative0639
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup19
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 608 ≤ n) (hi : n < 640)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0608.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0609.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0610.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0611.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0612.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0613.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0614.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0615.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0616.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0617.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0618.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0619.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0620.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0621.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0622.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0623.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0624.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0625.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0626.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0627.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0628.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0629.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0630.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0631.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0632.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0633.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0634.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0635.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0636.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0637.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0638.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0639.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup19
