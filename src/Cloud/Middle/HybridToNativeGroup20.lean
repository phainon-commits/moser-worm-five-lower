import Cloud.Middle.HybridToNative0640
import Cloud.Middle.HybridToNative0641
import Cloud.Middle.HybridToNative0642
import Cloud.Middle.HybridToNative0643
import Cloud.Middle.HybridToNative0644
import Cloud.Middle.HybridToNative0645
import Cloud.Middle.HybridToNative0646
import Cloud.Middle.HybridToNative0647
import Cloud.Middle.HybridToNative0648
import Cloud.Middle.HybridToNative0649
import Cloud.Middle.HybridToNative0650
import Cloud.Middle.HybridToNative0651
import Cloud.Middle.HybridToNative0652
import Cloud.Middle.HybridToNative0653
import Cloud.Middle.HybridToNative0654
import Cloud.Middle.HybridToNative0655
import Cloud.Middle.HybridToNative0656
import Cloud.Middle.HybridToNative0657
import Cloud.Middle.HybridToNative0658
import Cloud.Middle.HybridToNative0659
import Cloud.Middle.HybridToNative0660
import Cloud.Middle.HybridToNative0661
import Cloud.Middle.HybridToNative0662
import Cloud.Middle.HybridToNative0663
import Cloud.Middle.HybridToNative0664
import Cloud.Middle.HybridToNative0665
import Cloud.Middle.HybridToNative0666
import Cloud.Middle.HybridToNative0667
import Cloud.Middle.HybridToNative0668
import Cloud.Middle.HybridToNative0669
import Cloud.Middle.HybridToNative0670
import Cloud.Middle.HybridToNative0671
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup20
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 640 ≤ n) (hi : n < 672)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0640.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0641.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0642.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0643.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0644.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0645.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0646.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0647.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0648.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0649.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0650.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0651.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0652.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0653.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0654.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0655.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0656.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0657.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0658.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0659.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0660.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0661.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0662.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0663.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0664.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0665.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0666.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0667.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0668.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0669.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0670.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0671.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup20
