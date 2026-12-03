import Cloud.Middle.HybridToNative0736
import Cloud.Middle.HybridToNative0737
import Cloud.Middle.HybridToNative0738
import Cloud.Middle.HybridToNative0739
import Cloud.Middle.HybridToNative0740
import Cloud.Middle.HybridToNative0741
import Cloud.Middle.HybridToNative0742
import Cloud.Middle.HybridToNative0743
import Cloud.Middle.HybridToNative0744
import Cloud.Middle.HybridToNative0745
import Cloud.Middle.HybridToNative0746
import Cloud.Middle.HybridToNative0747
import Cloud.Middle.HybridToNative0748
import Cloud.Middle.HybridToNative0749
import Cloud.Middle.HybridToNative0750
import Cloud.Middle.HybridToNative0751
import Cloud.Middle.HybridToNative0752
import Cloud.Middle.HybridToNative0753
import Cloud.Middle.HybridToNative0754
import Cloud.Middle.HybridToNative0755
import Cloud.Middle.HybridToNative0756
import Cloud.Middle.HybridToNative0757
import Cloud.Middle.HybridToNative0758
import Cloud.Middle.HybridToNative0759
import Cloud.Middle.HybridToNative0760
import Cloud.Middle.HybridToNative0761
import Cloud.Middle.HybridToNative0762
import Cloud.Middle.HybridToNative0763
import Cloud.Middle.HybridToNative0764
import Cloud.Middle.HybridToNative0765
import Cloud.Middle.HybridToNative0766
import Cloud.Middle.HybridToNative0767
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup23
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 736 ≤ n) (hi : n < 768)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0736.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0737.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0738.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0739.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0740.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0741.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0742.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0743.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0744.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0745.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0746.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0747.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0748.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0749.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0750.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0751.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0752.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0753.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0754.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0755.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0756.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0757.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0758.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0759.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0760.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0761.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0762.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0763.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0764.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0765.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0766.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0767.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup23
