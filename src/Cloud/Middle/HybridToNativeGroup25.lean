import Cloud.Middle.HybridToNative0800
import Cloud.Middle.HybridToNative0801
import Cloud.Middle.HybridToNative0802
import Cloud.Middle.HybridToNative0803
import Cloud.Middle.HybridToNative0804
import Cloud.Middle.HybridToNative0805
import Cloud.Middle.HybridToNative0806
import Cloud.Middle.HybridToNative0807
import Cloud.Middle.HybridToNative0808
import Cloud.Middle.HybridToNative0809
import Cloud.Middle.HybridToNative0810
import Cloud.Middle.HybridToNative0811
import Cloud.Middle.HybridToNative0812
import Cloud.Middle.HybridToNative0813
import Cloud.Middle.HybridToNative0814
import Cloud.Middle.HybridToNative0815
import Cloud.Middle.HybridToNative0816
import Cloud.Middle.HybridToNative0817
import Cloud.Middle.HybridToNative0818
import Cloud.Middle.HybridToNative0819
import Cloud.Middle.HybridToNative0820
import Cloud.Middle.HybridToNative0821
import Cloud.Middle.HybridToNative0822
import Cloud.Middle.HybridToNative0823
import Cloud.Middle.HybridToNative0824
import Cloud.Middle.HybridToNative0825
import Cloud.Middle.HybridToNative0826
import Cloud.Middle.HybridToNative0827
import Cloud.Middle.HybridToNative0828
import Cloud.Middle.HybridToNative0829
import Cloud.Middle.HybridToNative0830
import Cloud.Middle.HybridToNative0831
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup25
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 800 ≤ n) (hi : n < 832)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0800.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0801.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0802.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0803.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0804.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0805.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0806.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0807.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0808.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0809.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0810.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0811.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0812.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0813.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0814.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0815.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0816.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0817.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0818.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0819.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0820.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0821.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0822.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0823.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0824.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0825.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0826.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0827.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0828.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0829.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0830.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0831.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup25
