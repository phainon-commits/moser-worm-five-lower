import Cloud.Middle.HybridToNative0768
import Cloud.Middle.HybridToNative0769
import Cloud.Middle.HybridToNative0770
import Cloud.Middle.HybridToNative0771
import Cloud.Middle.HybridToNative0772
import Cloud.Middle.HybridToNative0773
import Cloud.Middle.HybridToNative0774
import Cloud.Middle.HybridToNative0775
import Cloud.Middle.HybridToNative0776
import Cloud.Middle.HybridToNative0777
import Cloud.Middle.HybridToNative0778
import Cloud.Middle.HybridToNative0779
import Cloud.Middle.HybridToNative0780
import Cloud.Middle.HybridToNative0781
import Cloud.Middle.HybridToNative0782
import Cloud.Middle.HybridToNative0783
import Cloud.Middle.HybridToNative0784
import Cloud.Middle.HybridToNative0785
import Cloud.Middle.HybridToNative0786
import Cloud.Middle.HybridToNative0787
import Cloud.Middle.HybridToNative0788
import Cloud.Middle.HybridToNative0789
import Cloud.Middle.HybridToNative0790
import Cloud.Middle.HybridToNative0791
import Cloud.Middle.HybridToNative0792
import Cloud.Middle.HybridToNative0793
import Cloud.Middle.HybridToNative0794
import Cloud.Middle.HybridToNative0795
import Cloud.Middle.HybridToNative0796
import Cloud.Middle.HybridToNative0797
import Cloud.Middle.HybridToNative0798
import Cloud.Middle.HybridToNative0799
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup24
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 768 ≤ n) (hi : n < 800)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0768.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0769.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0770.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0771.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0772.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0773.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0774.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0775.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0776.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0777.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0778.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0779.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0780.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0781.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0782.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0783.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0784.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0785.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0786.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0787.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0788.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0789.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0790.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0791.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0792.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0793.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0794.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0795.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0796.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0797.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0798.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0799.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup24
