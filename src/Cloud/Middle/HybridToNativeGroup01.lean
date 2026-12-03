import Cloud.Middle.HybridToNative0032
import Cloud.Middle.HybridToNative0033
import Cloud.Middle.HybridToNative0034
import Cloud.Middle.HybridToNative0035
import Cloud.Middle.HybridToNative0036
import Cloud.Middle.HybridToNative0037
import Cloud.Middle.HybridToNative0038
import Cloud.Middle.HybridToNative0039
import Cloud.Middle.HybridToNative0040
import Cloud.Middle.HybridToNative0041
import Cloud.Middle.HybridToNative0042
import Cloud.Middle.HybridToNative0043
import Cloud.Middle.HybridToNative0044
import Cloud.Middle.HybridToNative0045
import Cloud.Middle.HybridToNative0046
import Cloud.Middle.HybridToNative0047
import Cloud.Middle.HybridToNative0048
import Cloud.Middle.HybridToNative0049
import Cloud.Middle.HybridToNative0050
import Cloud.Middle.HybridToNative0051
import Cloud.Middle.HybridToNative0052
import Cloud.Middle.HybridToNative0053
import Cloud.Middle.HybridToNative0054
import Cloud.Middle.HybridToNative0055
import Cloud.Middle.HybridToNative0056
import Cloud.Middle.HybridToNative0057
import Cloud.Middle.HybridToNative0058
import Cloud.Middle.HybridToNative0059
import Cloud.Middle.HybridToNative0060
import Cloud.Middle.HybridToNative0061
import Cloud.Middle.HybridToNative0062
import Cloud.Middle.HybridToNative0063
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup01
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 32 ≤ n) (hi : n < 64)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0032.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0033.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0034.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0035.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0036.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0037.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0038.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0039.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0040.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0041.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0042.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0043.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0044.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0045.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0046.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0047.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0048.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0049.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0050.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0051.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0052.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0053.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0054.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0055.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0056.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0057.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0058.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0059.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0060.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0061.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0062.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0063.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup01
