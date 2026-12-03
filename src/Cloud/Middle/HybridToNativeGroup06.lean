import Cloud.Middle.HybridToNative0192
import Cloud.Middle.HybridToNative0193
import Cloud.Middle.HybridToNative0194
import Cloud.Middle.HybridToNative0195
import Cloud.Middle.HybridToNative0196
import Cloud.Middle.HybridToNative0197
import Cloud.Middle.HybridToNative0198
import Cloud.Middle.HybridToNative0199
import Cloud.Middle.HybridToNative0200
import Cloud.Middle.HybridToNative0201
import Cloud.Middle.HybridToNative0202
import Cloud.Middle.HybridToNative0203
import Cloud.Middle.HybridToNative0204
import Cloud.Middle.HybridToNative0205
import Cloud.Middle.HybridToNative0206
import Cloud.Middle.HybridToNative0207
import Cloud.Middle.HybridToNative0208
import Cloud.Middle.HybridToNative0209
import Cloud.Middle.HybridToNative0210
import Cloud.Middle.HybridToNative0211
import Cloud.Middle.HybridToNative0212
import Cloud.Middle.HybridToNative0213
import Cloud.Middle.HybridToNative0214
import Cloud.Middle.HybridToNative0215
import Cloud.Middle.HybridToNative0216
import Cloud.Middle.HybridToNative0217
import Cloud.Middle.HybridToNative0218
import Cloud.Middle.HybridToNative0219
import Cloud.Middle.HybridToNative0220
import Cloud.Middle.HybridToNative0221
import Cloud.Middle.HybridToNative0222
import Cloud.Middle.HybridToNative0223
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup06
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 192 ≤ n) (hi : n < 224)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0192.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0193.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0194.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0195.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0196.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0197.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0198.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0199.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0200.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0201.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0202.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0203.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0204.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0205.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0206.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0207.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0208.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0209.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0210.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0211.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0212.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0213.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0214.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0215.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0216.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0217.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0218.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0219.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0220.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0221.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0222.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0223.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup06
