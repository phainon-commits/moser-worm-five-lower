import Cloud.Middle.HybridToNative0160
import Cloud.Middle.HybridToNative0161
import Cloud.Middle.HybridToNative0162
import Cloud.Middle.HybridToNative0163
import Cloud.Middle.HybridToNative0164
import Cloud.Middle.HybridToNative0165
import Cloud.Middle.HybridToNative0166
import Cloud.Middle.HybridToNative0167
import Cloud.Middle.HybridToNative0168
import Cloud.Middle.HybridToNative0169
import Cloud.Middle.HybridToNative0170
import Cloud.Middle.HybridToNative0171
import Cloud.Middle.HybridToNative0172
import Cloud.Middle.HybridToNative0173
import Cloud.Middle.HybridToNative0174
import Cloud.Middle.HybridToNative0175
import Cloud.Middle.HybridToNative0176
import Cloud.Middle.HybridToNative0177
import Cloud.Middle.HybridToNative0178
import Cloud.Middle.HybridToNative0179
import Cloud.Middle.HybridToNative0180
import Cloud.Middle.HybridToNative0181
import Cloud.Middle.HybridToNative0182
import Cloud.Middle.HybridToNative0183
import Cloud.Middle.HybridToNative0184
import Cloud.Middle.HybridToNative0185
import Cloud.Middle.HybridToNative0186
import Cloud.Middle.HybridToNative0187
import Cloud.Middle.HybridToNative0188
import Cloud.Middle.HybridToNative0189
import Cloud.Middle.HybridToNative0190
import Cloud.Middle.HybridToNative0191
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup05
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 160 ≤ n) (hi : n < 192)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0160.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0161.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0162.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0163.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0164.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0165.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0166.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0167.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0168.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0169.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0170.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0171.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0172.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0173.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0174.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0175.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0176.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0177.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0178.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0179.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0180.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0181.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0182.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0183.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0184.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0185.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0186.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0187.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0188.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0189.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0190.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0191.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup05
