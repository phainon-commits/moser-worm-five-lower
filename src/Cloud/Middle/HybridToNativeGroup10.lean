import Cloud.Middle.HybridToNative0320
import Cloud.Middle.HybridToNative0321
import Cloud.Middle.HybridToNative0322
import Cloud.Middle.HybridToNative0323
import Cloud.Middle.HybridToNative0324
import Cloud.Middle.HybridToNative0325
import Cloud.Middle.HybridToNative0326
import Cloud.Middle.HybridToNative0327
import Cloud.Middle.HybridToNative0328
import Cloud.Middle.HybridToNative0329
import Cloud.Middle.HybridToNative0330
import Cloud.Middle.HybridToNative0331
import Cloud.Middle.HybridToNative0332
import Cloud.Middle.HybridToNative0333
import Cloud.Middle.HybridToNative0334
import Cloud.Middle.HybridToNative0335
import Cloud.Middle.HybridToNative0336
import Cloud.Middle.HybridToNative0337
import Cloud.Middle.HybridToNative0338
import Cloud.Middle.HybridToNative0339
import Cloud.Middle.HybridToNative0340
import Cloud.Middle.HybridToNative0341
import Cloud.Middle.HybridToNative0342
import Cloud.Middle.HybridToNative0343
import Cloud.Middle.HybridToNative0344
import Cloud.Middle.HybridToNative0345
import Cloud.Middle.HybridToNative0346
import Cloud.Middle.HybridToNative0347
import Cloud.Middle.HybridToNative0348
import Cloud.Middle.HybridToNative0349
import Cloud.Middle.HybridToNative0350
import Cloud.Middle.HybridToNative0351
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup10
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 320 ≤ n) (hi : n < 352)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0320.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0321.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0322.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0323.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0324.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0325.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0326.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0327.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0328.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0329.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0330.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0331.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0332.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0333.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0334.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0335.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0336.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0337.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0338.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0339.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0340.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0341.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0342.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0343.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0344.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0345.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0346.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0347.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0348.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0349.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0350.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0351.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup10
