import Cloud.Middle.HybridToNative0256
import Cloud.Middle.HybridToNative0257
import Cloud.Middle.HybridToNative0258
import Cloud.Middle.HybridToNative0259
import Cloud.Middle.HybridToNative0260
import Cloud.Middle.HybridToNative0261
import Cloud.Middle.HybridToNative0262
import Cloud.Middle.HybridToNative0263
import Cloud.Middle.HybridToNative0264
import Cloud.Middle.HybridToNative0265
import Cloud.Middle.HybridToNative0266
import Cloud.Middle.HybridToNative0267
import Cloud.Middle.HybridToNative0268
import Cloud.Middle.HybridToNative0269
import Cloud.Middle.HybridToNative0270
import Cloud.Middle.HybridToNative0271
import Cloud.Middle.HybridToNative0272
import Cloud.Middle.HybridToNative0273
import Cloud.Middle.HybridToNative0274
import Cloud.Middle.HybridToNative0275
import Cloud.Middle.HybridToNative0276
import Cloud.Middle.HybridToNative0277
import Cloud.Middle.HybridToNative0278
import Cloud.Middle.HybridToNative0279
import Cloud.Middle.HybridToNative0280
import Cloud.Middle.HybridToNative0281
import Cloud.Middle.HybridToNative0282
import Cloud.Middle.HybridToNative0283
import Cloud.Middle.HybridToNative0284
import Cloud.Middle.HybridToNative0285
import Cloud.Middle.HybridToNative0286
import Cloud.Middle.HybridToNative0287
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup08
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 256 ≤ n) (hi : n < 288)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0256.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0257.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0258.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0259.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0260.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0261.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0262.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0263.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0264.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0265.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0266.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0267.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0268.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0269.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0270.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0271.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0272.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0273.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0274.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0275.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0276.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0277.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0278.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0279.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0280.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0281.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0282.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0283.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0284.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0285.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0286.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0287.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup08
