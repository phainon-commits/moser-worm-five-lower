import Cloud.Middle.TailToMixed0224
import Cloud.Middle.TailToMixed0225
import Cloud.Middle.TailToMixed0226
import Cloud.Middle.TailToMixed0227
import Cloud.Middle.TailToMixed0228
import Cloud.Middle.TailToMixed0229
import Cloud.Middle.TailToMixed0230
import Cloud.Middle.TailToMixed0231
import Cloud.Middle.TailToMixed0232
import Cloud.Middle.TailToMixed0233
import Cloud.Middle.TailToMixed0234
import Cloud.Middle.TailToMixed0235
import Cloud.Middle.TailToMixed0236
import Cloud.Middle.TailToMixed0237
import Cloud.Middle.TailToMixed0238
import Cloud.Middle.TailToMixed0239
import Cloud.Middle.TailToMixed0240
import Cloud.Middle.TailToMixed0241
import Cloud.Middle.TailToMixed0242
import Cloud.Middle.TailToMixed0243
import Cloud.Middle.TailToMixed0244
import Cloud.Middle.TailToMixed0245
import Cloud.Middle.TailToMixed0246
import Cloud.Middle.TailToMixed0247
import Cloud.Middle.TailToMixed0248
import Cloud.Middle.TailToMixed0249
import Cloud.Middle.TailToMixed0250
import Cloud.Middle.TailToMixed0251
import Cloud.Middle.TailToMixed0252
import Cloud.Middle.TailToMixed0253
import Cloud.Middle.TailToMixed0254
import Cloud.Middle.TailToMixed0255
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup07
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 224 ≤ n) (hi : n < 256)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0224.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0225.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0226.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0227.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0228.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0229.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0230.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0231.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0232.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0233.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0234.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0235.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0236.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0237.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0238.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0239.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0240.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0241.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0242.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0243.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0244.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0245.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0246.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0247.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0248.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0249.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0250.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0251.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0252.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0253.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0254.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0255.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup07
