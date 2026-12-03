import Cloud.Middle.NativeToFifth0224
import Cloud.Middle.NativeToFifth0225
import Cloud.Middle.NativeToFifth0226
import Cloud.Middle.NativeToFifth0227
import Cloud.Middle.NativeToFifth0228
import Cloud.Middle.NativeToFifth0229
import Cloud.Middle.NativeToFifth0230
import Cloud.Middle.NativeToFifth0231
import Cloud.Middle.NativeToFifth0232
import Cloud.Middle.NativeToFifth0233
import Cloud.Middle.NativeToFifth0234
import Cloud.Middle.NativeToFifth0235
import Cloud.Middle.NativeToFifth0236
import Cloud.Middle.NativeToFifth0237
import Cloud.Middle.NativeToFifth0238
import Cloud.Middle.NativeToFifth0239
import Cloud.Middle.NativeToFifth0240
import Cloud.Middle.NativeToFifth0241
import Cloud.Middle.NativeToFifth0242
import Cloud.Middle.NativeToFifth0243
import Cloud.Middle.NativeToFifth0244
import Cloud.Middle.NativeToFifth0245
import Cloud.Middle.NativeToFifth0246
import Cloud.Middle.NativeToFifth0247
import Cloud.Middle.NativeToFifth0248
import Cloud.Middle.NativeToFifth0249
import Cloud.Middle.NativeToFifth0250
import Cloud.Middle.NativeToFifth0251
import Cloud.Middle.NativeToFifth0252
import Cloud.Middle.NativeToFifth0253
import Cloud.Middle.NativeToFifth0254
import Cloud.Middle.NativeToFifth0255
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup07
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 224 ≤ n) (hi : n < 256)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0224.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0225.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0226.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0227.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0228.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0229.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0230.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0231.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0232.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0233.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0234.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0235.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0236.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0237.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0238.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0239.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0240.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0241.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0242.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0243.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0244.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0245.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0246.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0247.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0248.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0249.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0250.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0251.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0252.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0253.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0254.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0255.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup07
