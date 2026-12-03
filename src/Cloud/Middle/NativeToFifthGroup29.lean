import Cloud.Middle.NativeToFifth0928
import Cloud.Middle.NativeToFifth0929
import Cloud.Middle.NativeToFifth0930
import Cloud.Middle.NativeToFifth0931
import Cloud.Middle.NativeToFifth0932
import Cloud.Middle.NativeToFifth0933
import Cloud.Middle.NativeToFifth0934
import Cloud.Middle.NativeToFifth0935
import Cloud.Middle.NativeToFifth0936
import Cloud.Middle.NativeToFifth0937
import Cloud.Middle.NativeToFifth0938
import Cloud.Middle.NativeToFifth0939
import Cloud.Middle.NativeToFifth0940
import Cloud.Middle.NativeToFifth0941
import Cloud.Middle.NativeToFifth0942
import Cloud.Middle.NativeToFifth0943
import Cloud.Middle.NativeToFifth0944
import Cloud.Middle.NativeToFifth0945
import Cloud.Middle.NativeToFifth0946
import Cloud.Middle.NativeToFifth0947
import Cloud.Middle.NativeToFifth0948
import Cloud.Middle.NativeToFifth0949
import Cloud.Middle.NativeToFifth0950
import Cloud.Middle.NativeToFifth0951
import Cloud.Middle.NativeToFifth0952
import Cloud.Middle.NativeToFifth0953
import Cloud.Middle.NativeToFifth0954
import Cloud.Middle.NativeToFifth0955
import Cloud.Middle.NativeToFifth0956
import Cloud.Middle.NativeToFifth0957
import Cloud.Middle.NativeToFifth0958
import Cloud.Middle.NativeToFifth0959
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup29
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 928 ≤ n) (hi : n < 960)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0928.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0929.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0930.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0931.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0932.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0933.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0934.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0935.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0936.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0937.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0938.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0939.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0940.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0941.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0942.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0943.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0944.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0945.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0946.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0947.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0948.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0949.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0950.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0951.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0952.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0953.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0954.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0955.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0956.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0957.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0958.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0959.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup29
