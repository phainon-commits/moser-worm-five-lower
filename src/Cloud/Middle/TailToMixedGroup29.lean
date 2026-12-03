import Cloud.Middle.TailToMixed0928
import Cloud.Middle.TailToMixed0929
import Cloud.Middle.TailToMixed0930
import Cloud.Middle.TailToMixed0931
import Cloud.Middle.TailToMixed0932
import Cloud.Middle.TailToMixed0933
import Cloud.Middle.TailToMixed0934
import Cloud.Middle.TailToMixed0935
import Cloud.Middle.TailToMixed0936
import Cloud.Middle.TailToMixed0937
import Cloud.Middle.TailToMixed0938
import Cloud.Middle.TailToMixed0939
import Cloud.Middle.TailToMixed0940
import Cloud.Middle.TailToMixed0941
import Cloud.Middle.TailToMixed0942
import Cloud.Middle.TailToMixed0943
import Cloud.Middle.TailToMixed0944
import Cloud.Middle.TailToMixed0945
import Cloud.Middle.TailToMixed0946
import Cloud.Middle.TailToMixed0947
import Cloud.Middle.TailToMixed0948
import Cloud.Middle.TailToMixed0949
import Cloud.Middle.TailToMixed0950
import Cloud.Middle.TailToMixed0951
import Cloud.Middle.TailToMixed0952
import Cloud.Middle.TailToMixed0953
import Cloud.Middle.TailToMixed0954
import Cloud.Middle.TailToMixed0955
import Cloud.Middle.TailToMixed0956
import Cloud.Middle.TailToMixed0957
import Cloud.Middle.TailToMixed0958
import Cloud.Middle.TailToMixed0959
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup29
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 928 ≤ n) (hi : n < 960)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0928.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0929.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0930.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0931.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0932.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0933.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0934.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0935.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0936.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0937.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0938.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0939.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0940.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0941.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0942.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0943.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0944.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0945.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0946.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0947.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0948.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0949.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0950.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0951.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0952.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0953.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0954.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0955.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0956.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0957.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0958.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0959.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup29
