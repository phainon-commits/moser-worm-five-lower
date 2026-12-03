import Cloud.Middle.TailToMixed0896
import Cloud.Middle.TailToMixed0897
import Cloud.Middle.TailToMixed0898
import Cloud.Middle.TailToMixed0899
import Cloud.Middle.TailToMixed0900
import Cloud.Middle.TailToMixed0901
import Cloud.Middle.TailToMixed0902
import Cloud.Middle.TailToMixed0903
import Cloud.Middle.TailToMixed0904
import Cloud.Middle.TailToMixed0905
import Cloud.Middle.TailToMixed0906
import Cloud.Middle.TailToMixed0907
import Cloud.Middle.TailToMixed0908
import Cloud.Middle.TailToMixed0909
import Cloud.Middle.TailToMixed0910
import Cloud.Middle.TailToMixed0911
import Cloud.Middle.TailToMixed0912
import Cloud.Middle.TailToMixed0913
import Cloud.Middle.TailToMixed0914
import Cloud.Middle.TailToMixed0915
import Cloud.Middle.TailToMixed0916
import Cloud.Middle.TailToMixed0917
import Cloud.Middle.TailToMixed0918
import Cloud.Middle.TailToMixed0919
import Cloud.Middle.TailToMixed0920
import Cloud.Middle.TailToMixed0921
import Cloud.Middle.TailToMixed0922
import Cloud.Middle.TailToMixed0923
import Cloud.Middle.TailToMixed0924
import Cloud.Middle.TailToMixed0925
import Cloud.Middle.TailToMixed0926
import Cloud.Middle.TailToMixed0927
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 896 ≤ n) (hi : n < 928)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0896.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0897.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0898.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0899.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0900.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0901.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0902.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0903.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0904.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0905.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0906.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0907.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0908.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0909.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0910.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0911.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0912.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0913.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0914.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0915.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0916.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0917.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0918.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0919.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0920.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0921.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0922.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0923.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0924.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0925.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0926.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0927.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup28
