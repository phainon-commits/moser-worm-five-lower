import Cloud.Middle.NativeToFifth0896
import Cloud.Middle.NativeToFifth0897
import Cloud.Middle.NativeToFifth0898
import Cloud.Middle.NativeToFifth0899
import Cloud.Middle.NativeToFifth0900
import Cloud.Middle.NativeToFifth0901
import Cloud.Middle.NativeToFifth0902
import Cloud.Middle.NativeToFifth0903
import Cloud.Middle.NativeToFifth0904
import Cloud.Middle.NativeToFifth0905
import Cloud.Middle.NativeToFifth0906
import Cloud.Middle.NativeToFifth0907
import Cloud.Middle.NativeToFifth0908
import Cloud.Middle.NativeToFifth0909
import Cloud.Middle.NativeToFifth0910
import Cloud.Middle.NativeToFifth0911
import Cloud.Middle.NativeToFifth0912
import Cloud.Middle.NativeToFifth0913
import Cloud.Middle.NativeToFifth0914
import Cloud.Middle.NativeToFifth0915
import Cloud.Middle.NativeToFifth0916
import Cloud.Middle.NativeToFifth0917
import Cloud.Middle.NativeToFifth0918
import Cloud.Middle.NativeToFifth0919
import Cloud.Middle.NativeToFifth0920
import Cloud.Middle.NativeToFifth0921
import Cloud.Middle.NativeToFifth0922
import Cloud.Middle.NativeToFifth0923
import Cloud.Middle.NativeToFifth0924
import Cloud.Middle.NativeToFifth0925
import Cloud.Middle.NativeToFifth0926
import Cloud.Middle.NativeToFifth0927
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 896 ≤ n) (hi : n < 928)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0896.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0897.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0898.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0899.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0900.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0901.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0902.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0903.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0904.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0905.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0906.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0907.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0908.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0909.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0910.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0911.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0912.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0913.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0914.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0915.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0916.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0917.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0918.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0919.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0920.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0921.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0922.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0923.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0924.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0925.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0926.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0927.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup28
