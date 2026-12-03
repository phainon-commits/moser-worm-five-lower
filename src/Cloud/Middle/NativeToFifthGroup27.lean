import Cloud.Middle.NativeToFifth0864
import Cloud.Middle.NativeToFifth0865
import Cloud.Middle.NativeToFifth0866
import Cloud.Middle.NativeToFifth0867
import Cloud.Middle.NativeToFifth0868
import Cloud.Middle.NativeToFifth0869
import Cloud.Middle.NativeToFifth0870
import Cloud.Middle.NativeToFifth0871
import Cloud.Middle.NativeToFifth0872
import Cloud.Middle.NativeToFifth0873
import Cloud.Middle.NativeToFifth0874
import Cloud.Middle.NativeToFifth0875
import Cloud.Middle.NativeToFifth0876
import Cloud.Middle.NativeToFifth0877
import Cloud.Middle.NativeToFifth0878
import Cloud.Middle.NativeToFifth0879
import Cloud.Middle.NativeToFifth0880
import Cloud.Middle.NativeToFifth0881
import Cloud.Middle.NativeToFifth0882
import Cloud.Middle.NativeToFifth0883
import Cloud.Middle.NativeToFifth0884
import Cloud.Middle.NativeToFifth0885
import Cloud.Middle.NativeToFifth0886
import Cloud.Middle.NativeToFifth0887
import Cloud.Middle.NativeToFifth0888
import Cloud.Middle.NativeToFifth0889
import Cloud.Middle.NativeToFifth0890
import Cloud.Middle.NativeToFifth0891
import Cloud.Middle.NativeToFifth0892
import Cloud.Middle.NativeToFifth0893
import Cloud.Middle.NativeToFifth0894
import Cloud.Middle.NativeToFifth0895
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup27
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 864 ≤ n) (hi : n < 896)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0864.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0865.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0866.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0867.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0868.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0869.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0870.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0871.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0872.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0873.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0874.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0875.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0876.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0877.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0878.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0879.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0880.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0881.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0882.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0883.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0884.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0885.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0886.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0887.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0888.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0889.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0890.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0891.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0892.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0893.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0894.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0895.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup27
