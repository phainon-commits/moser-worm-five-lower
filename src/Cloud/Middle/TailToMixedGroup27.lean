import Cloud.Middle.TailToMixed0864
import Cloud.Middle.TailToMixed0865
import Cloud.Middle.TailToMixed0866
import Cloud.Middle.TailToMixed0867
import Cloud.Middle.TailToMixed0868
import Cloud.Middle.TailToMixed0869
import Cloud.Middle.TailToMixed0870
import Cloud.Middle.TailToMixed0871
import Cloud.Middle.TailToMixed0872
import Cloud.Middle.TailToMixed0873
import Cloud.Middle.TailToMixed0874
import Cloud.Middle.TailToMixed0875
import Cloud.Middle.TailToMixed0876
import Cloud.Middle.TailToMixed0877
import Cloud.Middle.TailToMixed0878
import Cloud.Middle.TailToMixed0879
import Cloud.Middle.TailToMixed0880
import Cloud.Middle.TailToMixed0881
import Cloud.Middle.TailToMixed0882
import Cloud.Middle.TailToMixed0883
import Cloud.Middle.TailToMixed0884
import Cloud.Middle.TailToMixed0885
import Cloud.Middle.TailToMixed0886
import Cloud.Middle.TailToMixed0887
import Cloud.Middle.TailToMixed0888
import Cloud.Middle.TailToMixed0889
import Cloud.Middle.TailToMixed0890
import Cloud.Middle.TailToMixed0891
import Cloud.Middle.TailToMixed0892
import Cloud.Middle.TailToMixed0893
import Cloud.Middle.TailToMixed0894
import Cloud.Middle.TailToMixed0895
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup27
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 864 ≤ n) (hi : n < 896)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0864.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0865.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0866.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0867.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0868.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0869.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0870.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0871.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0872.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0873.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0874.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0875.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0876.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0877.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0878.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0879.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0880.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0881.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0882.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0883.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0884.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0885.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0886.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0887.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0888.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0889.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0890.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0891.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0892.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0893.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0894.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0895.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup27
