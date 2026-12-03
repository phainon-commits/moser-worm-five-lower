import Cloud.Middle.TailToMixed0768
import Cloud.Middle.TailToMixed0769
import Cloud.Middle.TailToMixed0770
import Cloud.Middle.TailToMixed0771
import Cloud.Middle.TailToMixed0772
import Cloud.Middle.TailToMixed0773
import Cloud.Middle.TailToMixed0774
import Cloud.Middle.TailToMixed0775
import Cloud.Middle.TailToMixed0776
import Cloud.Middle.TailToMixed0777
import Cloud.Middle.TailToMixed0778
import Cloud.Middle.TailToMixed0779
import Cloud.Middle.TailToMixed0780
import Cloud.Middle.TailToMixed0781
import Cloud.Middle.TailToMixed0782
import Cloud.Middle.TailToMixed0783
import Cloud.Middle.TailToMixed0784
import Cloud.Middle.TailToMixed0785
import Cloud.Middle.TailToMixed0786
import Cloud.Middle.TailToMixed0787
import Cloud.Middle.TailToMixed0788
import Cloud.Middle.TailToMixed0789
import Cloud.Middle.TailToMixed0790
import Cloud.Middle.TailToMixed0791
import Cloud.Middle.TailToMixed0792
import Cloud.Middle.TailToMixed0793
import Cloud.Middle.TailToMixed0794
import Cloud.Middle.TailToMixed0795
import Cloud.Middle.TailToMixed0796
import Cloud.Middle.TailToMixed0797
import Cloud.Middle.TailToMixed0798
import Cloud.Middle.TailToMixed0799
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup24
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 768 ≤ n) (hi : n < 800)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0768.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0769.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0770.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0771.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0772.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0773.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0774.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0775.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0776.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0777.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0778.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0779.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0780.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0781.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0782.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0783.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0784.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0785.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0786.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0787.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0788.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0789.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0790.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0791.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0792.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0793.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0794.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0795.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0796.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0797.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0798.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0799.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup24
