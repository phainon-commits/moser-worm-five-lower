import Cloud.Middle.NativeToFifth0768
import Cloud.Middle.NativeToFifth0769
import Cloud.Middle.NativeToFifth0770
import Cloud.Middle.NativeToFifth0771
import Cloud.Middle.NativeToFifth0772
import Cloud.Middle.NativeToFifth0773
import Cloud.Middle.NativeToFifth0774
import Cloud.Middle.NativeToFifth0775
import Cloud.Middle.NativeToFifth0776
import Cloud.Middle.NativeToFifth0777
import Cloud.Middle.NativeToFifth0778
import Cloud.Middle.NativeToFifth0779
import Cloud.Middle.NativeToFifth0780
import Cloud.Middle.NativeToFifth0781
import Cloud.Middle.NativeToFifth0782
import Cloud.Middle.NativeToFifth0783
import Cloud.Middle.NativeToFifth0784
import Cloud.Middle.NativeToFifth0785
import Cloud.Middle.NativeToFifth0786
import Cloud.Middle.NativeToFifth0787
import Cloud.Middle.NativeToFifth0788
import Cloud.Middle.NativeToFifth0789
import Cloud.Middle.NativeToFifth0790
import Cloud.Middle.NativeToFifth0791
import Cloud.Middle.NativeToFifth0792
import Cloud.Middle.NativeToFifth0793
import Cloud.Middle.NativeToFifth0794
import Cloud.Middle.NativeToFifth0795
import Cloud.Middle.NativeToFifth0796
import Cloud.Middle.NativeToFifth0797
import Cloud.Middle.NativeToFifth0798
import Cloud.Middle.NativeToFifth0799
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup24
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 768 ≤ n) (hi : n < 800)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0768.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0769.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0770.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0771.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0772.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0773.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0774.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0775.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0776.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0777.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0778.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0779.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0780.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0781.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0782.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0783.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0784.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0785.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0786.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0787.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0788.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0789.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0790.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0791.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0792.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0793.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0794.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0795.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0796.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0797.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0798.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0799.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup24
