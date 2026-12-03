import Cloud.Middle.NativeToFifth0832
import Cloud.Middle.NativeToFifth0833
import Cloud.Middle.NativeToFifth0834
import Cloud.Middle.NativeToFifth0835
import Cloud.Middle.NativeToFifth0836
import Cloud.Middle.NativeToFifth0837
import Cloud.Middle.NativeToFifth0838
import Cloud.Middle.NativeToFifth0839
import Cloud.Middle.NativeToFifth0840
import Cloud.Middle.NativeToFifth0841
import Cloud.Middle.NativeToFifth0842
import Cloud.Middle.NativeToFifth0843
import Cloud.Middle.NativeToFifth0844
import Cloud.Middle.NativeToFifth0845
import Cloud.Middle.NativeToFifth0846
import Cloud.Middle.NativeToFifth0847
import Cloud.Middle.NativeToFifth0848
import Cloud.Middle.NativeToFifth0849
import Cloud.Middle.NativeToFifth0850
import Cloud.Middle.NativeToFifth0851
import Cloud.Middle.NativeToFifth0852
import Cloud.Middle.NativeToFifth0853
import Cloud.Middle.NativeToFifth0854
import Cloud.Middle.NativeToFifth0855
import Cloud.Middle.NativeToFifth0856
import Cloud.Middle.NativeToFifth0857
import Cloud.Middle.NativeToFifth0858
import Cloud.Middle.NativeToFifth0859
import Cloud.Middle.NativeToFifth0860
import Cloud.Middle.NativeToFifth0861
import Cloud.Middle.NativeToFifth0862
import Cloud.Middle.NativeToFifth0863
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup26
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 832 ≤ n) (hi : n < 864)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0832.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0833.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0834.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0835.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0836.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0837.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0838.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0839.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0840.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0841.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0842.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0843.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0844.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0845.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0846.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0847.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0848.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0849.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0850.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0851.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0852.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0853.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0854.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0855.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0856.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0857.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0858.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0859.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0860.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0861.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0862.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0863.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup26
