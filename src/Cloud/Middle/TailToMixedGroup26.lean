import Cloud.Middle.TailToMixed0832
import Cloud.Middle.TailToMixed0833
import Cloud.Middle.TailToMixed0834
import Cloud.Middle.TailToMixed0835
import Cloud.Middle.TailToMixed0836
import Cloud.Middle.TailToMixed0837
import Cloud.Middle.TailToMixed0838
import Cloud.Middle.TailToMixed0839
import Cloud.Middle.TailToMixed0840
import Cloud.Middle.TailToMixed0841
import Cloud.Middle.TailToMixed0842
import Cloud.Middle.TailToMixed0843
import Cloud.Middle.TailToMixed0844
import Cloud.Middle.TailToMixed0845
import Cloud.Middle.TailToMixed0846
import Cloud.Middle.TailToMixed0847
import Cloud.Middle.TailToMixed0848
import Cloud.Middle.TailToMixed0849
import Cloud.Middle.TailToMixed0850
import Cloud.Middle.TailToMixed0851
import Cloud.Middle.TailToMixed0852
import Cloud.Middle.TailToMixed0853
import Cloud.Middle.TailToMixed0854
import Cloud.Middle.TailToMixed0855
import Cloud.Middle.TailToMixed0856
import Cloud.Middle.TailToMixed0857
import Cloud.Middle.TailToMixed0858
import Cloud.Middle.TailToMixed0859
import Cloud.Middle.TailToMixed0860
import Cloud.Middle.TailToMixed0861
import Cloud.Middle.TailToMixed0862
import Cloud.Middle.TailToMixed0863
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup26
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 832 ≤ n) (hi : n < 864)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0832.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0833.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0834.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0835.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0836.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0837.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0838.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0839.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0840.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0841.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0842.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0843.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0844.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0845.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0846.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0847.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0848.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0849.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0850.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0851.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0852.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0853.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0854.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0855.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0856.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0857.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0858.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0859.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0860.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0861.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0862.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0863.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup26
