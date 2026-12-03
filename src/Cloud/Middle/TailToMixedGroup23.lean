import Cloud.Middle.TailToMixed0736
import Cloud.Middle.TailToMixed0737
import Cloud.Middle.TailToMixed0738
import Cloud.Middle.TailToMixed0739
import Cloud.Middle.TailToMixed0740
import Cloud.Middle.TailToMixed0741
import Cloud.Middle.TailToMixed0742
import Cloud.Middle.TailToMixed0743
import Cloud.Middle.TailToMixed0744
import Cloud.Middle.TailToMixed0745
import Cloud.Middle.TailToMixed0746
import Cloud.Middle.TailToMixed0747
import Cloud.Middle.TailToMixed0748
import Cloud.Middle.TailToMixed0749
import Cloud.Middle.TailToMixed0750
import Cloud.Middle.TailToMixed0751
import Cloud.Middle.TailToMixed0752
import Cloud.Middle.TailToMixed0753
import Cloud.Middle.TailToMixed0754
import Cloud.Middle.TailToMixed0755
import Cloud.Middle.TailToMixed0756
import Cloud.Middle.TailToMixed0757
import Cloud.Middle.TailToMixed0758
import Cloud.Middle.TailToMixed0759
import Cloud.Middle.TailToMixed0760
import Cloud.Middle.TailToMixed0761
import Cloud.Middle.TailToMixed0762
import Cloud.Middle.TailToMixed0763
import Cloud.Middle.TailToMixed0764
import Cloud.Middle.TailToMixed0765
import Cloud.Middle.TailToMixed0766
import Cloud.Middle.TailToMixed0767
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup23
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 736 ≤ n) (hi : n < 768)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0736.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0737.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0738.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0739.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0740.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0741.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0742.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0743.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0744.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0745.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0746.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0747.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0748.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0749.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0750.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0751.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0752.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0753.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0754.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0755.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0756.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0757.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0758.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0759.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0760.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0761.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0762.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0763.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0764.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0765.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0766.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0767.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup23
