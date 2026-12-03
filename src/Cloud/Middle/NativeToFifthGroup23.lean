import Cloud.Middle.NativeToFifth0736
import Cloud.Middle.NativeToFifth0737
import Cloud.Middle.NativeToFifth0738
import Cloud.Middle.NativeToFifth0739
import Cloud.Middle.NativeToFifth0740
import Cloud.Middle.NativeToFifth0741
import Cloud.Middle.NativeToFifth0742
import Cloud.Middle.NativeToFifth0743
import Cloud.Middle.NativeToFifth0744
import Cloud.Middle.NativeToFifth0745
import Cloud.Middle.NativeToFifth0746
import Cloud.Middle.NativeToFifth0747
import Cloud.Middle.NativeToFifth0748
import Cloud.Middle.NativeToFifth0749
import Cloud.Middle.NativeToFifth0750
import Cloud.Middle.NativeToFifth0751
import Cloud.Middle.NativeToFifth0752
import Cloud.Middle.NativeToFifth0753
import Cloud.Middle.NativeToFifth0754
import Cloud.Middle.NativeToFifth0755
import Cloud.Middle.NativeToFifth0756
import Cloud.Middle.NativeToFifth0757
import Cloud.Middle.NativeToFifth0758
import Cloud.Middle.NativeToFifth0759
import Cloud.Middle.NativeToFifth0760
import Cloud.Middle.NativeToFifth0761
import Cloud.Middle.NativeToFifth0762
import Cloud.Middle.NativeToFifth0763
import Cloud.Middle.NativeToFifth0764
import Cloud.Middle.NativeToFifth0765
import Cloud.Middle.NativeToFifth0766
import Cloud.Middle.NativeToFifth0767
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup23
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 736 ≤ n) (hi : n < 768)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0736.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0737.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0738.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0739.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0740.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0741.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0742.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0743.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0744.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0745.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0746.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0747.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0748.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0749.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0750.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0751.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0752.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0753.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0754.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0755.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0756.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0757.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0758.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0759.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0760.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0761.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0762.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0763.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0764.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0765.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0766.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0767.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup23
