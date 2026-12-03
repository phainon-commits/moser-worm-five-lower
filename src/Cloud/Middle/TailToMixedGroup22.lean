import Cloud.Middle.TailToMixed0704
import Cloud.Middle.TailToMixed0705
import Cloud.Middle.TailToMixed0706
import Cloud.Middle.TailToMixed0707
import Cloud.Middle.TailToMixed0708
import Cloud.Middle.TailToMixed0709
import Cloud.Middle.TailToMixed0710
import Cloud.Middle.TailToMixed0711
import Cloud.Middle.TailToMixed0712
import Cloud.Middle.TailToMixed0713
import Cloud.Middle.TailToMixed0714
import Cloud.Middle.TailToMixed0715
import Cloud.Middle.TailToMixed0716
import Cloud.Middle.TailToMixed0717
import Cloud.Middle.TailToMixed0718
import Cloud.Middle.TailToMixed0719
import Cloud.Middle.TailToMixed0720
import Cloud.Middle.TailToMixed0721
import Cloud.Middle.TailToMixed0722
import Cloud.Middle.TailToMixed0723
import Cloud.Middle.TailToMixed0724
import Cloud.Middle.TailToMixed0725
import Cloud.Middle.TailToMixed0726
import Cloud.Middle.TailToMixed0727
import Cloud.Middle.TailToMixed0728
import Cloud.Middle.TailToMixed0729
import Cloud.Middle.TailToMixed0730
import Cloud.Middle.TailToMixed0731
import Cloud.Middle.TailToMixed0732
import Cloud.Middle.TailToMixed0733
import Cloud.Middle.TailToMixed0734
import Cloud.Middle.TailToMixed0735
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup22
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 704 ≤ n) (hi : n < 736)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0704.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0705.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0706.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0707.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0708.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0709.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0710.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0711.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0712.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0713.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0714.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0715.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0716.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0717.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0718.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0719.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0720.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0721.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0722.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0723.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0724.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0725.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0726.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0727.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0728.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0729.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0730.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0731.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0732.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0733.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0734.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0735.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup22
