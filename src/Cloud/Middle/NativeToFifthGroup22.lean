import Cloud.Middle.NativeToFifth0704
import Cloud.Middle.NativeToFifth0705
import Cloud.Middle.NativeToFifth0706
import Cloud.Middle.NativeToFifth0707
import Cloud.Middle.NativeToFifth0708
import Cloud.Middle.NativeToFifth0709
import Cloud.Middle.NativeToFifth0710
import Cloud.Middle.NativeToFifth0711
import Cloud.Middle.NativeToFifth0712
import Cloud.Middle.NativeToFifth0713
import Cloud.Middle.NativeToFifth0714
import Cloud.Middle.NativeToFifth0715
import Cloud.Middle.NativeToFifth0716
import Cloud.Middle.NativeToFifth0717
import Cloud.Middle.NativeToFifth0718
import Cloud.Middle.NativeToFifth0719
import Cloud.Middle.NativeToFifth0720
import Cloud.Middle.NativeToFifth0721
import Cloud.Middle.NativeToFifth0722
import Cloud.Middle.NativeToFifth0723
import Cloud.Middle.NativeToFifth0724
import Cloud.Middle.NativeToFifth0725
import Cloud.Middle.NativeToFifth0726
import Cloud.Middle.NativeToFifth0727
import Cloud.Middle.NativeToFifth0728
import Cloud.Middle.NativeToFifth0729
import Cloud.Middle.NativeToFifth0730
import Cloud.Middle.NativeToFifth0731
import Cloud.Middle.NativeToFifth0732
import Cloud.Middle.NativeToFifth0733
import Cloud.Middle.NativeToFifth0734
import Cloud.Middle.NativeToFifth0735
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup22
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 704 ≤ n) (hi : n < 736)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0704.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0705.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0706.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0707.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0708.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0709.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0710.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0711.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0712.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0713.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0714.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0715.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0716.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0717.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0718.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0719.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0720.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0721.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0722.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0723.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0724.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0725.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0726.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0727.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0728.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0729.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0730.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0731.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0732.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0733.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0734.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0735.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup22
