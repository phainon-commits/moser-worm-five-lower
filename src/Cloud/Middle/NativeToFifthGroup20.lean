import Cloud.Middle.NativeToFifth0640
import Cloud.Middle.NativeToFifth0641
import Cloud.Middle.NativeToFifth0642
import Cloud.Middle.NativeToFifth0643
import Cloud.Middle.NativeToFifth0644
import Cloud.Middle.NativeToFifth0645
import Cloud.Middle.NativeToFifth0646
import Cloud.Middle.NativeToFifth0647
import Cloud.Middle.NativeToFifth0648
import Cloud.Middle.NativeToFifth0649
import Cloud.Middle.NativeToFifth0650
import Cloud.Middle.NativeToFifth0651
import Cloud.Middle.NativeToFifth0652
import Cloud.Middle.NativeToFifth0653
import Cloud.Middle.NativeToFifth0654
import Cloud.Middle.NativeToFifth0655
import Cloud.Middle.NativeToFifth0656
import Cloud.Middle.NativeToFifth0657
import Cloud.Middle.NativeToFifth0658
import Cloud.Middle.NativeToFifth0659
import Cloud.Middle.NativeToFifth0660
import Cloud.Middle.NativeToFifth0661
import Cloud.Middle.NativeToFifth0662
import Cloud.Middle.NativeToFifth0663
import Cloud.Middle.NativeToFifth0664
import Cloud.Middle.NativeToFifth0665
import Cloud.Middle.NativeToFifth0666
import Cloud.Middle.NativeToFifth0667
import Cloud.Middle.NativeToFifth0668
import Cloud.Middle.NativeToFifth0669
import Cloud.Middle.NativeToFifth0670
import Cloud.Middle.NativeToFifth0671
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup20
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 640 ≤ n) (hi : n < 672)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0640.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0641.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0642.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0643.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0644.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0645.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0646.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0647.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0648.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0649.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0650.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0651.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0652.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0653.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0654.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0655.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0656.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0657.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0658.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0659.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0660.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0661.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0662.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0663.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0664.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0665.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0666.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0667.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0668.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0669.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0670.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0671.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup20
