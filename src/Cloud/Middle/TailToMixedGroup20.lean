import Cloud.Middle.TailToMixed0640
import Cloud.Middle.TailToMixed0641
import Cloud.Middle.TailToMixed0642
import Cloud.Middle.TailToMixed0643
import Cloud.Middle.TailToMixed0644
import Cloud.Middle.TailToMixed0645
import Cloud.Middle.TailToMixed0646
import Cloud.Middle.TailToMixed0647
import Cloud.Middle.TailToMixed0648
import Cloud.Middle.TailToMixed0649
import Cloud.Middle.TailToMixed0650
import Cloud.Middle.TailToMixed0651
import Cloud.Middle.TailToMixed0652
import Cloud.Middle.TailToMixed0653
import Cloud.Middle.TailToMixed0654
import Cloud.Middle.TailToMixed0655
import Cloud.Middle.TailToMixed0656
import Cloud.Middle.TailToMixed0657
import Cloud.Middle.TailToMixed0658
import Cloud.Middle.TailToMixed0659
import Cloud.Middle.TailToMixed0660
import Cloud.Middle.TailToMixed0661
import Cloud.Middle.TailToMixed0662
import Cloud.Middle.TailToMixed0663
import Cloud.Middle.TailToMixed0664
import Cloud.Middle.TailToMixed0665
import Cloud.Middle.TailToMixed0666
import Cloud.Middle.TailToMixed0667
import Cloud.Middle.TailToMixed0668
import Cloud.Middle.TailToMixed0669
import Cloud.Middle.TailToMixed0670
import Cloud.Middle.TailToMixed0671
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup20
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 640 ≤ n) (hi : n < 672)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0640.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0641.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0642.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0643.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0644.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0645.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0646.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0647.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0648.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0649.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0650.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0651.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0652.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0653.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0654.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0655.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0656.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0657.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0658.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0659.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0660.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0661.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0662.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0663.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0664.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0665.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0666.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0667.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0668.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0669.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0670.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0671.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup20
