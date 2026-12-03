import Cloud.Middle.TailToMixed0800
import Cloud.Middle.TailToMixed0801
import Cloud.Middle.TailToMixed0802
import Cloud.Middle.TailToMixed0803
import Cloud.Middle.TailToMixed0804
import Cloud.Middle.TailToMixed0805
import Cloud.Middle.TailToMixed0806
import Cloud.Middle.TailToMixed0807
import Cloud.Middle.TailToMixed0808
import Cloud.Middle.TailToMixed0809
import Cloud.Middle.TailToMixed0810
import Cloud.Middle.TailToMixed0811
import Cloud.Middle.TailToMixed0812
import Cloud.Middle.TailToMixed0813
import Cloud.Middle.TailToMixed0814
import Cloud.Middle.TailToMixed0815
import Cloud.Middle.TailToMixed0816
import Cloud.Middle.TailToMixed0817
import Cloud.Middle.TailToMixed0818
import Cloud.Middle.TailToMixed0819
import Cloud.Middle.TailToMixed0820
import Cloud.Middle.TailToMixed0821
import Cloud.Middle.TailToMixed0822
import Cloud.Middle.TailToMixed0823
import Cloud.Middle.TailToMixed0824
import Cloud.Middle.TailToMixed0825
import Cloud.Middle.TailToMixed0826
import Cloud.Middle.TailToMixed0827
import Cloud.Middle.TailToMixed0828
import Cloud.Middle.TailToMixed0829
import Cloud.Middle.TailToMixed0830
import Cloud.Middle.TailToMixed0831
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup25
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 800 ≤ n) (hi : n < 832)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0800.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0801.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0802.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0803.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0804.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0805.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0806.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0807.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0808.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0809.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0810.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0811.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0812.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0813.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0814.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0815.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0816.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0817.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0818.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0819.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0820.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0821.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0822.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0823.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0824.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0825.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0826.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0827.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0828.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0829.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0830.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0831.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup25
