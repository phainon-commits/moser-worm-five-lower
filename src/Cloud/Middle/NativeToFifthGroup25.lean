import Cloud.Middle.NativeToFifth0800
import Cloud.Middle.NativeToFifth0801
import Cloud.Middle.NativeToFifth0802
import Cloud.Middle.NativeToFifth0803
import Cloud.Middle.NativeToFifth0804
import Cloud.Middle.NativeToFifth0805
import Cloud.Middle.NativeToFifth0806
import Cloud.Middle.NativeToFifth0807
import Cloud.Middle.NativeToFifth0808
import Cloud.Middle.NativeToFifth0809
import Cloud.Middle.NativeToFifth0810
import Cloud.Middle.NativeToFifth0811
import Cloud.Middle.NativeToFifth0812
import Cloud.Middle.NativeToFifth0813
import Cloud.Middle.NativeToFifth0814
import Cloud.Middle.NativeToFifth0815
import Cloud.Middle.NativeToFifth0816
import Cloud.Middle.NativeToFifth0817
import Cloud.Middle.NativeToFifth0818
import Cloud.Middle.NativeToFifth0819
import Cloud.Middle.NativeToFifth0820
import Cloud.Middle.NativeToFifth0821
import Cloud.Middle.NativeToFifth0822
import Cloud.Middle.NativeToFifth0823
import Cloud.Middle.NativeToFifth0824
import Cloud.Middle.NativeToFifth0825
import Cloud.Middle.NativeToFifth0826
import Cloud.Middle.NativeToFifth0827
import Cloud.Middle.NativeToFifth0828
import Cloud.Middle.NativeToFifth0829
import Cloud.Middle.NativeToFifth0830
import Cloud.Middle.NativeToFifth0831
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup25
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 800 ≤ n) (hi : n < 832)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0800.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0801.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0802.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0803.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0804.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0805.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0806.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0807.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0808.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0809.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0810.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0811.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0812.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0813.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0814.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0815.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0816.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0817.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0818.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0819.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0820.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0821.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0822.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0823.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0824.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0825.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0826.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0827.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0828.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0829.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0830.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0831.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup25
