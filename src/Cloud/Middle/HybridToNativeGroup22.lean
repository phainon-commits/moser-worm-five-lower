import Cloud.Middle.HybridToNative0704
import Cloud.Middle.HybridToNative0705
import Cloud.Middle.HybridToNative0706
import Cloud.Middle.HybridToNative0707
import Cloud.Middle.HybridToNative0708
import Cloud.Middle.HybridToNative0709
import Cloud.Middle.HybridToNative0710
import Cloud.Middle.HybridToNative0711
import Cloud.Middle.HybridToNative0712
import Cloud.Middle.HybridToNative0713
import Cloud.Middle.HybridToNative0714
import Cloud.Middle.HybridToNative0715
import Cloud.Middle.HybridToNative0716
import Cloud.Middle.HybridToNative0717
import Cloud.Middle.HybridToNative0718
import Cloud.Middle.HybridToNative0719
import Cloud.Middle.HybridToNative0720
import Cloud.Middle.HybridToNative0721
import Cloud.Middle.HybridToNative0722
import Cloud.Middle.HybridToNative0723
import Cloud.Middle.HybridToNative0724
import Cloud.Middle.HybridToNative0725
import Cloud.Middle.HybridToNative0726
import Cloud.Middle.HybridToNative0727
import Cloud.Middle.HybridToNative0728
import Cloud.Middle.HybridToNative0729
import Cloud.Middle.HybridToNative0730
import Cloud.Middle.HybridToNative0731
import Cloud.Middle.HybridToNative0732
import Cloud.Middle.HybridToNative0733
import Cloud.Middle.HybridToNative0734
import Cloud.Middle.HybridToNative0735
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNativeGroup22
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 704 ≤ n) (hi : n < 736)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : reachableHybrid id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.HybridToNative0704.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0705.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0706.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0707.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0708.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0709.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0710.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0711.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0712.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0713.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0714.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0715.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0716.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0717.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0718.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0719.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0720.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0721.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0722.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0723.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0724.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0725.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0726.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0727.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0728.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0729.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0730.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0731.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0732.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0733.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0734.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.HybridToNative0735.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.HybridToNativeGroup22
