import Cloud.Middle.TailToMixed0032
import Cloud.Middle.TailToMixed0033
import Cloud.Middle.TailToMixed0034
import Cloud.Middle.TailToMixed0035
import Cloud.Middle.TailToMixed0036
import Cloud.Middle.TailToMixed0037
import Cloud.Middle.TailToMixed0038
import Cloud.Middle.TailToMixed0039
import Cloud.Middle.TailToMixed0040
import Cloud.Middle.TailToMixed0041
import Cloud.Middle.TailToMixed0042
import Cloud.Middle.TailToMixed0043
import Cloud.Middle.TailToMixed0044
import Cloud.Middle.TailToMixed0045
import Cloud.Middle.TailToMixed0046
import Cloud.Middle.TailToMixed0047
import Cloud.Middle.TailToMixed0048
import Cloud.Middle.TailToMixed0049
import Cloud.Middle.TailToMixed0050
import Cloud.Middle.TailToMixed0051
import Cloud.Middle.TailToMixed0052
import Cloud.Middle.TailToMixed0053
import Cloud.Middle.TailToMixed0054
import Cloud.Middle.TailToMixed0055
import Cloud.Middle.TailToMixed0056
import Cloud.Middle.TailToMixed0057
import Cloud.Middle.TailToMixed0058
import Cloud.Middle.TailToMixed0059
import Cloud.Middle.TailToMixed0060
import Cloud.Middle.TailToMixed0061
import Cloud.Middle.TailToMixed0062
import Cloud.Middle.TailToMixed0063
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedGroup01
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 32 ≤ n) (hi : n < 64)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.TailToMixed0032.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0033.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0034.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0035.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0036.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0037.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0038.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0039.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0040.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0041.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0042.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0043.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0044.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0045.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0046.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0047.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0048.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0049.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0050.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0051.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0052.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0053.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0054.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0055.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0056.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0057.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0058.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0059.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0060.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0061.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0062.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.TailToMixed0063.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.TailToMixedGroup01
