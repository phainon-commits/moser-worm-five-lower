import Cloud.Middle.NativeToFifth0032
import Cloud.Middle.NativeToFifth0033
import Cloud.Middle.NativeToFifth0034
import Cloud.Middle.NativeToFifth0035
import Cloud.Middle.NativeToFifth0036
import Cloud.Middle.NativeToFifth0037
import Cloud.Middle.NativeToFifth0038
import Cloud.Middle.NativeToFifth0039
import Cloud.Middle.NativeToFifth0040
import Cloud.Middle.NativeToFifth0041
import Cloud.Middle.NativeToFifth0042
import Cloud.Middle.NativeToFifth0043
import Cloud.Middle.NativeToFifth0044
import Cloud.Middle.NativeToFifth0045
import Cloud.Middle.NativeToFifth0046
import Cloud.Middle.NativeToFifth0047
import Cloud.Middle.NativeToFifth0048
import Cloud.Middle.NativeToFifth0049
import Cloud.Middle.NativeToFifth0050
import Cloud.Middle.NativeToFifth0051
import Cloud.Middle.NativeToFifth0052
import Cloud.Middle.NativeToFifth0053
import Cloud.Middle.NativeToFifth0054
import Cloud.Middle.NativeToFifth0055
import Cloud.Middle.NativeToFifth0056
import Cloud.Middle.NativeToFifth0057
import Cloud.Middle.NativeToFifth0058
import Cloud.Middle.NativeToFifth0059
import Cloud.Middle.NativeToFifth0060
import Cloud.Middle.NativeToFifth0061
import Cloud.Middle.NativeToFifth0062
import Cloud.Middle.NativeToFifth0063
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthGroup01
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forward (n : Nat) (lo : 32 ≤ n) (hi : n < 64)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  interval_cases n
  · exact FifthStrict.CloudMiddle.NativeToFifth0032.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0033.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0034.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0035.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0036.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0037.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0038.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0039.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0040.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0041.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0042.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0043.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0044.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0045.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0046.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0047.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0048.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0049.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0050.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0051.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0052.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0053.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0054.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0055.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0056.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0057.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0058.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0059.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0060.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0061.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0062.coverage id b eq lookup p w inside
  · exact FifthStrict.CloudMiddle.NativeToFifth0063.coverage id b eq lookup p w inside
end FifthStrict.CloudMiddle.NativeToFifthGroup01
