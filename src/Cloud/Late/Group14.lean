import Cloud.Late.Part0448
import Cloud.Late.Part0449
import Cloud.Late.Part0450
import Cloud.Late.Part0451
import Cloud.Late.Part0452
import Cloud.Late.Part0453
import Cloud.Late.Part0454
import Cloud.Late.Part0455
import Cloud.Late.Part0456
import Cloud.Late.Part0457
import Cloud.Late.Part0458
import Cloud.Late.Part0459
import Cloud.Late.Part0460
import Cloud.Late.Part0461
import Cloud.Late.Part0462
import Cloud.Late.Part0463
import Cloud.Late.Part0464
import Cloud.Late.Part0465
import Cloud.Late.Part0466
import Cloud.Late.Part0467
import Cloud.Late.Part0468
import Cloud.Late.Part0469
import Cloud.Late.Part0470
import Cloud.Late.Part0471
import Cloud.Late.Part0472
import Cloud.Late.Part0473
import Cloud.Late.Part0474
import Cloud.Late.Part0475
import Cloud.Late.Part0476
import Cloud.Late.Part0477
import Cloud.Late.Part0478
import Cloud.Late.Part0479
import Mathlib.Tactic.IntervalCases
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Gaps14 : Prop := Part0449.Holes ∧ True
theorem group14 (stop : Gaps14) (i : Nat) (hi : i < 32) : Good (decode (32*14+i)) := by
  interval_cases i
  · exact Part0448.route (trivial)
  · exact Part0449.route (stop.1)
  · exact Part0450.route (trivial)
  · exact Part0451.route (trivial)
  · exact Part0452.route (trivial)
  · exact Part0453.route (trivial)
  · exact Part0454.route (trivial)
  · exact Part0455.route (trivial)
  · exact Part0456.route (trivial)
  · exact Part0457.route (trivial)
  · exact Part0458.route (trivial)
  · exact Part0459.route (trivial)
  · exact Part0460.route (trivial)
  · exact Part0461.route (trivial)
  · exact Part0462.route (trivial)
  · exact Part0463.route (trivial)
  · exact Part0464.route (trivial)
  · exact Part0465.route (trivial)
  · exact Part0466.route (trivial)
  · exact Part0467.route (trivial)
  · exact Part0468.route (trivial)
  · exact Part0469.route (trivial)
  · exact Part0470.route (trivial)
  · exact Part0471.route (trivial)
  · exact Part0472.route (trivial)
  · exact Part0473.route (trivial)
  · exact Part0474.route (trivial)
  · exact Part0475.route (trivial)
  · exact Part0476.route (trivial)
  · exact Part0477.route (trivial)
  · exact Part0478.route (trivial)
  · exact Part0479.route (trivial)
end FifthStrict.CloudLate
