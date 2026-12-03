import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0366B061
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,9432317002704587),(148558992792597245,155633230544625685),(17685594380071100,21222713256085320),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485)],⟨#[.corner [1,72057594037927936,5,0,2,3,4,12,0] [0],.corner [1,72057594037927936,7,0,2,1,3,6,7,12,2,0,4,1,1,2,1,0,0] [0]],[9,10,0]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 366) 366
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 366) checked
end FifthStrict.CloudAdaptive.TailP0366B061
