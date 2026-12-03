import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0818B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(0,2152720621883097)],⟨#[.corner [1,72057594037927936,9,0,6,2,7,10,1,11,4,12,2,0,4,1,1,6,1,0,2,2,5,1,1,4,1,0,0] [0],.corner [2,69038621799715072,5,0,2,10,11,4,0,3018972238212864,6,0,2,10,1,11,12,0] [0],.land 818 489 0 0],[9,10,7,10,11,10,7,0,10,7,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 818) 818
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 818) checked
end FifthStrict.CloudAdaptive.TailP0818B000
