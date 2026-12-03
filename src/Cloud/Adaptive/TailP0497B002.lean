import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0497B002
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,226375608064910089),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389)],⟨#[.corner [1,72057594037927936,8,0,11,7,2,8,9,3,4,2,1,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,0,11,2,8,9,3,5,6,2,0,4,1,1,11,1,0,0] [0]],[9,10,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 497) 497
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 497) checked
end FifthStrict.CloudAdaptive.TailP0497B002
