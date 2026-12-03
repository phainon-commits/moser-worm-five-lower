import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0446B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(4079545190056917,4759469388399736),(2152720621883097,4305441243766194)],⟨#[.corner [2,63855268910470656,5,0,2,12,9,4,0,8202325127457280,6,4,0,2,3,12,9,0] [0],.corner [1,72057594037927936,8,0,2,12,1,9,6,4,7,1,1,0] [6,2,0,12,0,0,0],.corner [1,72057594037927936,7,0,2,12,1,9,6,4,0] [0]],[9,10,9,0,8,11,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 446) 446
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 446) checked
end FifthStrict.CloudAdaptive.TailP0446B000
