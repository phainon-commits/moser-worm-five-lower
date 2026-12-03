import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0336B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)],⟨#[.land 336 247 0 0,.corner [2,44967028699692800,5,0,2,1,3,4,0,27090565338235136,4,0,2,1,4,0] [0],.corner [1,72057594037927936,8,0,9,8,2,10,1,11,4,2,3,7,1,1,10,1,0,0] [6,0,0]],[9,10,3,10,3,10,4,11,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 336) 336
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 336) checked
end FifthStrict.CloudAdaptive.TailP0336B000
