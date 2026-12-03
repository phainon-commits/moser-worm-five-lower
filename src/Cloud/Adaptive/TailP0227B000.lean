import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0227B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(0,10878787173485113),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(0,1076360310941548)],⟨#[.corner [1,72057594037927936,7,0,2,5,1,6,7,10,2,1,4,1,1,5,1,0,0] [6,0,0],.corner [1,72057594037927936,6,0,2,5,1,7,10,0] [5,6,8,0,0,0,0],.corner [1,72057594037927936,4,0,2,1,10,0] [0]],[9,10,11,0,11,0,3]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 227) 227
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 227) checked
end FifthStrict.CloudAdaptive.TailP0227B000
