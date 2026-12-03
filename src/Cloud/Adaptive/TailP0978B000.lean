import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0978B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(0,10878787173485113),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(0,1076360310941548)],⟨#[.corner [1,72057594037927936,5,0,2,12,1,10,0] [0],.corner [1,72057594037927936,8,0,6,2,12,9,1,8,10,2,0,4,1,1,6,1,0,0] [0]],[9,10,3]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 978) 978
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 978) checked
end FifthStrict.CloudAdaptive.TailP0978B000
