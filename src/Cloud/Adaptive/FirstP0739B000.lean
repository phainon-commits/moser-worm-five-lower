import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0739B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,1076360310941548)],⟨#[.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,6,11,6,2,1,5,10,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,11,0,2,7,1,5,10,2,0,4,1,1,0,1,0,0] [0]],[9,10,4,9,8,11,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 739) 739
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 739) checked
end FifthStrict.CloudAdaptive.FirstP0739B000
