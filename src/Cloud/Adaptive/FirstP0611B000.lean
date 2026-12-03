import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0611B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)],⟨#[.corner [1,72057594037927936,8,0,6,2,7,1,11,4,12,1,3,0] [0],.corner [2,60317593523046144,7,2,1,11,3,4,12,0,0,11740000514881792,6,0,2,7,1,11,4,0] [2,0,0],.corner [2,53043188702045440,7,2,1,11,3,4,12,0,0,19014405335882496,6,2,1,11,4,12,0,0] [0]],[9,10,11,8,11,8,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 611) 611
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 611) checked
end FifthStrict.CloudAdaptive.FirstP0611B000
