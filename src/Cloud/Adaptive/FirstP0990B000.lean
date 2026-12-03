import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0990B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,9432317002704587),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)],⟨#[.corner [1,72057594037927936,9,0,6,2,7,12,1,9,4,5,2,3,7,1,1,12,1,0,2,0,2,1,1,5,1,0,0] [0],.corner [4,25704528448438784,7,2,3,1,9,4,10,0,2,0,4,1,1,3,1,0,0,2963045649102080,7,1,9,4,10,0,2,12,2,1,4,1,1,4,1,0,0,29484236748312064,6,6,1,8,4,5,0,2,1,4,1,1,8,1,0,0,13905783192075008,6,7,1,8,4,5,0,2,0,4,1,1,1,1,0,0] [0]],[9,10,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 990) 990
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 990) checked
end FifthStrict.CloudAdaptive.FirstP0990B000
