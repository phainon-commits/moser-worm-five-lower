import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0763B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,8610882487532388),(10878787173485113,21757574346970226),(-17221764975064777,0),(21757574346970226,32636361520455339),(0,8610882487532388)],⟨#[.corner [1,72057594037927936,6,0,6,7,12,9,4,1,5,0] [0],.corner [1,72057594037927936,6,0,2,7,12,9,4,2,2,5,1,1,12,1,0,0] [0]],[9,10,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 763) 763
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 763) checked
end FifthStrict.CloudAdaptive.FirstP0763B000
