import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0731B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(-17221764975064777,0),(0,21757574346970226),(0,8610882487532388)],⟨#[.corner [1,72057594037927936,8,0,7,12,9,1,3,10,11,2,0,4,1,1,7,1,0,0] [6,0,2,10,0,0,0],.corner [1,72057594037927936,5,0,12,9,3,10,0] [0]],[9,10,3]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 731) 731
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 731) checked
end FifthStrict.CloudAdaptive.FirstP0731B000
