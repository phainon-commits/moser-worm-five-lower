import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0767B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)],⟨#[.corner [1,72057594037927936,8,0,2,12,9,1,3,10,11,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.land 767 372 3 0,.land 767 372 2 0,.land 767 372 1 0,.land 767 372 0 0],[9,10,11,12,8,13,14,8,8,2,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 767) 767
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 767) checked
end FifthStrict.CloudAdaptive.FirstP0767B000
