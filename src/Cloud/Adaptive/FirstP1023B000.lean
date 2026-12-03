import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP1023B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(424454265121706416,452751216129820178),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)],⟨#[.corner [1,72057594037927936,8,0,12,9,1,7,8,10,11,2,0,4,1,1,12,1,0,0] [6,5,0,0,0],.corner [1,72057594037927936,6,12,9,1,10,11,0,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,0,2,12,9,7,4,2,1,5,1,1,12,1,0,0] [6,5,0,0,0],.land 1023 152 2 0,.land 1023 152 1 0,.land 1023 152 0 0],[9,10,11,12,8,13,14,8,8,2,7]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 1023) 1023
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 1023) checked
end FifthStrict.CloudAdaptive.FirstP1023B000
