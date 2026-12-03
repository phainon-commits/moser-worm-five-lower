import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP1022B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)],⟨#[.corner [1,72057594037927936,5,0,6,9,8,10,0] [0],.corner [1,72057594037927936,5,0,12,9,8,10,0] [0]],[9,10,6]⟩⟩,
⟨[(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)],⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,0,3,1,1,12,1,0,0] [0],.corner [1,72057594037927936,5,0,12,9,4,10,0] [0],.corner [1,72057594037927936,5,0,12,9,8,10,0] [0]],[9,10,2,11,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 1022) 1022
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 1022) checked
end FifthStrict.CloudAdaptive.TailP1022B000
