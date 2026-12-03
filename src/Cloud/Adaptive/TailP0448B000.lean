import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0448B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)],⟨#[.corner [1,72057594037927936,6,10,11,0,12,9,1,2,0,3,1,1,11,1,0,0] [0],.corner [1,72057594037927936,5,0,8,12,1,6,0] [0],.land 448 70 0 0],[9,9,10,11,8,2,2,10,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 448) 448
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 448) checked
end FifthStrict.CloudAdaptive.TailP0448B000
