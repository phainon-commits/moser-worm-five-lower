import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0460B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(0,10878787173485113),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-1076360310941549,0)],⟨#[.corner [1,72057594037927936,6,11,8,12,1,4,10,1,3,0] [0],.corner [1,72057594037927936,5,0,12,1,4,10,0] [9,0,0]],[9,10,7]⟩⟩,
⟨[(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,0)],⟨#[.corner [1,72057594037927936,5,11,8,12,1,6,0] [0],.corner [1,72057594037927936,6,10,11,0,12,9,1,2,2,5,1,1,12,1,0,0] [0],.corner [1,72057594037927936,5,0,8,12,1,7,0] [0],.corner [1,72057594037927936,5,8,12,1,6,11,0] [0],.land 460 75 0 0],[9,10,11,12,13,8,8,2,7]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 460) 460
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 460) checked
end FifthStrict.CloudAdaptive.TailP0460B000
