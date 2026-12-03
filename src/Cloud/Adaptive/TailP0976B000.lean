import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0976B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)],⟨#[.corner [1,72057594037927936,6,9,1,10,11,0,12,2,2,5,1,1,11,1,0,0] [0],.land 976 9 1 0,.corner [1,72057594037927936,5,0,12,9,1,10,0] [0],.corner [1,72057594037927936,6,0,6,12,9,1,10,1,3,0] [6,0,5,0,8,0,0],.corner [1,72057594037927936,5,0,12,9,1,4,0] [0],.land 976 9 0 0],[9,10,11,8,12,8,2,9,13,14,8,11,8,2,7]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 976) 976
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 976) checked
end FifthStrict.CloudAdaptive.TailP0976B000
