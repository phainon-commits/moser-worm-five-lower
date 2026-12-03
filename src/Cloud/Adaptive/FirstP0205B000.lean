import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0205B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(0,28296951008113761),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,0)],⟨#[.corner [1,72057594037927936,5,11,5,12,1,7,0] [0],.corner [1,72057594037927936,5,5,12,1,7,11,0] [0]],[9,10,7]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 205) 205
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 205) checked
end FifthStrict.CloudAdaptive.FirstP0205B000
