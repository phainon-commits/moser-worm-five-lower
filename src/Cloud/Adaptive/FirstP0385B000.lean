import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0385B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(191004419304767886,198078657056796327),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)],⟨#[.corner [1,72057594037927936,9,11,0,7,2,12,9,1,6,10,2,1,6,1,1,7,1,2,1,5,1,1,2,1,0,0,0] [6,2,0,0,0],.corner [1,72057594037927936,6,10,11,0,12,9,1,0] [0],.corner [1,72057594037927936,8,11,0,8,12,9,1,6,10,2,1,5,1,1,8,1,0,0] [0]],[9,10,11,2,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 385) 385
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 385) checked
end FifthStrict.CloudAdaptive.FirstP0385B000
