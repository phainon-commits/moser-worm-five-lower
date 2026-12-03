import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0137B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)],⟨#[.corner [1,72057594037927936,6,10,11,0,12,9,1,2,2,5,1,1,12,1,0,0] [0],.land 137 131 0 0,.corner [1,72057594037927936,5,11,5,12,1,10,0] [0]],[9,9,9,10,2,2,2,9,9,11,2,2,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 137) 137
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 137) checked
end FifthStrict.CloudAdaptive.TailP0137B000
