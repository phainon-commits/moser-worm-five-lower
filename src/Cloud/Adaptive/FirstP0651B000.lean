import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0651B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)],⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,7,12,1,10,0] [0]],[9,10,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 651) 651
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 651) checked
end FifthStrict.CloudAdaptive.FirstP0651B000
