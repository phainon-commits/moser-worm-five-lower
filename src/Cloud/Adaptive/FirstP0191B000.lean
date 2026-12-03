import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0191B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(28296951008113761,56593902016227522),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)],⟨#[.corner [1,72057594037927936,5,0,5,9,7,10,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0]],[9,10,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 191) 191
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 191) checked
end FifthStrict.CloudAdaptive.FirstP0191B000
