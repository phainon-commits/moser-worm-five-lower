import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0788B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-10878787173485114,0),(-1076360310941549,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)],⟨#[.corner [5,32963622840093952,7,3,1,8,4,5,0,2,2,1,5,1,1,8,1,0,0,18789172386933248,5,0,2,1,4,5,0,4341415548272640,6,4,5,0,2,3,1,2,2,5,1,1,2,1,0,0,13511422811249152,6,0,2,7,1,8,4,2,0,3,1,1,2,1,0,0,2451960451378944,5,2,1,8,4,5,0] [0],.corner [1,72057594037927936,7,2,3,1,8,4,5,0,0] [0]],[9,9,10,9,0,1,9,6,3]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 788) 788
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 788) checked
end FifthStrict.CloudAdaptive.TailP0788B000
