import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0788B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(0,28296951008113761),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,0),(0,4305441243766194),(0,10878787173485113),(-8610882487532389,0)],⟨#[.corner [5,32963622840093952,7,3,1,8,4,5,0,2,2,1,5,1,1,8,1,0,0,18789172386933248,5,0,2,1,4,5,0,4341415548272640,6,4,5,0,2,3,1,2,2,5,1,1,2,1,0,0,13511422811249152,6,0,2,7,1,8,4,2,0,3,1,1,2,1,0,0,2451960451378944,5,2,1,8,4,5,0] [0],.land 788 66 0 0,.corner [1,72057594037927936,10,0,9,2,7,10,1,11,8,4,5,2,3,8,1,1,10,1,2,0,4,1,1,10,1,0,0,2,2,5,1,1,9,1,0,0] [0]],[9,9,10,4,9,6,4,9,9,11,4,9,6,4,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 788) 788
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 788) checked
end FifthStrict.CloudAdaptive.FirstP0788B000
