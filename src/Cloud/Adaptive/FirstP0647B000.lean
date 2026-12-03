import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0647B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)],⟨#[.corner [2,16926238265115392,4,0,2,1,5,0,55131355772812544,5,0,2,3,1,5,0] [0],.corner [1,72057594037927936,5,0,2,7,1,5,0] [0],.corner [1,72057594037927936,9,11,0,2,3,12,1,8,5,10,2,2,6,1,1,3,1,0,2,0,2,1,1,5,1,0,0] [6,12,0,9,0,2,0,5,8,1,0,0,0,0,0]],[9,10,4,9,6,11,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 647) 647
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 647) checked
end FifthStrict.CloudAdaptive.FirstP0647B000
