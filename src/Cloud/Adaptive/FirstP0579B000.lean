import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0579B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(0,679924198342819),(-4843621399236970,-4305441243766195),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-2039772595028460,-1699810495857050),(0,538180155470774)],⟨#[.corner [1,72057594037927936,8,0,6,2,1,11,8,5,12,1,7,0] [0],.corner [2,23103626301483520,6,2,1,11,4,12,0,0,48953967736444416,5,0,2,1,4,12,0] [0],.land 579 190 0 0],[9,10,11,10,8,0,10,8,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 579) 579
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 579) checked
end FifthStrict.CloudAdaptive.FirstP0579B000
