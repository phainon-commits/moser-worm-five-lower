import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0087B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(0,10878787173485113),(-4305441243766195,0),(-10878787173485114,0),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)],⟨#[.corner [2,60202342547014400,4,0,2,1,7,0,11855251490913536,4,0,2,1,4,0] [0],.land 87 17 0 0,.corner [1,72057594037927936,6,0,2,1,10,11,7,2,1,5,1,1,1,1,0,0] [10,0,0]],[9,9,10,4,9,6,4,11,7]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 87) 87
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 87) checked
end FifthStrict.CloudAdaptive.TailP0087B000
