import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0021B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)],⟨#[.corner [2,60202342547014400,4,0,2,1,7,0,11855251490913536,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,0,2,1,6,7,0] [0],.land 21 195 0 0],[9,9,10,1,9,6,4,9,9,11,1,9,6,4,3]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 21) 21
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 21) checked
end FifthStrict.CloudAdaptive.FirstP0021B000
