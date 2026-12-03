import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0751B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(325414936593308252,332489174345336692),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(0,10878787173485113),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)],⟨#[.corner [1,72057594037927936,7,0,12,1,3,4,10,11,2,0,4,1,1,12,1,0,0] [0],.corner [2,60202342547014400,4,0,7,1,4,0,11855251490913536,4,0,2,1,4,0] [0],.land 751 252 0 0],[9,10,11,10,4,6,10,4,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 751) 751
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 751) checked
end FifthStrict.CloudAdaptive.FirstP0751B000
