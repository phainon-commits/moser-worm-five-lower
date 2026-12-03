import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0751B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)],⟨#[.corner [1,72057594037927936,5,0,7,1,4,10,0] [0],.corner [2,60202342547014400,4,0,7,1,4,0,11855251490913536,4,0,2,1,4,0] [0],.land 751 252 0 0],[9,10,10,10,11,1,1,6,7]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 751) 751
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 751) checked
end FifthStrict.CloudAdaptive.TailP0751B000
