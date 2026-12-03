import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0399B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)],⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.land 399 603 0 0,.corner [1,72057594037927936,6,7,2,1,5,6,10,2,0,2,1,1,2,1,0,0] [0]],[9,9,9,10,2,2,2,9,9,9,11,2,2,2,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 399) 399
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 399) checked
end FifthStrict.CloudAdaptive.TailP0399B000
