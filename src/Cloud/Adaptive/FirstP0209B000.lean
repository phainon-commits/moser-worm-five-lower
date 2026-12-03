import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0209B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,10,0,8,2,5,12,9,1,3,4,10,2,0,4,1,1,8,1,0,2,0,3,1,1,9,1,0,0] [2,12,0,6,0,9,10,0,0,0,0],.corner [1,72057594037927936,9,0,5,12,9,1,3,7,4,10,2,1,5,1,1,12,1,0,2,1,5,1,1,4,1,0,0] [12,0,0]],[9,10,0]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 209) 209
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 209) checked
end FifthStrict.CloudAdaptive.FirstP0209B000
