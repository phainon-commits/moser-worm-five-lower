import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0019B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,2719696793371278),(0,4305441243766194)],⟨#[.corner [1,72057594037927936,4,0,5,1,7,0] [0],.land 19 102 6 0,.land 19 102 5 0,.land 19 102 4 0,.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 19 102 3 0,.land 19 102 2 0,.land 19 102 1 0,.land 19 102 0 0],[9,10,11,6,12,13,6,6,1,9,14,15,6,16,17,6,6,1,3]⟩⟩,
⟨[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,4305441243766194)],⟨#[.corner [1,72057594037927936,9,0,8,2,5,1,3,7,4,12,2,0,4,1,1,8,1,0,2,1,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,9,0,8,2,1,11,3,7,4,12,2,2,5,1,1,1,1,0,2,0,4,1,1,7,1,0,0] [10,4,0,0,0]],[9,10,3]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 19) 19
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 19) checked
end FifthStrict.CloudAdaptive.FirstP0019B000
