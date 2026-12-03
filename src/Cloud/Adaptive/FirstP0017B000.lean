import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0017B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,5,0,8,5,1,7,0] [0],.land 17 132 1 0,.land 17 132 0 0,.corner [1,72057594037927936,6,0,2,5,1,7,4,2,0,3,1,1,2,1,0,0] [0]],[9,10,11,12,6,6,1,13,5]⟩⟩,
⟨[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,5,0,8,5,1,7,0] [0],.corner [1,72057594037927936,8,0,9,5,10,1,11,7,4,2,2,6,1,1,10,1,0,0] [12,0,0]],[9,10,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 17) 17
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 17) checked
end FifthStrict.CloudAdaptive.FirstP0017B000
