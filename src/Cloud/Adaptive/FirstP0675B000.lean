import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0675B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,4305441243766194)],⟨#[.corner [1,72057594037927936,5,0,2,7,1,10,0] [0],.corner [1,72057594037927936,4,0,7,1,10,0] [0],.corner [1,72057594037927936,6,0,2,7,1,10,11,1,3,0] [0],.corner [1,72057594037927936,7,0,2,7,1,5,10,11,2,1,4,1,1,7,1,0,0] [0]],[9,10,11,12,2,12,6,6,0]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 675) 675
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 675) checked
end FifthStrict.CloudAdaptive.FirstP0675B000
