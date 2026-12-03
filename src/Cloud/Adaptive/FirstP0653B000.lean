import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0653B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)],⟨#[.corner [1,72057594037927936,4,2,1,5,0,0] [0],.corner [2,41717330044185344,5,0,2,1,3,4,0,30340263993742592,4,0,2,1,4,0] [0],.corner [2,39016540314519296,5,0,2,1,3,4,0,33041053723408640,4,0,2,1,4,0] [0]],[9,10,4,11,10,3,10,4,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 653) 653
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 653) checked
end FifthStrict.CloudAdaptive.FirstP0653B000
