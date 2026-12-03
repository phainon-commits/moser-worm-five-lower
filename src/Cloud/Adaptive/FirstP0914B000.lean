import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0914B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)],⟨#[.corner [1,72057594037927936,7,0,6,2,12,9,10,5,2,0,3,1,1,6,1,0,0] [9,0,0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,0,6,2,12,1,9,10,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,0,2,12,1,10,0] [0]],[9,10,11,12,4,0,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 914) 914
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 914) checked
end FifthStrict.CloudAdaptive.FirstP0914B000
