import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0721B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)],⟨#[.corner [1,72057594037927936,5,0,2,1,8,5,0] [0],.corner [4,2303030336866304,5,2,1,3,4,0,0,9904630229425920,5,2,1,4,5,0,0,34877281850531072,5,6,2,1,4,0,0,24972651621104640,5,2,1,3,5,0,0] [0]],[9,10,4]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 721) 721
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 721) checked
end FifthStrict.CloudAdaptive.FirstP0721B000
