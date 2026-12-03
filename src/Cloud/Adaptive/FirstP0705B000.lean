import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0705B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)],⟨#[.corner [1,72057594037927936,7,11,6,2,7,1,5,10,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,11,2,1,5,10,0] [0]],[9,10,6]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 705) 705
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 705) checked
end FifthStrict.CloudAdaptive.FirstP0705B000
