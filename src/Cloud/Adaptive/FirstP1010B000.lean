import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP1010B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)],⟨#[.corner [3,50669251573133056,5,0,2,1,9,10,0,2690557265439488,4,0,2,1,10,0,18697785199355392,4,0,2,1,4,0] [0],.corner [2,53359808838572544,4,0,2,1,10,0,18697785199355392,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,0,2,7,1,8,10,0] [0]],[9,10,4,9,8,11,5]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 1010) 1010
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 1010) checked
end FifthStrict.CloudAdaptive.FirstP1010B000
