import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0962B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(0,1076360310941548)],⟨#[.corner [1,72057594037927936,8,0,6,2,7,1,3,5,10,2,0,4,1,1,6,1,0,0] [0],.corner [2,65808819957545472,6,2,1,3,4,10,0,0,6248774080382464,5,0,2,1,4,10,0] [0],.corner [1,72057594037927936,8,0,6,2,7,1,3,8,10,2,0,4,1,1,6,1,0,0] [0]],[9,10,8,10,4,11,10,4,1]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 962) 962
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 962) checked
end FifthStrict.CloudAdaptive.FirstP0962B000
