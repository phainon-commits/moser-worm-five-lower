import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0193B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,7,0,5,2,12,1,7,10,2,0,3,1,1,5,1,0,0] [0],.land 193 204 0 0,.corner [1,72057594037927936,4,0,2,1,7,0] [0],.corner [1,72057594037927936,5,0,2,1,7,10,0] [0],.corner [1,72057594037927936,5,0,5,2,1,7,0] [0]],[9,10,2,11,6,12,6,13,0]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 193) 193
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 193) checked
end FifthStrict.CloudAdaptive.FirstP0193B000
