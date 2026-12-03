import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0139B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,4305441243766194)],⟨#[.corner [1,72057594037927936,9,0,8,5,12,1,3,4,10,11,2,0,4,1,1,8,1,0,2,1,4,1,1,4,1,0,0] [2,0,0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.land 139 598 2 0,.corner [1,72057594037927936,5,0,5,1,3,4,0] [0],.land 139 598 1 0,.land 139 598 0 0],[9,10,11,12,3,13,14,3,6,1,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 139) 139
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 139) checked
end FifthStrict.CloudAdaptive.FirstP0139B000
