import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0657B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(169781706048682566,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)],⟨#[.corner [1,72057594037927936,7,0,7,12,9,1,10,4,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,9,1,10,11,0,12,2,2,5,1,1,11,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,9,1,10,4,2,1,4,1,1,12,1,0,0] [0]],[9,10,11,2,6]⟩⟩,
⟨[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,5,0,7,12,1,5,0] [0],.corner [1,72057594037927936,8,0,6,2,12,9,1,3,5,2,2,6,1,1,12,1,0,0] [0]],[9,10,0]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 657) 657
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 657) checked
end FifthStrict.CloudAdaptive.FirstP0657B000
