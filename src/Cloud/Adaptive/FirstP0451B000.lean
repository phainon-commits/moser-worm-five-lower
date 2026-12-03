import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0451B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)],⟨#[.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,4,0,2,1,10,0] [0],.land 451 28 0 0],[9,10,10,11,2,10,8,4,7]⟩⟩,
⟨[(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)],⟨#[.land 451 155 0 0,.corner [2,44967028699692800,5,0,2,1,3,4,0,27090565338235136,4,0,2,1,4,0] [0],.corner [1,72057594037927936,9,0,7,2,1,9,3,6,10,11,2,1,6,1,1,2,1,2,1,5,1,1,1,1,0,0,0] [0]],[9,10,4,10,3,10,4,11,8]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 451) 451
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 451) checked
end FifthStrict.CloudAdaptive.FirstP0451B000
