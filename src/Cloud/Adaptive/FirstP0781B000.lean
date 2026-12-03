import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0781B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,9432317002704587),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(-2152720621883098,0)],⟨#[.corner [8,4926210745666048,8,0,9,6,10,1,7,4,8,2,0,4,1,1,9,1,0,0,11469981239395072,6,9,6,10,1,11,8,2,2,5,1,1,1,1,0,0,480522798396928,5,2,1,7,8,0,0,4316860847532288,5,2,10,1,4,8,0,24727237453537792,6,7,8,0,2,6,1,2,1,4,1,1,0,1,0,0,7992662880366336,5,2,6,1,7,8,0,1128044719792128,5,9,6,1,7,8,0,17016073353241344,6,0,2,6,1,4,8,2,0,3,1,1,2,1,0,0] [0],.land 781 414 0 0],[9,9,9,10,5,8,1,9,0]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 781) 781
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 781) checked
end FifthStrict.CloudAdaptive.FirstP0781B000
