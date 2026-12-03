import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0213B000
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(0,18864634005409174),(14148475504056880,21222713256085320),(212227132560853208,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194),(0,10878787173485113),(-8610882487532389,0)],⟨#[.corner [1,72057594037927936,7,0,2,12,1,7,4,8,2,0,3,1,1,2,1,0,0] [0],.corner [3,71272871320939008,5,0,5,1,7,8,0,741891411567360,5,5,12,9,7,8,0,42831305421568,4,5,12,1,8,0] [0],.corner [1,72057594037927936,7,0,2,12,1,7,4,8,2,0,3,1,1,2,1,0,0] [2,0,0]],[9,10,6,10,1,11,10,6,10,1,3]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 213) 213
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 213) checked
end FifthStrict.CloudAdaptive.FirstP0213B000
