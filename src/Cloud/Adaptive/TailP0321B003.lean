import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.TailP0321B003
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)],⟨#[.corner [1,72057594037927936,4,0,2,1,4,0] [0],.land 321 310 3 0,.corner [1,72057594037927936,5,0,9,2,1,4,0] [0],.corner [1,72057594037927936,5,0,2,1,3,4,0] [0],.land 321 310 2 0,.land 321 310 1 0,.land 321 310 0 0],[9,10,11,2,12,4,0,9,13,11,2,14,15,2,4,0,1]⟩⟩,
⟨[(61310060517579817,66026219018932111),(198078657056796327,212227132560853208),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)],⟨#[.land 321 315 0 0,.corner [1,72057594037927936,5,2,1,3,4,0,0] [0],.corner [1,72057594037927936,7,0,9,2,1,3,11,6,2,2,6,1,1,1,1,0,0] [6,12,9,0,8,0,0,0,0]],[9,10,0,10,3,10,4,11,10,4,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table tailAdaptiveView 321) 321
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound tailAdaptiveView (inputs rows) := checked_batch (part_link tailAdaptiveView 321) checked
end FifthStrict.CloudAdaptive.TailP0321B003
