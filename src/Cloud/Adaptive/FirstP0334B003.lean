import Cloud.Adaptive.Core
import Coverage.Historical.Snapshots.firstAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later
namespace FifthStrict.CloudAdaptive.FirstP0334B003
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows : List Row := [
⟨[(9432317002704587,14148475504056880),(155633230544625685,159170349420639905),(0,7074237752028440),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)],⟨#[.corner [1,72057594037927936,8,0,8,10,3,1,4,6,12,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,9,0,9,8,3,1,4,6,7,12,2,2,7,1,1,3,1,2,2,5,1,1,4,1,0,0,0] [0]],[9,10,2]⟩⟩]
def q : Ledger := localLookup (DirectRoute.table firstAdaptiveView 334) 334
theorem checked : batchCheck q rows = true := by native_decide
theorem sound : Sound firstAdaptiveView (inputs rows) := checked_batch (part_link firstAdaptiveView 334) checked
end FifthStrict.CloudAdaptive.FirstP0334B003
