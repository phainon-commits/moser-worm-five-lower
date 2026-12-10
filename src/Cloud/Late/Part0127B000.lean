import Cloud.Late.Part0127Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0127
def b0 : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(0,2719696793371278),(12916323731298582,13454503886769356),(0,5439393586742556),(12916323731298582,17221764975064777),(0,1359848396685639),(0,4305441243766194)]
def b1 : Box := [(9432317002704587,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,2719696793371278),(12916323731298582,14821913466941381),(0,4742693930147745),(17221764975064777,19068114000921174),(0,2719696793371278),(0,4305441243766194)]
private def batchRows_Part0127B000 : List (LatePlan × Box) := [((.land b0 (127,359,0,0)),b0),((.land b1 (127,359,1,0)),b1)]
private theorem batchOK_Part0127B000 : checkLateBatch batchRows_Part0127B000 = true := by native_decide
theorem row0 : Reaches b0 := reaches_of_batch batchOK_Part0127B000 0 rfl
theorem row1 : Reaches b1 := reaches_of_batch batchOK_Part0127B000 1 rfl
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((127,359,0,0),b0),((127,359,1,0),b1)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodNil))
end Part0127
end FifthStrict.CloudLate
