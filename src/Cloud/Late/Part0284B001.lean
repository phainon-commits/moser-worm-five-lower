import Cloud.Late.Part0284Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0284
def b16 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]
def b17 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]
private def batchRows_Part0284B001 : List (LatePlan × Box) := [((.land b16 (284,347,1,0)),b16),((.land b17 (284,347,2,0)),b17)]
private theorem batchOK_Part0284B001 : checkLateBatch batchRows_Part0284B001 = true := by native_decide
theorem row16 : Reaches b16 := reaches_of_batch batchOK_Part0284B001 0 rfl
theorem row17 : Reaches b17 := reaches_of_batch batchOK_Part0284B001 1 rfl
def batch001 : List (WormCoverage.Historical.Later.SourceId × Box) := [((284,347,1,0),b16),((284,347,2,0),b17)]
theorem batchGood001 : Good batch001 :=
  goodCons _ _ (row16) (goodCons _ _ (row17) (goodNil))
end Part0284
end FifthStrict.CloudLate
