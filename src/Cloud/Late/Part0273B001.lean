import Cloud.Late.Part0273Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0273
def b16 : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-5439393586742557,0),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def b17 : Box := [(56593902016227524,58951981266903670),(212227132560853208,219301370312881648),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
private def batchRows_Part0273B001 : List (LatePlan × Box) := [((.land b16 (273,98,2,0)),b16),((.land b17 (273,98,3,0)),b17)]
private theorem batchOK_Part0273B001 : checkLateBatch batchRows_Part0273B001 = true := by native_decide
theorem row16 : Reaches b16 := reaches_of_batch batchOK_Part0273B001 0 rfl
theorem row17 : Reaches b17 := reaches_of_batch batchOK_Part0273B001 1 rfl
def batch001 : List (WormCoverage.Historical.Later.SourceId × Box) := [((273,98,2,0),b16),((273,98,3,0),b17)]
theorem batchGood001 : Good batch001 :=
  goodCons _ _ (row16) (goodCons _ _ (row17) (goodNil))
end Part0273
end FifthStrict.CloudLate
